use pel_optimizer::{optimize, Hints, Leaf, Level};
use std::time::Instant;

fn main() {
    let folder = std::path::PathBuf::from(std::env::args_os().nth(1).unwrap());
    std::fs::create_dir(&folder).unwrap();
    let hints = Hints {
        leaf: Some(Leaf::default()),
        ..Hints::default()
    };
    for (name, block) in [
        ("predicates", "Cmp 0 1;CsetLo 6;Movz 5 19;Cmp 2 5;CsetEq 7;Add 6 6 7;Movz 7 2;Cmp 6 7;Bne 8;Strb 0 2 3"),
        ("tails", "Cmp 0 1;Blo 12;Addi 4 4 1;Branch 8;Addi 4 4 1;Strb 4 2 3"),
        ("copies", "Ldrb 3 1 2;Mov 4 3;Strb 4 2 5;Addi 2 2 1"),
        ("loop", "Movz 6 0;Ldrb 3 1 6;Mov 4 3;Strb 4 5 6;Addi 6 6 1;Cmp 6 7;Blo 18446744073709551596"),
    ] {
        for n in [8, 32, 128, 512] {
            let mut code: Vec<_> = (0..n).flat_map(|_| block.split(';').map(String::from)).collect();
            code.push("Ret".into());
            let mut values = vec![];
            let mut total = vec![];
            let mut instructions = 0;
            let mut saved = vec![];
            for i in 0..6 {
                let t = Instant::now();
                let (out, marks) = optimize(&code, &hints, Level::Flow, false).unwrap();
                let us = t.elapsed().as_nanos();
                if i == 0 {
                    saved = out.clone();
                } else {
                    values.push(us);
                }
                assert_eq!(saved, out);
                assert_eq!(marks, out);
                instructions = out.len();
                total.push(us);
            }
            values.sort_unstable();
            let file = folder.join(format!("{name}-{n}.txt"));
            std::fs::write(file, saved.join("\n") + "\n").unwrap();
            println!("{} {} {} {} {} {:?}", name, n, code.len(), instructions, values[2], total);
        }
    }
}
