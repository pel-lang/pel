use std::os::unix::process::parent_id;
use std::time::Duration;

pub fn follow() {
    let asked = std::env::var("PEL_PARENT").ok();
    let Some(parent) = asked.and_then(|text| text.parse::<u32>().ok()) else { return };
    std::thread::spawn(move || loop {
        if parent_id() != parent {
            std::process::exit(1);
        }
        std::thread::sleep(Duration::from_millis(500));
    });
}
