use super::{close, open, sync};
use crate::{arm64::encode, object::Object};
use std::{env, fs, process};

fn objects(linux: bool) -> (Vec<u8>, Vec<u8>) {
    let mut object = Object::default();
    for body in [open(linux), close(linux), sync(linux)] {
        encode::function(&mut object, body).unwrap();
    }
    let native = object.encode(linux).unwrap();
    for f in &mut object.functions {
        assert!(f.public);
        f.name = f.name.replace("pel_host_os_", "probe_");
    }
    for r in &mut object.relocations {
        if matches!(
            r.name.as_str(),
            "open" | "close" | "fsync" | "malloc" | "free"
        ) {
            r.name.insert_str(0, "stub_");
        }
    }
    (native, object.encode(linux).unwrap())
}

#[test]
fn native_files_and_injected_failures() {
    for linux in [false, true] {
        let (native, probe) = objects(linux);
        if !cfg!(all(
            target_arch = "aarch64",
            any(target_os = "macos", target_os = "linux")
        )) || linux != cfg!(target_os = "linux")
        {
            continue;
        }
        let dir = env::temp_dir().join(format!("pel-files-{}", process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("native.o"), native).unwrap();
        fs::write(dir.join("probe.o"), probe).unwrap();
        fs::write(dir.join("driver.c"), include_str!("driver.c")).unwrap();
        let linked = process::Command::new("cc")
            .current_dir(&dir)
            .args([
                "-O2", "-Wall", "-Werror", "driver.c", "native.o", "probe.o", "-o", "driver",
            ])
            .status()
            .unwrap();
        assert!(linked.success(), "{linked}");
        let status = process::Command::new(dir.join("driver"))
            .current_dir(&dir)
            .status()
            .unwrap();
        fs::remove_dir_all(dir).unwrap();
        assert!(status.success(), "{status}");
    }
}
