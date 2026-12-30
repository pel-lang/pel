pub mod support;
use pel_compiler::{arm64, build, contracts, workspace::Workspace};

const IMPORTS: &str = r#"
    unsafe extern "C" fn combine_parts(a:u32, x:&[u8], b:usize, y:&mut [u8], c:u32, d:usize) -> u32 with io;
    unsafe extern "C" fn identity_size(value:usize) -> usize with io;
    unsafe extern "posix" fn send_piece(n:u32, data:&[u8], at:usize) -> (usize,error) with io;
    unsafe extern "posix" fn get_label(mode:u32) -> (u32,error) with io;
    unsafe extern "posix" fn release_label(n:u32) -> error with io;
"#;

const CALLS: &str = r#"
    pub fn process_parts(x:&[u8],y:&mut [u8]) -> usize with io {
        let marker=combine_parts(123,x,4294967297,y,4294967295,987);
        return identity_size(marker);
    }
    pub fn raw_word(n:usize) -> usize with io {return identity_size(n);}
    pub fn send_bytes(data:&[u8], n:u32) -> (usize,error) with io {
        let used=send_piece(n,data,4294967298)?;
        return (used,0);
    }
    pub fn next_label(n:u32) -> (usize,error) with io {
        return (get_label(n)?,0);
    }
    pub fn release(n:u32) -> error with io {
        release_label(n)?;
        return 0;
    }
"#;

#[test]
fn calls_use_the_native_registers_and_result_width() {
    let module = build(&format!("{IMPORTS}\n{CALLS}")).unwrap();
    assert_eq!(module.foreign_functions().count(), 5);
    assert_eq!(module.host_functions().count(), 0);
    for (g, _) in module.foreign_functions() {
        assert!(contracts::page(g, 0).is_err());
    }
    let open = module.obligations();
    assert!(open.contains("open native C combine_parts"));
    assert!(open.contains("open native posix get_label"));
    for linux in [false, true] {
        let image = arm64::compile(
            &module,
            &arm64::Options {
                linux,
                ranges: true,
                abi: arm64::Abi::Mixed,
                ..Default::default()
            },
        )
        .unwrap();
        image.encode(linux).unwrap();
        let calls = |name| image.relocations.iter().any(|r| r.name == name);
        assert!(calls("combine_parts") && calls("send_piece"));
        assert_eq!(calls("__errno_location"), linux);
        assert_eq!(calls("__error"), !linux);
        if linux != cfg!(target_os = "linux") {
            continue;
        }
        support::run(
            &image,
            r#"
#include <assert.h>
#include <errno.h>
typedef uint32_t I;
typedef struct { W value,error; } Result;
I combine_parts(I a,const uint8_t *x,W size,W b,uint8_t *y,W room,I c,W d) {
    assert(a==123 && size==3 && b==4294967297 && room==2 && c==UINT32_MAX && d==987);
    y[1]=x[2];
    return UINT32_MAX;
}
W identity_size(W n) {return n;}
W send_piece(I n,const uint8_t *data,W len,W at) {
    assert(len==3 && data[1]==8 && at==4294967298);
    errno=n;
    return n>1 ? UINT64_MAX : UINT32_MAX;
}
I get_label(I mode) {
    errno=mode;
    return mode==1 ? 0x80000001 : UINT32_MAX;
}
static int count;
int release_label(I n) {
    count++;
    errno=EINTR;
    return n ? -1 : 0;
}
W process_parts(const uint8_t *,W,uint8_t *,W);
W raw_word(W);
Result send_bytes(const uint8_t *,W,W);
Result next_label(W);
W release(W);
int main(void) {
    uint8_t in[]={9,8,7},out[]={4,3};
    assert(process_parts(in,3,out,2)==UINT32_MAX);
    assert(out[0]==4 && out[1]==7);
    assert(raw_word(UINT64_MAX)==UINT64_MAX);
    Result r=send_bytes(in,3,1);
    assert(!r.error && r.value==UINT32_MAX);
    r=send_bytes(in,3,EBADF);
    assert(!r.value && r.error==EBADF);
    r=next_label(1);
    assert(!r.error && r.value==0x80000001);
    r=next_label(EAGAIN);
    assert(!r.value && r.error==EAGAIN);
    r=next_label(0);
    assert(!r.value && r.error==EIO);
    assert(release(0)==0 && count==1);
    assert(release(1)==EINTR && count==2);
    return 0;
}
"#,
        );
    }
}

#[test]
fn projected_slices_only_pass_the_address() {
    let module = build(r#"
        unsafe extern "C" fn transfer(a: u32, x: ptr &[u8], b: usize, input: &[u8], c: u32, y: ptr &mut [u8], d: u32) -> u32 with io = "put_bytes";
        unsafe extern "C" fn final_byte(a:u32,b:u32,c:u32,d:u32,e:u32,f:u32,g:u32,h:ptr &[u8]) -> u32 with io;
        pub fn fill(src:&[u8], dst:&mut [u8])->usize with io {
            let n = transfer(31, src[1..], 4294967298, src, 73, dst[1..], 90);
            return final_byte(2,3,4,5,6,7,n,dst[1..]);
        }
    "#).unwrap();
    assert!(module.obligations().contains("open native C put_bytes"));
    let image = arm64::compile(
        &module,
        &arm64::Options {
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(image.relocations.iter().any(|r| r.name == "put_bytes"));
    support::run(
        &image,
        r#"
#include <assert.h>
typedef uint32_t I;
I put_bytes(I a,const uint8_t *x,W b,const uint8_t *input,W len,I c,uint8_t *y,I d) {
    assert(a==31 && x==input+1 && b==4294967298 && len==3 && c==73 && d==90);
    y[0]=x[1];
    return 83;
}
I final_byte(I a,I b,I c,I d,I e,I f,I g,const uint8_t *h) {
    assert(a==2 && b==3 && c==4 && d==5 && e==6 && f==7 && g==83);
    return h[0];
}
W fill(const uint8_t *,W,uint8_t *,W);
int main(void) {
    uint8_t out[]={1,2,3};
    assert(fill((const uint8_t *)"yes",3,out,3)=='s');
    assert(out[0]==1 && out[1]=='s' && out[2]==3);
    return 0;
}
"#,
    );
}

#[test]
fn native_boundaries_are_explicit_and_concrete() {
    for declaration in [
        r#"fn foreign(a:u32, ... b:u32)->usize {return 0;}"#,
        r#"extern fn foreign(a:usize, ... b:usize)->usize with io;"#,
        r#"unsafe extern "C" fn foreign(... a:u32)->u32 with io;"#,
        r#"unsafe extern "C" fn foreign(a:u32,...)->u32 with io;"#,
        r#"unsafe extern "C" fn foreign(a:u32,... b:u32, ... c:u32)->u32 with io;"#,
        r#"unsafe extern "C" fn foreign(a:u32,... b:u8)->u32 with io;"#,
        r#"fn foreign(a:ptr &[u8])->usize {return 0;}"#,
        r#"extern fn foreign(a:ptr &mut [u8])->usize with io;"#,
        r#"extern fn foreign()->usize with io = "other";"#,
        r#"unsafe extern "C" fn foreign(a:ptr usize)->usize with io;"#,
        r#"unsafe extern "C" fn foreign(a:ptr &[u32])->usize with io;"#,
        r#"unsafe extern "C" fn foreign(a:usize,b:u32,c:u32,d:u32,e:u32,f:u32,g:u32,h:u32,i:ptr &[u8])->u32 with io;"#,
        r#"unsafe extern "C" fn foreign(a:ptr &[u8],b:usize,c:&[u8],d:&[u8],e:&[u8],f:u32)->u32 with io;"#,
        r#"unsafe extern "C" fn foreign()->usize with io = "main";"#,
        r#"unsafe extern "C" fn foreign()->usize with io = "pel_local";"#,
        r#"unsafe extern "C" fn foreign()->usize with io = "";"#,
        r#"unsafe extern "C" fn foreign()->usize with io = "0bad";"#,
        r#"unsafe extern "C" fn foreign()->usize with io = "bad\\tsymbol";"#,
        r#"unsafe extern "C" fn foreign()->usize with io = other;"#,
        r#"unsafe extern "C" fn foreign()->usize with io = "other"; pub fn other()->usize {return 0;}"#,
        r#"unsafe extern "C" fn foreign()->usize with io = "other"; unsafe extern "posix" fn other()->error with io;"#,
        r#"unsafe extern "C" fn copy(a:ptr &[u8], b:ptr &mut [u8])->u32 with io; pub fn alias(x:&mut [u8])->usize with io {return copy(x,x);}"#,
        r#"extern "C" fn foreign() -> usize with io;"#,
        r#"unsafe extern fn foreign() -> usize with io;"#,
        r#"unsafe extern "system" fn foreign() -> usize with io;"#,
        r#"unsafe extern "C" fn foreign() -> error with io;"#,
        r#"unsafe extern "C" fn foreign() -> (usize,error) with io;"#,
        r#"unsafe extern "C" fn foreign() -> u8 with io;"#,
        r#"unsafe extern "C" fn foreign() -> usize;"#,
        r#"unsafe extern "C" fn foreign(x: &mut [u16]) -> usize with io;"#,
        r#"unsafe extern "C" fn foreign(x: Buffer[u8]) -> usize with io;"#,
        r#"unsafe extern "C" fn foreign(x: bool) -> usize with io;"#,
        r#"unsafe extern "C" fn foreign(x: u8) -> usize with io;"#,
        r#"unsafe extern "C" fn foreign(x:usize) -> usize ensures result == x with io;"#,
        r#"unsafe extern "C" fn foreign() -> usize with io {return 0;}"#,
        r#"unsafe extern "C" fn main() -> usize with io;"#,
        r#"unsafe extern "posix" fn foreign() -> usize with io;"#,
        r#"unsafe extern "posix" pub fn foreign() -> error with io;"#,
        r#"unsafe extern "posix" fn foreign(a:&[u8], b:&[u8], c:&[u8], d:&[u8], e:u32) -> error with io;"#,
        r#"unsafe extern "C" fn foreign() -> usize with io; pub fn pure() -> usize {return foreign();}"#,
        r#"unsafe extern "C" fn copy(x:&[u8], y:&mut [u8]) -> usize with io; pub fn alias(a:&mut [u8])->usize with io {return copy(a,a);}"#,
    ] {
        assert!(build(declaration).is_err(), "{declaration}");
    }
}

#[test]
fn the_selected_module_keeps_the_calling_convention() {
    let mut project = Workspace::default();
    project.set(0, "bindings", IMPORTS).unwrap();
    project
        .set(
            project.revision(),
            "app",
            r#"
        use bindings: get_label as label;
        fn main()->error with io {
            let first=label(1)?;
            if first==0 {return 1;}
            return 0;
        }
    "#,
        )
        .unwrap();
    let snapshot = project.snapshot("app", "main").unwrap();
    let graph = snapshot.compile(true).unwrap();
    let declarations = graph
        .foreign_functions()
        .map(|(_, i)| (i.name.as_str(), i.abi.native()))
        .collect::<Vec<_>>();
    assert_eq!(declarations, [("get_label", Some("posix"))]);
    let image = arm64::compile(
        &graph,
        &arm64::Options {
            entry: Some("main"),
            ..Default::default()
        },
    )
    .unwrap();
    assert!(image.functions.iter().any(|f| f.name == "main"));
    assert!(image.relocations.iter().any(|r| r.name == "get_label"));
}

#[test]
fn variadic_words_follow_all_expanded_fixed_arguments() {
    let module = build(r#"
        unsafe extern "C" fn collect(x: &[u8], n: u32, ... tag: u32, count: usize, overlap: ptr &[u8], y: &mut [u8]) -> usize with io;
        pub fn project(src:&[u8], dst:&mut [u8]) -> usize with io {
            return collect(src, 31, 66, 4294967301, src[1..], dst);
        }
    "#).unwrap();
    let image = arm64::compile(
        &module,
        &arm64::Options {
            linux: cfg!(target_os = "linux"),
            ..Default::default()
        },
    )
    .unwrap();
    support::run(
        &image,
        r#"
#include <assert.h>
#include <stdarg.h>
W collect(const uint8_t *x, W len, uint32_t n, ...) {
    va_list args;
    va_start(args,n);
    assert(len==3 && n==31 && va_arg(args,uint32_t)==66);
    W count=va_arg(args,W);
    assert(count==4294967301 && va_arg(args,const uint8_t *)==x+1);
    uint8_t *out=va_arg(args,uint8_t *);
    assert(va_arg(args,W)==2);
    va_end(args);
    out[1]=x[2];
    return count;
}
W project(const uint8_t *, W, uint8_t *, W);
int main(void) {
    uint8_t out[]={1,2};
    assert(project((const uint8_t *)"abc",3,out,2)==4294967301);
    assert(out[0]==1 && out[1]=='c');
    return 0;
}
"#,
    );
}

#[test]
fn file_policy_runs_in_the_library() {
    use pel_compiler::workspace::ProjectLoader;
    use std::path::Path;
    let linux = cfg!(target_os = "linux");
    let project = ProjectLoader::for_target(linux)
        .load(
            Path::new("tests/main.pel"),
            r#"
            use file: open_file, create_file, append_file, sync_file;
            pub fn exercise(path:&[u8], mode:usize) -> error with io {
                if mode==0 { using f=open_file(path)?; return 0; }
                if mode==1 { using f=create_file(path)?; sync_file(f)?; return 0; }
                using f=append_file(path)?;
                return 0;
            }
            fn main()->error with io { exercise("ok",0)?; return 0; }
        "#
            .into(),
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../lib")
                .as_path(),
            Default::default(),
            None,
        )
        .unwrap();
    let graph = project.request.compile(true).unwrap();
    assert_eq!(graph.host_functions().count(), 0);
    let mut image = arm64::compile(
        &graph,
        &arm64::Options {
            linux,
            ranges: true,
            hooks: true,
            abi: arm64::Abi::Mixed,
            ..Default::default()
        },
    )
    .unwrap();
    for r in &mut image.relocations {
        if matches!(r.name.as_str(), "open" | "close" | "fsync") {
            r.name.insert_str(0, "stub_");
        }
    }
    support::run(
        &image,
        concat!(
            include_str!("host.h"),
            r#"
#include <fcntl.h>
#include <stdarg.h>
static int opens, syncs, closes, expected, open_error, sync_error, close_error;
int stub_open(const char *name, int flags, ...) {
    require(!strcmp(name,"foo") && flags==(expected|O_CLOEXEC));
    va_list args;
    va_start(args,flags);
    require(va_arg(args,unsigned)==0666);
    va_end(args);
    opens++;
    if(opens==1 || open_error) {errno=opens==1 ? EINTR : open_error; return -1;}
    return 78;
}
int stub_fsync(int fd) {
    require(fd==78);
    syncs++;
    if(syncs<3 || sync_error) {errno=syncs<3 ? EINTR : sync_error; return -1;}
    return 0;
}
int stub_close(int fd) {
    require(fd==78);
    closes++;
    if(close_error) {errno=close_error;return -1;}
    return 0;
}
W exercise(const char *,W,W);
int main(void) {
    reset(0);
    require(exercise("",0,0)==EINVAL && exercise("f\0o",3,0)==EINVAL && !opens);
    clean();
    reset(1);
    require(exercise("foo",3,0)==ENOMEM && !opens);
    clean();
    reset(0);
    open_error=ENOENT;
    require(exercise("foo",3,0)==ENOENT && opens==2 && !closes);
    open_error=0;
    require(exercise("foo",3,0)==0 && opens==3 && closes==1);
    expected=O_WRONLY|O_CREAT|O_APPEND;
    close_error=EINTR;
    require(exercise("foo",3,2)==EINTR && closes==2);
    expected=O_WRONLY|O_CREAT|O_EXCL;
    sync_error=ENOSPC;
    require(exercise("foo",3,1)==ENOSPC && syncs==3 && closes==3);
    sync_error=close_error=0;
    require(exercise("foo",3,1)==0 && syncs==4 && closes==4);
    clean();
    return 0;
}
"#
        ),
    );
}

#[test]
fn linked_names_require_identical_native_declarations() {
    let source = r#"
        unsafe extern "C" fn a(dst: ptr &mut [u8], n: u32, ... offset: usize) -> u32 with io = "write_part";
        unsafe extern "C" fn b(data: ptr &mut [u8], bytes: u32, ... start: usize) -> u32 with io = "write_part";
    "#;
    build(source).unwrap();
    for different in [
        source.replace("data: ptr", "data:"),
        source.replace("data: ptr &mut", "data: ptr &"),
        source.replace("bytes: u32", "bytes: usize"),
        source.replace("... start", "start"),
        source.replace("bytes: u32, ... start", "... bytes: u32, start"),
        source.replace(", ... start: usize", ""),
        source.replace("start: usize) -> u32", "start: usize) -> usize"),
        source
            .replace(r#""C" fn b"#, r#""posix" fn b"#)
            .replace("start: usize) -> u32", "start: usize) -> (u32,error)"),
        format!(r#"{source} pub fn write_part()->usize {{return 0;}}"#),
    ] {
        let reason = build(&different).err().unwrap();
        assert!(
            reason.contains("conflicting linked symbol 'write_part'"),
            "{reason}"
        );
    }
}

#[test]
fn shared_native_declarations_are_rechecked_after_edits() {
    let mut project = Workspace::default();
    let mut session = pel_compiler::workspace::Session::default();
    project
        .set(
            0,
            "reader",
            r#"unsafe extern "posix" fn finish(fd:u32)->error with io = "close";"#,
        )
        .unwrap();
    project
        .set(
            project.revision(),
            "app",
            r#"
        use reader: finish;
        use writer: release;
        fn main()->error with io { finish(3)?; release(4)?; return 0; }
    "#,
        )
        .unwrap();
    for ty in ["u32", "usize", "u32"] {
        let source =
            format!(r#"unsafe extern "posix" fn release(handle:{ty})->error with io = "close";"#);
        project.set(project.revision(), "writer", &source).unwrap();
        let reply = session.analyze(&mut project, "app", "main");
        if ty == "u32" {
            reply.unwrap();
        } else {
            assert!(reply
                .unwrap_err()
                .contains("conflicting linked symbol 'close'"));
            assert!(session.program(&project, "app", "main").is_none());
        }
    }
}
