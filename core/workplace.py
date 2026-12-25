import contextlib
import fcntl
import os
import shutil
import stat
import tempfile
from pathlib import Path

PREFIX = "pel-run-"
OWNER = "owner"


def abandoned(folder):
    """The open lock of a run that is gone, or None. The system gives a lock back when its process ends."""
    try:
        info = os.lstat(folder)
        if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid():
            return None
        fd = os.open(folder / OWNER, os.O_RDWR | os.O_NOFOLLOW)
    except OSError:
        return None
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return fd
    except OSError:
        os.close(fd)
        return None


def clear(folder):
    for path in folder.iterdir():
        if path.name == OWNER:
            continue
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path, ignore_errors=True)
        else:
            path.unlink(missing_ok=True)
    shutil.rmtree(folder, ignore_errors=True)


def sweep(place):
    """Removes the folders of runs that were killed. A folder without a lock file is left alone."""
    for folder in Path(place).glob(PREFIX + "*"):
        fd = abandoned(folder)
        if fd is None:
            continue
        with contextlib.suppress(OSError):
            clear(folder)
        os.close(fd)


@contextlib.contextmanager
def workplace():
    place = tempfile.gettempdir()
    sweep(place)
    folder = Path(tempfile.mkdtemp(prefix=PREFIX, dir=place))
    fd = os.open(folder / f"{OWNER}.new", os.O_RDWR | os.O_CREAT | os.O_EXCL, 0o600)
    try:
        os.write(fd, f"{os.getpid()}\n".encode())
        fcntl.flock(fd, fcntl.LOCK_EX)
        os.rename(folder / f"{OWNER}.new", folder / OWNER)
        yield folder
    finally:
        clear(folder)
        os.close(fd)
