from contextlib import ExitStack
import os
from pathlib import Path
import select
import sys
import time


def vnode(stack, paths, directories):
    queue = select.kqueue()
    stack.callback(queue.close)
    flags = select.KQ_EV_ADD | select.KQ_EV_CLEAR
    changes = (select.KQ_NOTE_WRITE | select.KQ_NOTE_ATTRIB | select.KQ_NOTE_DELETE
               | select.KQ_NOTE_RENAME | select.KQ_NOTE_REVOKE)
    events = []
    for path in directories | paths:
        try:
            fd = os.open(path, os.O_EVTONLY)
        except FileNotFoundError:
            continue
        stack.callback(os.close, fd)
        events.append(select.kevent(fd, filter=select.KQ_FILTER_VNODE, flags=flags, fflags=changes))
    queue.control(events, 0, 0)
    return lambda: queue.control(None, 32, 0.1)


def inotify(stack, directories):
    import ctypes

    libc = ctypes.CDLL(None)
    fd = libc.inotify_init1(os.O_CLOEXEC | os.O_NONBLOCK)
    if fd < 0:
        raise OSError("cannot open inotify")
    stack.callback(os.close, fd)
    modify, attrib, close_write = 2, 4, 8
    moved_from, moved_to, create, delete = 64, 128, 256, 512
    delete_self, move_self = 1024, 2048
    changes = modify | attrib | close_write | moved_from | moved_to | create | delete | delete_self | move_self
    for directory in directories:
        if libc.inotify_add_watch(fd, os.fsencode(directory), changes) < 0:
            raise OSError("cannot monitor input directory")

    def wait():
        if select.select([fd], [], [], 0.1)[0]:
            os.read(fd, 65536)

    return wait


class Activity:
    def __init__(self):
        self.stack = ExitStack()
        self.wait = None

    def close(self):
        self.wait = None
        self.stack.close()

    def follow(self, names):
        self.close()
        paths = {Path(os.fsdecode(name)) for name in names.split(b"\0") if name}
        directories = {path.parent for path in paths}
        try:
            if sys.platform == "darwin":
                self.wait = vnode(self.stack, paths, directories)
            elif sys.platform == "linux":
                self.wait = inotify(self.stack, directories)
        except (AttributeError, OSError):
            self.close()

    def pause(self):
        if self.wait is not None:
            try:
                self.wait()
                return
            except (OSError, ValueError):
                self.close()
        time.sleep(0.02)
