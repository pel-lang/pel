import os
import signal
import subprocess
import sys
import threading


def contained(command, seconds):
    watch = [sys.executable, "-IB", __file__, *command]
    run = subprocess.Popen(watch, stdin=subprocess.PIPE, process_group=0)
    try:
        code = run.wait(seconds)
    finally:
        try:
            os.killpg(run.pid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError):
            pass
        run.wait()
        run.stdin.close()
    if code:
        raise subprocess.CalledProcessError(code, command)


def follow():
    while os.read(0, 1):
        pass
    os.killpg(0, signal.SIGKILL)


if __name__ == "__main__":
    child = subprocess.Popen(sys.argv[1:], stdin=subprocess.DEVNULL)
    threading.Thread(target=follow, daemon=True).start()
    os._exit(1 if child.wait() else 0)
