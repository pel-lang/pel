#include <errno.h>
#include <unistd.h>

int fsync(int fd) {
    char reply;
    if (write(0, "S", 1) != 1 || read(0, &reply, 1) != 1) _exit(125);
    if (reply == 'Y') return 0;
    errno = EIO;
    return -1;
}
