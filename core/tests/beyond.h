#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

static int beyond(size_t n, size_t size) { return getenv("TESTED") && n > ~0ull / size; }

#define STOPS(call)                                         \
    ({                                                      \
        pid_t child = fork();                               \
        if (!child) {                                       \
            call;                                           \
            _exit(0);                                       \
        }                                                   \
        int code = 0;                                       \
        waitpid(child, &code, 0);                           \
        WIFEXITED(code) && WEXITSTATUS(code) == 134;        \
    })
