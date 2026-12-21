#include "recordio.h"

static int pel_main(void) {
    uint8_t state[3] = {0};
    if (recordio_frame_step(state, 3, 256) != 66) return 1;
    for (size_t n = 1; n <= 64; ++n) {
        for (size_t selector = 0; selector <= 10; selector += 10) {
            if (recordio_frame_step(state, 3, n) != 65) return 2;
            if (recordio_frame_step(state, 3, 256) != 69) return 3;
            if (recordio_frame_step(state, 3, selector) != 65) return 4;
            for (size_t i = 0; i < n; ++i) {
                size_t token = i % 3 == 0 ? selector : 77;
                size_t want = i + 1 == n ? (n + 2) / 3 : 65;
                if (recordio_frame_step(state, 3, token) != want) return 5;
            }
            if (state[0] || state[1] || state[2]) return 6;
        }
    }
    if (recordio_frame_step(state, 3, 0) != 67) return 7;
    if (recordio_frame_step(state, 3, 65) != 67) return 8;
    if (recordio_frame_step(state, 3, 1) != 65) return 9;
    if (recordio_frame_step(state, 3, 1) != 68) return 10;
    return 0;
}

#include "pel_main.h"
