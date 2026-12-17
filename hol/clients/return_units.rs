extern "C" {
    fn pel_sum_first(x: usize, y: usize) -> usize;
    fn pel_sum_second(x: usize, y: usize) -> usize;
}

fn main() {
    for i in 0usize..131072 {
        let x = i.wrapping_mul(6364136223846793005);
        let y = (x << 9) ^ (x >> 17);
        let sum = (x & 255) + (y & 255);
        unsafe {
            assert_eq!(pel_sum_first(x, y), sum);
            assert_eq!(pel_sum_second(x, y), sum);
        }
    }
}
