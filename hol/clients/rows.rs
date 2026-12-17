include!(env!("PEL_BINDINGS"));
mod slot_client;

fn main() {
    slot_client::exercise::<u16>(rows_push16, rows_set16, rows_get16, None);
    slot_client::exercise::<u32>(rows_push32, rows_set32, rows_get32, None);
}
