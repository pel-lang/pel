#![no_std]

include!("../copy.rs");

row!(rows_get16, rows_set16, rows_push16, 2);
row!(rows_get32, rows_set32, rows_push32, 4);
