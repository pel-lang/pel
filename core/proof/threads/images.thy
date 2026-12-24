theorem load_empty: !k a. load k zero a = 0
proof
  apply num_induct { intro; rewrite [load_def] } { intro; rewrite [load_def, h1]; unfold [zero_def]; simp }
qed

define pair_image q = if q = 4096 then 33 else if q = 4097 then 105 else if q = 4098 then 37 else if q = 4099 then 56 else if q = 4100 then 98 else if q = 4101 then 252 else if q = 4102 then 159 else if q = 4103 then 200 else if q = 4104 then 196 else if q = 4105 then 192 else if q = 4106 then 191 else if q = 4107 then 248 else if q = 4108 then 132 else if q = 4109 then 0 else if q = 4110 then 2 else if q = 4111 then 203 else if q = 4112 then 196 else if q = 4113 then 255 else if q = 4114 then 255 else if q = 4115 then 181 else if q = 4116 then 32 else if q = 4117 then 105 else if q = 4118 then 103 else if q = 4119 then 56 else if q = 4120 then 192 else if q = 4121 then 3 else if q = 4122 then 95 else if q = 4123 then 214 else if q = 4124 then 100 else if q = 4125 then 192 else if q = 4126 then 191 else if q = 4127 then 248 else if q = 4128 then 132 else if q = 4129 then 0 else if q = 4130 then 2 else if q = 4131 then 203 else if q = 4132 then 196 else if q = 4133 then 255 else if q = 4134 then 255 else if q = 4135 then 181 else if q = 4136 then 32 else if q = 4137 then 105 else if q = 4138 then 101 else if q = 4139 then 56 else if q = 4140 then 0 else if q = 4141 then 4 else if q = 4142 then 0 else if q = 4143 then 145 else if q = 4144 then 32 else if q = 4145 then 105 else if q = 4146 then 39 else if q = 4147 then 56 else if q = 4148 then 194 else if q = 4149 then 252 else if q = 4150 then 159 else if q = 4151 then 200 else if q = 4152 then 192 else if q = 4153 then 3 else if q = 4154 then 95 else if q = 4155 then 214 else 0;

theorem pair_far: !q. 8200 <= q ==> pair_image q = 0
proof
  intro
  have n4096 "~(q = 4096)" { arith }
  have n4097 "~(q = 4097)" { arith }
  have n4098 "~(q = 4098)" { arith }
  have n4099 "~(q = 4099)" { arith }
  have n4100 "~(q = 4100)" { arith }
  have n4101 "~(q = 4101)" { arith }
  have n4102 "~(q = 4102)" { arith }
  have n4103 "~(q = 4103)" { arith }
  have n4104 "~(q = 4104)" { arith }
  have n4105 "~(q = 4105)" { arith }
  have n4106 "~(q = 4106)" { arith }
  have n4107 "~(q = 4107)" { arith }
  have n4108 "~(q = 4108)" { arith }
  have n4109 "~(q = 4109)" { arith }
  have n4110 "~(q = 4110)" { arith }
  have n4111 "~(q = 4111)" { arith }
  have n4112 "~(q = 4112)" { arith }
  have n4113 "~(q = 4113)" { arith }
  have n4114 "~(q = 4114)" { arith }
  have n4115 "~(q = 4115)" { arith }
  have n4116 "~(q = 4116)" { arith }
  have n4117 "~(q = 4117)" { arith }
  have n4118 "~(q = 4118)" { arith }
  have n4119 "~(q = 4119)" { arith }
  have n4120 "~(q = 4120)" { arith }
  have n4121 "~(q = 4121)" { arith }
  have n4122 "~(q = 4122)" { arith }
  have n4123 "~(q = 4123)" { arith }
  have n4124 "~(q = 4124)" { arith }
  have n4125 "~(q = 4125)" { arith }
  have n4126 "~(q = 4126)" { arith }
  have n4127 "~(q = 4127)" { arith }
  have n4128 "~(q = 4128)" { arith }
  have n4129 "~(q = 4129)" { arith }
  have n4130 "~(q = 4130)" { arith }
  have n4131 "~(q = 4131)" { arith }
  have n4132 "~(q = 4132)" { arith }
  have n4133 "~(q = 4133)" { arith }
  have n4134 "~(q = 4134)" { arith }
  have n4135 "~(q = 4135)" { arith }
  have n4136 "~(q = 4136)" { arith }
  have n4137 "~(q = 4137)" { arith }
  have n4138 "~(q = 4138)" { arith }
  have n4139 "~(q = 4139)" { arith }
  have n4140 "~(q = 4140)" { arith }
  have n4141 "~(q = 4141)" { arith }
  have n4142 "~(q = 4142)" { arith }
  have n4143 "~(q = 4143)" { arith }
  have n4144 "~(q = 4144)" { arith }
  have n4145 "~(q = 4145)" { arith }
  have n4146 "~(q = 4146)" { arith }
  have n4147 "~(q = 4147)" { arith }
  have n4148 "~(q = 4148)" { arith }
  have n4149 "~(q = 4149)" { arith }
  have n4150 "~(q = 4150)" { arith }
  have n4151 "~(q = 4151)" { arith }
  have n4152 "~(q = 4152)" { arith }
  have n4153 "~(q = 4153)" { arith }
  have n4154 "~(q = 4154)" { arith }
  have n4155 "~(q = 4155)" { arith }
  unfold [pair_image_def]; simp [n4096, n4097, n4098, n4099, n4100, n4101, n4102, n4103, n4104, n4105, n4106, n4107, n4108, n4109, n4110, n4111, n4112, n4113, n4114, n4115, n4116, n4117, n4118, n4119, n4120, n4121, n4122, n4123, n4124, n4125, n4126, n4127, n4128, n4129, n4130, n4131, n4132, n4133, n4134, n4135, n4136, n4137, n4138, n4139, n4140, n4141, n4142, n4143, n4144, n4145, n4146, n4147, n4148, n4149, n4150, n4151, n4152, n4153, n4154, n4155]
qed

theorem pair_there: loaded pair_bytes pair_image 4096
proof unfold [pair_bytes_def, loaded_def]; simp; conjs >> simp [pair_image_def] qed

theorem pair_blank: MOD (load 8 pair_image 8200) WORD = 0 /\ MOD (load 8 pair_image 8208) WORD = 0
proof
  have z "!a. 8200 <= a ==> load 8 pair_image a = load 8 zero a" { intro; apply load_same; intro; unfold [zero_def]; apply pair_far; arith }
  have e1 "load 8 pair_image 8200 = load 8 zero 8200" { apply z; arith }; have e2 "load 8 pair_image 8208 = load 8 zero 8208" { apply z; arith }
  have o "!a. load 8 zero a = 0" { intro; apply load_empty }
  rewrite [e1, e2, o]; unfold [WORD_def]; simp
qed

define loop_image q = if q = 4096 then 33 else if q = 4097 then 105 else if q = 4098 then 37 else if q = 4099 then 56 else if q = 4100 then 66 else if q = 4101 then 4 else if q = 4102 then 0 else if q = 4103 then 145 else if q = 4104 then 98 else if q = 4105 then 252 else if q = 4106 then 159 else if q = 4107 then 200 else if q = 4108 then 196 else if q = 4109 then 192 else if q = 4110 then 191 else if q = 4111 then 248 else if q = 4112 then 132 else if q = 4113 then 0 else if q = 4114 then 2 else if q = 4115 then 203 else if q = 4116 then 196 else if q = 4117 then 255 else if q = 4118 then 255 else if q = 4119 then 181 else if q = 4120 then 32 else if q = 4121 then 105 else if q = 4122 then 103 else if q = 4123 then 56 else if q = 4124 then 32 else if q = 4125 then 105 else if q = 4126 then 37 else if q = 4127 then 56 else if q = 4128 then 68 else if q = 4129 then 1 else if q = 4130 then 2 else if q = 4131 then 203 else if q = 4132 then 4 else if q = 4133 then 255 else if q = 4134 then 255 else if q = 4135 then 181 else if q = 4136 then 192 else if q = 4137 then 3 else if q = 4138 then 95 else if q = 4139 then 214 else if q = 4140 then 100 else if q = 4141 then 192 else if q = 4142 then 191 else if q = 4143 then 248 else if q = 4144 then 132 else if q = 4145 then 0 else if q = 4146 then 2 else if q = 4147 then 203 else if q = 4148 then 196 else if q = 4149 then 255 else if q = 4150 then 255 else if q = 4151 then 181 else if q = 4152 then 32 else if q = 4153 then 105 else if q = 4154 then 101 else if q = 4155 then 56 else if q = 4156 then 0 else if q = 4157 then 4 else if q = 4158 then 0 else if q = 4159 then 145 else if q = 4160 then 32 else if q = 4161 then 105 else if q = 4162 then 39 else if q = 4163 then 56 else if q = 4164 then 194 else if q = 4165 then 252 else if q = 4166 then 159 else if q = 4167 then 200 else if q = 4168 then 192 else if q = 4169 then 3 else if q = 4170 then 95 else if q = 4171 then 214 else 0;

theorem loop_far: !q. 8200 <= q ==> loop_image q = 0
proof
  intro
  have n4096 "~(q = 4096)" { arith }
  have n4097 "~(q = 4097)" { arith }
  have n4098 "~(q = 4098)" { arith }
  have n4099 "~(q = 4099)" { arith }
  have n4100 "~(q = 4100)" { arith }
  have n4101 "~(q = 4101)" { arith }
  have n4102 "~(q = 4102)" { arith }
  have n4103 "~(q = 4103)" { arith }
  have n4104 "~(q = 4104)" { arith }
  have n4105 "~(q = 4105)" { arith }
  have n4106 "~(q = 4106)" { arith }
  have n4107 "~(q = 4107)" { arith }
  have n4108 "~(q = 4108)" { arith }
  have n4109 "~(q = 4109)" { arith }
  have n4110 "~(q = 4110)" { arith }
  have n4111 "~(q = 4111)" { arith }
  have n4112 "~(q = 4112)" { arith }
  have n4113 "~(q = 4113)" { arith }
  have n4114 "~(q = 4114)" { arith }
  have n4115 "~(q = 4115)" { arith }
  have n4116 "~(q = 4116)" { arith }
  have n4117 "~(q = 4117)" { arith }
  have n4118 "~(q = 4118)" { arith }
  have n4119 "~(q = 4119)" { arith }
  have n4120 "~(q = 4120)" { arith }
  have n4121 "~(q = 4121)" { arith }
  have n4122 "~(q = 4122)" { arith }
  have n4123 "~(q = 4123)" { arith }
  have n4124 "~(q = 4124)" { arith }
  have n4125 "~(q = 4125)" { arith }
  have n4126 "~(q = 4126)" { arith }
  have n4127 "~(q = 4127)" { arith }
  have n4128 "~(q = 4128)" { arith }
  have n4129 "~(q = 4129)" { arith }
  have n4130 "~(q = 4130)" { arith }
  have n4131 "~(q = 4131)" { arith }
  have n4132 "~(q = 4132)" { arith }
  have n4133 "~(q = 4133)" { arith }
  have n4134 "~(q = 4134)" { arith }
  have n4135 "~(q = 4135)" { arith }
  have n4136 "~(q = 4136)" { arith }
  have n4137 "~(q = 4137)" { arith }
  have n4138 "~(q = 4138)" { arith }
  have n4139 "~(q = 4139)" { arith }
  have n4140 "~(q = 4140)" { arith }
  have n4141 "~(q = 4141)" { arith }
  have n4142 "~(q = 4142)" { arith }
  have n4143 "~(q = 4143)" { arith }
  have n4144 "~(q = 4144)" { arith }
  have n4145 "~(q = 4145)" { arith }
  have n4146 "~(q = 4146)" { arith }
  have n4147 "~(q = 4147)" { arith }
  have n4148 "~(q = 4148)" { arith }
  have n4149 "~(q = 4149)" { arith }
  have n4150 "~(q = 4150)" { arith }
  have n4151 "~(q = 4151)" { arith }
  have n4152 "~(q = 4152)" { arith }
  have n4153 "~(q = 4153)" { arith }
  have n4154 "~(q = 4154)" { arith }
  have n4155 "~(q = 4155)" { arith }
  have n4156 "~(q = 4156)" { arith }
  have n4157 "~(q = 4157)" { arith }
  have n4158 "~(q = 4158)" { arith }
  have n4159 "~(q = 4159)" { arith }
  have n4160 "~(q = 4160)" { arith }
  have n4161 "~(q = 4161)" { arith }
  have n4162 "~(q = 4162)" { arith }
  have n4163 "~(q = 4163)" { arith }
  have n4164 "~(q = 4164)" { arith }
  have n4165 "~(q = 4165)" { arith }
  have n4166 "~(q = 4166)" { arith }
  have n4167 "~(q = 4167)" { arith }
  have n4168 "~(q = 4168)" { arith }
  have n4169 "~(q = 4169)" { arith }
  have n4170 "~(q = 4170)" { arith }
  have n4171 "~(q = 4171)" { arith }
  unfold [loop_image_def]; simp [n4096, n4097, n4098, n4099, n4100, n4101, n4102, n4103, n4104, n4105, n4106, n4107, n4108, n4109, n4110, n4111, n4112, n4113, n4114, n4115, n4116, n4117, n4118, n4119, n4120, n4121, n4122, n4123, n4124, n4125, n4126, n4127, n4128, n4129, n4130, n4131, n4132, n4133, n4134, n4135, n4136, n4137, n4138, n4139, n4140, n4141, n4142, n4143, n4144, n4145, n4146, n4147, n4148, n4149, n4150, n4151, n4152, n4153, n4154, n4155, n4156, n4157, n4158, n4159, n4160, n4161, n4162, n4163, n4164, n4165, n4166, n4167, n4168, n4169, n4170, n4171]
qed

theorem loop_there: loaded loop_bytes loop_image 4096
proof unfold [loop_bytes_def, loaded_def]; simp; conjs >> simp [loop_image_def] qed

theorem loop_blank: MOD (load 8 loop_image 8200) WORD = 0 /\ MOD (load 8 loop_image 8208) WORD = 0
proof
  have z "!a. 8200 <= a ==> load 8 loop_image a = load 8 zero a" { intro; apply load_same; intro; unfold [zero_def]; apply loop_far; arith }
  have e1 "load 8 loop_image 8200 = load 8 zero 8200" { apply z; arith }; have e2 "load 8 loop_image 8208 = load 8 zero 8208" { apply z; arith }
  have o "!a. load 8 zero a = 0" { intro; apply load_empty }
  rewrite [e1, e2, o]; unfold [WORD_def]; simp
qed

theorem pair_case: ?h. loaded pair_bytes h 4096 /\ ~(MOD (load 8 h 8200) WORD = 7) /\ ~(MOD (load 8 h 8208) WORD = 7)
proof note b pair_blank; cases b; exists "pair_image"; rewrite [h1, h2]; conjs { apply pair_there } { simp } { simp } qed

theorem loop_case: !n. ?h. loaded loop_bytes h 4096 /\ words_new n h
proof
  intro; note b loop_blank; cases b; exists "loop_image"; split { apply loop_there }
  { unfold [words_new_def]; intro; rewrite [h1, h2]; split { intro; arith } { intro; arith } }
qed
