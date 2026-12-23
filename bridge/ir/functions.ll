define internal fastcc noundef i64 @blood$probe_probe.checkedAdd$4f2a809baf6aa0b5492721aa003154fa(i64 noundef %arg_0) inlinehint #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  br label %bb_0
bb_0:
  %r_1 = load i64, ptr %slot_0, align 8
  %ovp_0 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %r_1, i64 1)
  %ovb_0 = extractvalue { i64, i1 } %ovp_0, 1
  br i1 %ovb_0, label %ov_trap_0, label %ov_ok_0, !prof !0
ov_trap_0:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_4f2a809baf6aa0b5492721aa003154fa_0) #1
  unreachable
ov_ok_0:
  %r_2 = extractvalue { i64, i1 } %ovp_0, 0
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.maximum$ae2a992031017d7633111712351ee5c7(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint align 64 #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  %slot_2 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %r_2 = icmp ugt i64 %r_0, %r_1
  br i1 %r_2, label %bb_2, label %bb_3
bb_1:
  %r_5 = load i64, ptr %slot_1, align 8
  store i64 %r_5, ptr %slot_2, align 8
  br label %bb_4
bb_2:
  %r_3 = load i64, ptr %slot_0, align 8
  store i64 %r_3, ptr %slot_2, align 8
  br label %bb_4
bb_3:
  br label %bb_1
bb_4:
  %r_4 = load i64, ptr %slot_2, align 8
  ret i64 %r_4
}
define internal fastcc noundef i64 @blood$probe_probe.quotient$0168b36758005fcba860aa9e9ccadaae(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %dz_0 = icmp eq i64 %r_1, 0
  br i1 %dz_0, label %dz_trap_0, label %dz_nz_0, !prof !0
dz_trap_0:
  call void @__blood_trap_division_by_zero(ptr @.site_.fn_0168b36758005fcba860aa9e9ccadaae_0) #1
  unreachable
dz_nz_0:
  %r_2 = udiv i64 %r_0, %r_1
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.shifted$39474e86d1fc96b37ed04cc30c892a4d(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %sho_0 = icmp uge i64 %r_1, 64
  br i1 %sho_0, label %sh_trap_0, label %sh_ok_0, !prof !0
sh_trap_0:
  call void @__blood_trap_shift_out_of_bounds(ptr @.site_.fn_39474e86d1fc96b37ed04cc30c892a4d_1) #1
  unreachable
sh_ok_0:
  %r_2 = shl i64 %r_0, %r_1
  %r_3 = load i64, ptr %slot_0, align 8
  %r_4 = xor i64 %r_2, %r_3
  ret i64 %r_4
}
define internal fastcc noundef i64 @blood$probe_probe.sliceRead$3c304184eb122a4f2343d54953196d85(ptr noalias readonly nocapture align 8 %arg_0_ptr, i64 noundef %arg_0_len, i64 noundef %arg_1) inlinehint #0 {
entry_alloca:
  %slot_1 = alloca i64, align 8
  %slen_0 = icmp ule i64 %arg_0_len, 9223372036854775807
  call void @llvm.assume(i1 %slen_0)
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_1, align 8
  %oob_0 = icmp uge i64 %r_0, %arg_0_len
  br i1 %oob_0, label %idx_trap_0, label %idx_ok_0, !prof !0
idx_trap_0:
  call void @__blood_trap_bounds(ptr @.site_.fn_3c304184eb122a4f2343d54953196d85_0, i64 %r_0, i64 %arg_0_len) #1
  unreachable
idx_ok_0:
  %gep_s_1 = getelementptr inbounds i64, ptr %arg_0_ptr, i64 %r_0
  %r_1 = load i64, ptr %gep_s_1, align 8
  ret i64 %r_1
}
define internal fastcc noundef i64 @blood$probe_probe.wrapped$724616857f7ac4634c1ba1d42e8118a4(i64 noundef %arg_0) inlinehint nofree nosync memory(argmem: read) willreturn mustprogress #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  br label %bb_0
bb_0:
  %r_1 = load i64, ptr %slot_0, align 8
  %r_2 = add i64 %r_1, 1
  ret i64 %r_2
}
