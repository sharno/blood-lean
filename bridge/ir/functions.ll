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
define internal fastcc noundef i64 @blood$probe_probe.nestedOps$9ba1940495b00db3226f0b181a951129(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint align 64 #0 {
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
  %r_6 = load i64, ptr %slot_1, align 8
  %r_7 = load i64, ptr %slot_0, align 8
  %r_8 = sub nuw i64 %r_6, %r_7
  store i64 %r_8, ptr %slot_2, align 8
  br label %bb_4
bb_2:
  %r_3 = load i64, ptr %slot_0, align 8
  %r_4 = load i64, ptr %slot_1, align 8
  %r_5 = sub nuw i64 %r_3, %r_4
  store i64 %r_5, ptr %slot_2, align 8
  br label %bb_4
bb_3:
  br label %bb_1
bb_4:
  %r_9 = load i64, ptr %slot_2, align 8
  %ovp_0 = call { i64, i1 } @llvm.umul.with.overflow.i64(i64 %r_9, i64 2)
  %ovb_0 = extractvalue { i64, i1 } %ovp_0, 1
  br i1 %ovb_0, label %ov_trap_0, label %ov_ok_0, !prof !0
ov_trap_0:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_9ba1940495b00db3226f0b181a951129_0) #1
  unreachable
ov_ok_0:
  %r_11 = extractvalue { i64, i1 } %ovp_0, 0
  ret i64 %r_11
}
define internal fastcc noundef i64 @blood$probe_probe.nestedSlice$175bff89d1172e9c4b2d18dda3140bce(ptr noalias readonly nocapture align 8 %arg_0_ptr, i64 noundef %arg_0_len, i64 noundef %arg_1) inlinehint #0 {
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
  call void @__blood_trap_bounds(ptr @.site_.fn_175bff89d1172e9c4b2d18dda3140bce_2, i64 %r_0, i64 %arg_0_len) #1
  unreachable
idx_ok_0:
  %gep_s_1 = getelementptr inbounds i64, ptr %arg_0_ptr, i64 %r_0
  %r_1 = load i64, ptr %gep_s_1, align 8
  %oob_2 = icmp uge i64 %r_1, %arg_0_len
  br i1 %oob_2, label %idx_trap_2, label %idx_ok_2, !prof !0
idx_trap_2:
  call void @__blood_trap_bounds(ptr @.site_.fn_175bff89d1172e9c4b2d18dda3140bce_0, i64 %r_1, i64 %arg_0_len) #1
  unreachable
idx_ok_2:
  %gep_s_3 = getelementptr inbounds i64, ptr %arg_0_ptr, i64 %r_1
  %r_2 = load i64, ptr %gep_s_3, align 8
  ret i64 %r_2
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
define internal fastcc noundef i64 @blood$probe_probe.rightShift$85f298cc042011916504caf126235318(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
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
  call void @__blood_trap_shift_out_of_bounds(ptr @.site_.fn_85f298cc042011916504caf126235318_0) #1
  unreachable
sh_ok_0:
  %r_2 = lshr i64 %r_0, %r_1
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.safeDiv$98d8a307cfb8f609350c1bdaca725073(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint align 64 #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  %slot_2 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_1 = load i64, ptr %slot_1, align 8
  %r_2 = icmp ugt i64 %r_1, 0
  br i1 %r_2, label %bb_2, label %bb_3
bb_1:
  %r_7 = load i64, ptr %slot_0, align 8
  store i64 %r_7, ptr %slot_2, align 8
  br label %bb_4
bb_2:
  %r_3 = load i64, ptr %slot_0, align 8
  %r_4 = load i64, ptr %slot_1, align 8
  %r_5 = udiv i64 %r_3, %r_4
  store i64 %r_5, ptr %slot_2, align 8
  br label %bb_4
bb_3:
  br label %bb_1
bb_4:
  %r_6 = load i64, ptr %slot_2, align 8
  ret i64 %r_6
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
define internal fastcc noundef i64 @blood$probe_probe.trapOrder$c4d9a20545635293107951d88e2c7005(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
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
  call void @__blood_trap_division_by_zero(ptr @.site_.fn_c4d9a20545635293107951d88e2c7005_1) #1
  unreachable
dz_nz_0:
  %r_2 = udiv i64 %r_0, %r_1
  %r_3 = load i64, ptr %slot_1, align 8
  %r_4 = load i64, ptr %slot_0, align 8
  %ovp_1 = call { i64, i1 } @llvm.usub.with.overflow.i64(i64 %r_3, i64 %r_4)
  %ovb_1 = extractvalue { i64, i1 } %ovp_1, 1
  br i1 %ovb_1, label %ov_trap_1, label %ov_ok_1, !prof !0
ov_trap_1:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_c4d9a20545635293107951d88e2c7005_4) #1
  unreachable
ov_ok_1:
  %r_5 = extractvalue { i64, i1 } %ovp_1, 0
  %r_6 = add nuw i64 %r_2, %r_5
  ret i64 %r_6
}
define internal fastcc noundef i64 @blood$probe_probe.wordAnd$2d6de93897f3b33caf4c169f52fb86cb(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint nofree nosync memory(argmem: read) willreturn mustprogress #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %r_2 = and i64 %r_0, %r_1
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.wordMod$1dca16b140e9068dc31fd711563c3e40(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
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
  call void @__blood_trap_division_by_zero(ptr @.site_.fn_1dca16b140e9068dc31fd711563c3e40_0) #1
  unreachable
dz_nz_0:
  %r_2 = urem i64 %r_0, %r_1
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.wordMul$1a4946017093c42486e03c6e713d02fc(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %ovp_0 = call { i64, i1 } @llvm.umul.with.overflow.i64(i64 %r_0, i64 %r_1)
  %ovb_0 = extractvalue { i64, i1 } %ovp_0, 1
  br i1 %ovb_0, label %ov_trap_0, label %ov_ok_0, !prof !0
ov_trap_0:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_1a4946017093c42486e03c6e713d02fc_0) #1
  unreachable
ov_ok_0:
  %r_2 = extractvalue { i64, i1 } %ovp_0, 0
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.wordOr$c8ef280092d1e7156d796172df2747f8(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint nofree nosync memory(argmem: read) willreturn mustprogress #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %r_2 = or i64 %r_0, %r_1
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.wordSub$9e0ad1060d79d4cf6c86c9caffc00814(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %ovp_0 = call { i64, i1 } @llvm.usub.with.overflow.i64(i64 %r_0, i64 %r_1)
  %ovb_0 = extractvalue { i64, i1 } %ovp_0, 1
  br i1 %ovb_0, label %ov_trap_0, label %ov_ok_0, !prof !0
ov_trap_0:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_9e0ad1060d79d4cf6c86c9caffc00814_0) #1
  unreachable
ov_ok_0:
  %r_2 = extractvalue { i64, i1 } %ovp_0, 0
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.wrapDiv$3f515c09bd8cede163851cb36c9dd848(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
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
  call void @__blood_trap_division_by_zero(ptr @.site_.fn_3f515c09bd8cede163851cb36c9dd848_1) #1
  unreachable
dz_nz_0:
  %r_2 = udiv i64 %r_0, %r_1
  %r_4 = add i64 %r_2, 1
  ret i64 %r_4
}
define internal fastcc noundef i64 @blood$probe_probe.wrapMul$0fd7738fa396cb115fe5d1405a8a0e67(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint nofree nosync memory(argmem: read) willreturn mustprogress #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %r_2 = mul i64 %r_0, %r_1
  ret i64 %r_2
}
define internal fastcc noundef i64 @blood$probe_probe.wrapShift$d15b185602ffbe5ce36ae13ebbe2c10d(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint nofree nosync memory(argmem: read) willreturn mustprogress #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %shw_0 = and i64 %r_1, 63
  %r_2 = shl i64 %r_0, %shw_0
  %r_3 = load i64, ptr %slot_0, align 8
  %r_4 = load i64, ptr %slot_1, align 8
  %shw_1 = and i64 %r_4, 63
  %r_5 = lshr i64 %r_3, %shw_1
  %r_6 = xor i64 %r_2, %r_5
  ret i64 %r_6
}
define internal fastcc noundef i64 @blood$probe_probe.wrapSub$73c77c2ffa31a86c918b37b29403096a(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint nofree nosync memory(argmem: read) willreturn mustprogress #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_1, align 8
  %r_2 = sub i64 %r_0, %r_1
  ret i64 %r_2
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
