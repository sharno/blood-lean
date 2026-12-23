define internal fastcc noundef i64 @blood$probe_probe.clampedTriple$6346faa31dc837b6e2a212d78e399dda(i64 noundef %arg_0) inlinehint align 64 #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  br label %bb_0
bb_0:
  %r_1 = load i64, ptr %slot_0, align 8
  %r_2 = icmp ugt i64 100, %r_1
  br i1 %r_2, label %bb_2, label %bb_3
bb_1:
  store i64 7, ptr %slot_1, align 8
  br label %bb_4
bb_2:
  %r_4 = load i64, ptr %slot_0, align 8
  %r_5 = mul nuw i64 %r_4, 3
  store i64 %r_5, ptr %slot_1, align 8
  br label %bb_4
bb_3:
  br label %bb_1
bb_4:
  %r_7 = load i64, ptr %slot_1, align 8
  ret i64 %r_7
}
define internal fastcc noundef i64 @blood$probe_probe.cubic$fca93e72973ff0f70f07f140d928c3c0(i64 noundef %arg_0) inlinehint #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  br label %bb_0
bb_0:
  %r_0 = load i64, ptr %slot_0, align 8
  %r_1 = load i64, ptr %slot_0, align 8
  %ovp_0 = call { i64, i1 } @llvm.umul.with.overflow.i64(i64 %r_0, i64 %r_1)
  %ovb_0 = extractvalue { i64, i1 } %ovp_0, 1
  br i1 %ovb_0, label %ov_trap_0, label %ov_ok_0, !prof !0
ov_trap_0:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_fca93e72973ff0f70f07f140d928c3c0_1) #1
  unreachable
ov_ok_0:
  %r_2 = extractvalue { i64, i1 } %ovp_0, 0
  %r_3 = load i64, ptr %slot_0, align 8
  %ovp_1 = call { i64, i1 } @llvm.umul.with.overflow.i64(i64 %r_2, i64 %r_3)
  %ovb_1 = extractvalue { i64, i1 } %ovp_1, 1
  br i1 %ovb_1, label %ov_trap_1, label %ov_ok_1, !prof !0
ov_trap_1:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_fca93e72973ff0f70f07f140d928c3c0_0) #1
  unreachable
ov_ok_1:
  %r_4 = extractvalue { i64, i1 } %ovp_1, 0
  ret i64 %r_4
}
define internal fastcc noundef i64 @blood$probe_probe.distance$99bb38a332dfaea3e7f16d809c650cfa(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint align 64 #0 {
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
  %r_9 = load i64, ptr %slot_1, align 8
  store i64 %r_9, ptr %slot_2, align 8
  br label %bb_4
bb_2:
  %r_3 = load i64, ptr %slot_0, align 8
  %r_4 = load i64, ptr %slot_1, align 8
  %r_5 = sub nuw i64 %r_3, %r_4
  %r_6 = load i64, ptr %slot_1, align 8
  %r_7 = add nuw i64 %r_5, %r_6
  store i64 %r_7, ptr %slot_2, align 8
  br label %bb_4
bb_3:
  br label %bb_1
bb_4:
  %r_8 = load i64, ptr %slot_2, align 8
  ret i64 %r_8
}
define internal fastcc noundef i64 @blood$probe_probe.gap$aa4ee17a4a336731b289e5da4c9f4c04(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint align 64 #0 {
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
  ret i64 %r_9
}
define internal fastcc noundef i64 @blood$probe_probe.limitedShift$1d5ad9b254a8bf8db1e9c21d8d5ea04a(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint align 64 #0 {
entry_alloca:
  %slot_0 = alloca i64, align 8
  %slot_1 = alloca i64, align 8
  %slot_2 = alloca i64, align 8
  store i64 %arg_0, ptr %slot_0, align 8
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_1 = load i64, ptr %slot_1, align 8
  %r_2 = icmp ugt i64 64, %r_1
  br i1 %r_2, label %bb_2, label %bb_3
bb_1:
  %r_7 = load i64, ptr %slot_0, align 8
  store i64 %r_7, ptr %slot_2, align 8
  br label %bb_4
bb_2:
  %r_3 = load i64, ptr %slot_0, align 8
  %r_4 = load i64, ptr %slot_1, align 8
  %r_5 = shl i64 %r_3, %r_4
  store i64 %r_5, ptr %slot_2, align 8
  br label %bb_4
bb_3:
  br label %bb_1
bb_4:
  %r_6 = load i64, ptr %slot_2, align 8
  ret i64 %r_6
}
define internal fastcc noundef i64 @blood$probe_probe.readAhead$c3818683781fe1d9448ee8345a8ab5af(ptr noalias readonly nocapture align 8 %arg_0_ptr, i64 noundef %arg_0_len, i64 noundef %arg_1) inlinehint #0 {
entry_alloca:
  %slot_1 = alloca i64, align 8
  %slen_0 = icmp ule i64 %arg_0_len, 9223372036854775807
  call void @llvm.assume(i1 %slen_0)
  store i64 %arg_1, ptr %slot_1, align 8
  br label %bb_0
bb_0:
  %r_1 = load i64, ptr %slot_1, align 8
  %ovp_0 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %r_1, i64 1)
  %ovb_0 = extractvalue { i64, i1 } %ovp_0, 1
  br i1 %ovb_0, label %ov_trap_0, label %ov_ok_0, !prof !0
ov_trap_0:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_c3818683781fe1d9448ee8345a8ab5af_2) #1
  unreachable
ov_ok_0:
  %r_2 = extractvalue { i64, i1 } %ovp_0, 0
  %oob_1 = icmp uge i64 %r_2, %arg_0_len
  br i1 %oob_1, label %idx_trap_1, label %idx_ok_1, !prof !0
idx_trap_1:
  call void @__blood_trap_bounds(ptr @.site_.fn_c3818683781fe1d9448ee8345a8ab5af_0, i64 %r_2, i64 %arg_0_len) #1
  unreachable
idx_ok_1:
  %gep_s_2 = getelementptr inbounds i64, ptr %arg_0_ptr, i64 %r_2
  %r_3 = load i64, ptr %gep_s_2, align 8
  ret i64 %r_3
}
define internal fastcc noundef i64 @blood$probe_probe.residue$73b58360f6bb7b07906ec04e1cc63403(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint align 64 #0 {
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
  %r_5 = urem i64 %r_3, %r_4
  store i64 %r_5, ptr %slot_2, align 8
  br label %bb_4
bb_3:
  br label %bb_1
bb_4:
  %r_6 = load i64, ptr %slot_2, align 8
  ret i64 %r_6
}
define internal fastcc noundef i64 @blood$probe_probe.rotateMix$477604890b28541e3c2b2d1cccef06f7(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint nofree nosync memory(argmem: read) willreturn mustprogress #0 {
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
  %r_4 = load i64, ptr %slot_1, align 8
  %r_5 = sub i64 64, %r_4
  %r_6 = load i64, ptr %slot_0, align 8
  %shw_1 = and i64 %r_5, 63
  %r_7 = lshr i64 %r_6, %shw_1
  %r_8 = or i64 %r_2, %r_7
  ret i64 %r_8
}
define internal fastcc noundef i64 @blood$probe_probe.twiceDiv$ebac85b6cbad371785591b88cdc2ccb4(i64 noundef %arg_0, i64 noundef %arg_1) inlinehint #0 {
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
  call void @__blood_trap_division_by_zero(ptr @.site_.fn_ebac85b6cbad371785591b88cdc2ccb4_1) #1
  unreachable
dz_nz_0:
  %r_2 = udiv i64 %r_0, %r_1
  %r_3 = load i64, ptr %slot_1, align 8
  %dz_1 = icmp eq i64 %r_3, 0
  br i1 %dz_1, label %dz_trap_1, label %dz_nz_1, !prof !0
dz_trap_1:
  call void @__blood_trap_division_by_zero(ptr @.site_.fn_ebac85b6cbad371785591b88cdc2ccb4_0) #1
  unreachable
dz_nz_1:
  %r_4 = udiv i64 %r_2, %r_3
  ret i64 %r_4
}
define internal fastcc noundef i64 @blood$probe_probe.twiceRead$90c325d85f1c07fe4a49201e98033d97(ptr noalias readonly nocapture align 8 %arg_0_ptr, i64 noundef %arg_0_len, i64 noundef %arg_1) inlinehint #0 {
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
  call void @__blood_trap_bounds(ptr @.site_.fn_90c325d85f1c07fe4a49201e98033d97_1, i64 %r_0, i64 %arg_0_len) #1
  unreachable
idx_ok_0:
  %gep_s_1 = getelementptr inbounds i64, ptr %arg_0_ptr, i64 %r_0
  %r_1 = load i64, ptr %gep_s_1, align 8
  %r_2 = load i64, ptr %slot_1, align 8
  %gep_s_2 = getelementptr inbounds i64, ptr %arg_0_ptr, i64 %r_2
  %r_3 = load i64, ptr %gep_s_2, align 8
  %ovp_3 = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %r_1, i64 %r_3)
  %ovb_3 = extractvalue { i64, i1 } %ovp_3, 1
  br i1 %ovb_3, label %ov_trap_3, label %ov_ok_3, !prof !0
ov_trap_3:
  call void @__blood_trap_integer_overflow(ptr @.site_.fn_90c325d85f1c07fe4a49201e98033d97_0) #1
  unreachable
ov_ok_3:
  %r_4 = extractvalue { i64, i1 } %ovp_3, 0
  ret i64 %r_4
}
