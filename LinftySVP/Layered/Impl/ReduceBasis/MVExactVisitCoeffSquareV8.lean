import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallHeadersV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel C5 SlideMemory VisitAccess
set_option maxRecDepth 35000
set_option maxHeartbeats 6500000

private def coeffSlice : Program :=
  [ .const 155 1, .add 155 3 155, .load 50 155, .const 155 4,
    .add 155 3 155, .load 51 155, .const 155 19, .add 155 3 155,
    .load 52 155, .jmpPos 50 207, .const 256 1, .jmpPos 256 321,
    .const 74 1, .const 72 0, .add 70 52 72, .const 71 1,
    .mul 73 50 50, .jmpPos 73 215, .const 256 1, .jmpPos 256 221,
    .sub 73 73 74, .mul 75 73 71, .add 75 70 75, .store 75 72,
    .const 256 1, .jmpPos 256 212, .add 73 50 72, .add 71 50 74,
    .const 72 1, .jmpPos 73 227, .const 256 1, .jmpPos 256 233,
    .sub 73 73 74, .mul 75 73 71, .add 75 70 75, .store 75 72,
    .const 256 1, .jmpPos 256 224, .load 21 51, .const 57 0,
    .sub 58 57 21, .jmpPos 58 240, .const 59 1, .const 256 1,
    .jmpPos 256 241, .const 59 (-1), .store 52 59, .mul 20 21 59,
    .const 54 1, .const 56 1, .sub 55 50 56, .jmpPos 55 249,
    .const 256 1, .jmpPos 256 321, .add 59 51 54, .load 21 59,
    .mul 58 21 21, .jmpPos 58 255, .const 256 1, .jmpPos 256 317,
    .const 40 0, .sub 36 40 20, .sub 37 40 21, .jmpPos 36 262,
    .const 41 1, .const 256 1, .jmpPos 256 263, .const 41 (-1),
    .jmpPos 37 267, .const 42 1, .const 256 1, .jmpPos 256 268,
    .const 42 (-1), .mul 30 20 41, .mul 33 21 42, .const 31 1,
    .const 32 0, .const 34 0, .const 35 1, .jmpPos 30 277,
    .const 256 1, .jmpPos 256 291, .ediv 36 33 30, .emod 37 33 30,
    .mul 38 36 31, .sub 38 34 38, .mul 39 36 32, .sub 39 35 39,
    .add 33 30 40, .add 34 31 40, .add 35 32 40, .add 30 37 40,
    .add 31 38 40, .add 32 39 40, .const 256 1, .jmpPos 256 274,
    .mul 34 34 41, .mul 35 35 42, .ediv 43 20 33, .ediv 44 21 33,
    .sub 60 50 50, .add 20 33 60, .add 60 50 60, .jmpPos 60 301,
    .const 256 1, .jmpPos 256 317, .sub 60 60 56, .mul 61 60 50,
    .add 61 52 61, .add 62 61 54, .load 63 61, .load 64 62,
    .mul 65 63 43, .mul 66 64 44, .add 65 65 66, .mul 66 64 34,
    .mul 67 63 35, .sub 66 66 67, .store 61 65, .store 62 66,
    .const 256 1, .jmpPos 256 298, .add 54 54 56, .sub 55 55 56,
    .const 256 1, .jmpPos 256 246 ]
private theorem coeffCode : verifyRows (sliceRow 195 coeffSlice) 0 program=true := by decide +kernel

private def counters (fp zp r Z pc : ℕ) (u : Memory) : Prop :=
  if pc < 196 then True else
  if pc < 197 then u 155=1 else
  if pc < 198 then u 155=(fp+1:ℕ) else
  if pc < 199 then u 50=r else
  if pc < 200 then u 155=4 ∧ u 50=r else
  if pc < 201 then u 155=(fp+4:ℕ) ∧ u 50=r else
  if pc < 244 then u 50=r ∧ u 51=zp else
  if pc < 245 then u 50=r ∧ u 51=zp ∧ u 54=1 else
  if pc < 246 then u 50=r ∧ u 51=zp ∧ u 54=1 ∧ u 56=1 else
  if pc < 248 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r else
  if pc < 249 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r ∧ u 256=1 else
  if pc < 250 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r ∧ u 54<(r:ℤ) else
  if pc < 251 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r ∧ u 54<(r:ℤ) ∧ u 59=(zp:ℤ)+u 54 else
  if pc < 252 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r ∧ bits (u 21)≤Z else
  if pc < 253 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r ∧ bits (u 58)≤2*Z else
  if pc < 318 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r else
  if pc < 319 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=(r:ℤ)+1 else
  if pc < 321 then u 51=zp ∧ u 56=1 ∧ 0≤u 54 ∧ u 54+u 55=r else
  True

/-- The source pointer in the completion loop is the borrowed coefficient pointer
plus a nonnegative index strictly below rank. -/
private theorem atIndex {u : Memory} {zp r Z : ℕ} {x : ℤ} (lo : 0≤x) (hi : x<(r:ℤ))
    (read : ∀ i : Fin r, bits (u (zp+i.val))≤Z) : bits (u ((zp:ℤ)+x).toNat)≤Z := by
  simpa only [show ((zp:ℤ)+x).toNat=zp+x.toNat by omega] using (read ⟨x.toNat,by omega⟩)

private theorem squareBits {x : ℤ} {Z : ℕ} (h : bits x ≤ Z) : bits (x*x) ≤ 2*Z := by
  have bound := Random.bits_mul_le x x
  omega

private def heapPtr (pc : ℕ) := match pc with
  | 218 | 230 => 75 | 241 => 52 | 313 => 61 | 314 => 62 | _ => 0

private theorem storesChecked : verifyRows (fun pc o => if heapPtr pc=0 then true else
    match o with | .store p _ => p==heapPtr pc | _ => false) 0 program=true := by decide +kernel

private def Context (fp zp r Z pc : ℕ) (u : Memory) := u 3=fp ∧
  (pc<321 → u (fp+1)=r ∧ u (fp+4)=zp ∧ ∀ i : Fin r, bits (u (zp+i.val))≤Z) ∧
  (heapPtr pc≠0 → 257<u (heapPtr pc))

private theorem counterStep {fp zp r Z pc u o} (fetch : program[pc]?=some o)
    (ctx : Context fp zp r Z pc u) (f : counters fp zp r Z pc u) :
    counters fp zp r Z (o.exec pc u).1 (o.exec pc u).2 := by
  apply sliceStep coeffCode (J := Context fp zp r Z) _ _ fetch ctx f
  · intro q n out
    change q≤195 ∨ 321≤q at out
    rcases out with low|high
    · simp [counters,show q<196 by omega]
    · simp [counters, show ¬q<196 by omega, show ¬q<197 by omega, show ¬q<198 by omega, show ¬q<199 by omega, show ¬q<200 by omega, show ¬q<201 by omega, show ¬q<244 by omega, show ¬q<245 by omega, show ¬q<246 by omega, show ¬q<248 by omega, show ¬q<249 by omega, show ¬q<250 by omega, show ¬q<251 by omega, show ¬q<252 by omega, show ¬q<253 by omega, show ¬q<318 by omega, show ¬q<319 by omega, show ¬q<321 by omega]
  · intro j bound n i get context state
    clear fetch ctx f
    change j<126 at bound
    interval_cases j <;> simp [coeffSlice] at get <;> subst i
    all_goals obtain ⟨base,headers,store⟩ := context
    all_goals norm_num [heapPtr,counters] at state store headers
    all_goals (repeat' (guard_hyp state : _ ∧ _; obtain ⟨h,state⟩ := state))
    all_goals (try obtain ⟨rank,coeff,read⟩ := headers)
    all_goals simp only [FasterSVP.RAM.Instr.exec]
    all_goals try (change counters _ _ _ _ (if _ then _ else _) _; split)
    all_goals norm_num [counters,Finsupp.update_apply] <;>
      simp_all (config := {failIfUnchanged := false}) only [Int.toNat_natCast,←Nat.cast_add] <;>
      (repeat' apply And.intro) <;> (try split_ifs) <;> first
        | trivial | omega | (apply atIndex <;> first | assumption | omega)
        | (apply squareBits; assumption)

/-- The tested square uses the width of the coefficient selected on this iteration. -/
theorem coefficientSquare {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r)
    (rp wp cnt : ℕ) (pos : 0<r) {u : Memory} (pre : Known (SlidePlacedInstall.inputs l a rp wp cnt) u)
    {k z} (reach : z∈(run program k (⟨0,u,false,0,0⟩ : State)).support) (pc : z.pc=252) :
    bits (z.mem 58)≤2*zwidth a.coeff := by
  have start := entry_holds l a rp wp cnt pos pre
  have fields := ((known_append ..).mp pre).1
  have go := invariant (P := program) (I := counters l.fp l.zp r (zwidth a.coeff)) quiet
    (s := (⟨0,u,false,0,0⟩ : State)) (by trivial) (fun j v h _ inv o fetch =>
    counterStep fetch (by
      have here := atState l.high start h
      refine ⟨here.2.2,fun early => ⟨(savedBeforeCopy l.high start h (by omega) (Or.inr (Or.inl rfl))).trans ((scalar_holds ..).mp fields.2.2.1),
        (savedBeforeCopy l.high start h (by omega) (Or.inr (Or.inr (Or.inl rfl)))).trans ((scalar_holds ..).mp fields.2.2.2.2.1),?_⟩,?_⟩
      · intro i
        have eq := savedBeforeCopy l.high start h (by omega) (i := l.zp+i.val)
          (Or.inl ⟨by have := l.coeffHigh; omega,by have := l.coeffEnd; omega⟩)
        have rd : u (l.zp+i.val)=a.coeff i := (((known_append ..).mp pre).2.2.1) i
        rw [eq,rd]; exact C5.Widths.coeff_word _ i
      · intro use
        have valid := atFetch program storesChecked fetch
        simp only [Nat.zero_add,use,ite_false] at valid
        cases o <;> try contradiction
        rename_i p d
        rw [←(beq_iff_eq.mp valid)]
        have access := dataAt l.high here fetch
        rcases access with ⟨n,_,_,_,_,addr⟩|big|⟨_,high⟩ <;> (have := l.high; omega)) inv) k z reach
  rw [pc] at go; norm_num [counters] at go; tauto

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
