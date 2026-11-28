import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallHeadersV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel SlideMemory VisitAccess
attribute [local irreducible] chart program

private def outputSlice : Program :=
  [ .const 155 1, .add 155 3 155, .load 152 155, .const 155 1,
    .add 155 3 155, .load 153 155, .mul 152 152 153, .add 152 152 152,
    .const 155 48, .add 155 3 155, .store 155 152, .const 155 48,
    .add 155 3 155, .load 161 155, .const 155 42, .add 155 3 155,
    .load 164 155, .const 155 10, .add 155 3 155, .load 166 155,
    .const 178 0, .sub 179 161 178, .jmpPos 179 7872, .const 256 1,
    .jmpPos 256 7881, .add 140 164 178, .load 141 140, .add 140 166 178,
    .store 140 141, .const 130 1, .add 178 178 130, .sub 179 161 178,
    .const 256 1, .jmpPos 256 7869 ]

private theorem outputCode : verifyRows (sliceRow 7847 outputSlice) 0 program=true := by decide +kernel

private def copying (pc fp r dst : ℕ) (u : Memory) : Prop :=
  let n : ℤ := 2*((r:ℤ)*r)
  match pc with
  | 7848 => u 155=1
  | 7849 => u 155=(fp+1:ℕ)
  | 7850 => u 152=r
  | 7851 => u 155=1 ∧ u 152=r
  | 7852 => u 155=(fp+1:ℕ) ∧ u 152=r
  | 7853 => u 152=r ∧ u 153=r
  | 7854 => u 152=(r:ℤ)*r
  | 7855 => u 152=n
  | 7856 => u 152=n ∧ u 155=48
  | 7857 => u 152=n ∧ u 155=(fp+48:ℕ)
  | 7858 => u (fp+48)=n
  | 7859 => u 155=48 ∧ u (fp+48)=n
  | 7860 => u 155=(fp+48:ℕ) ∧ u (fp+48)=n
  | 7861 | 7862 | 7863 | 7864 => u 161=n
  | 7865 => u 161=n ∧ u 155=10
  | 7866 => u 161=n ∧ u 155=(fp+10:ℕ)
  | 7867 => u 161=n ∧ u 166=dst
  | 7868 | 7870 | 7876 | 7878 => u 161=n ∧ u 166=dst ∧ 0≤u 178
  | 7879 => u 161=n ∧ u 166=dst ∧ 0≤u 178 ∧ u 179=u 161-u 178
  | 7869 => u 161=n ∧ u 166=dst ∧ 0≤u 178 ∧ u 179=u 161-u 178
  | 7871 => u 161=n ∧ u 166=dst ∧ 0≤u 178 ∧ u 256=1
  | 7880 => u 161=n ∧ u 166=dst ∧ 0≤u 178 ∧ u 256=1 ∧ u 179=u 161-u 178
  | 7872 | 7873 | 7874 => u 161=n ∧ u 166=dst ∧ 0≤u 178 ∧ u 178<n
  | 7875 => u 161=n ∧ u 166=dst ∧ 0≤u 178 ∧ u 178<n ∧ u 140=(dst:ℤ)+u 178
  | 7877 => u 161=n ∧ u 166=dst ∧ 0≤u 178 ∧ u 130=1
  | _ => True

private def copyCtx (pc fp r dst : ℕ) (u : Memory) : Prop :=
  u 3=fp ∧ (pc < 7867 → u (fp+1)=r ∧ u (fp+10)=dst)

private theorem copyStep {pc fp r dst u o} (high : 257 < fp) (outHigh : 257 < dst)
    (fetch : program[pc]?=some o) (ctx : copyCtx pc fp r dst u) (f : copying pc fp r dst u) :
    copying (o.exec pc u).1 fp r dst (o.exec pc u).2 := by
  apply sliceStep outputCode (I := fun pc u => copying pc fp r dst u) (J := fun pc u => copyCtx pc fp r dst u) _ _ fetch ctx f
  · intro q u outside
    change q ≤ 7847 ∨ 7881 ≤ q at outside
    unfold copying; split <;> first | trivial | omega
  · intro j hj u o get context state
    change j < 34 at hj
    interval_cases j <;> simp [outputSlice] at get <;> subst o
    all_goals clear fetch ctx f
    all_goals norm_num [copying,copyCtx] at context state
    all_goals (try obtain ⟨base,rank,output⟩ := context) <;> (repeat' obtain ⟨hyp,state⟩ := state)
    all_goals simp only [FasterSVP.RAM.Instr.exec]
    all_goals try (change copying (if _ then _ else _) _ _ _ _; split)
    all_goals norm_num [copying,Finsupp.update_apply] <;>
      simp_all (config := {failIfUnchanged := false}) only [Int.toNat_natCast,←Nat.cast_add]
    all_goals (repeat' apply And.intro) <;> (try split_ifs) <;> (try trivial) <;> (try omega) <;> (try ring)

/-- The final store writes the current word of the output matrix. -/
theorem outputAddress {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r)
    (rp wp cnt : ℕ) (pos : 0 < r) {u : Memory} (pre : Known (SlidePlacedInstall.inputs l a rp wp cnt) u)
    {k z} (reach : z∈(run program k (⟨0,u,false,0,0⟩ : State)).support) (pc : z.pc=7875) :
    (z.mem 140).toNat∈Finset.Ico l.dst (l.dst+2*(r*r)) := by
  have start := entry_holds l a rp wp cnt pos pre
  have head : u (l.fp+1)=r ∧ u (l.fp+10)=l.dst := by
    change Known (SlidePlacedInstall.inputs l a rp wp cnt) u at pre
    simp only [SlidePlacedInstall.inputs,SlidePlacedInstall.fields,SlidePlacedInstall.inputFields,SlideFrame.memoryFields,
      List.cons_append,List.nil_append,List.map_cons,List.map_nil,known_cons,known_nil,and_true,field,reg,scalar_holds] at pre
    exact ⟨pre.2.2.1,pre.2.2.2.2.2.1⟩
  have path := invariant (I := fun q n => copying q l.fp r l.dst n) quiet (s := (⟨0,u,false,0,0⟩ : State))
    (by norm_num [copying]) (fun j v h _ inv o fetch => copyStep l.high l.outHigh fetch
      ⟨(atState l.high start h).2.2,fun early =>
        ⟨(savedBeforeCopy l.high start h early (Or.inr (Or.inl rfl))).trans head.1,
        (savedBeforeCopy l.high start h early (Or.inr (Or.inr (Or.inr rfl)))).trans head.2⟩⟩ inv) k z reach
  rw [pc] at path
  norm_num [copying] at path
  simp only [Finset.mem_Ico]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
