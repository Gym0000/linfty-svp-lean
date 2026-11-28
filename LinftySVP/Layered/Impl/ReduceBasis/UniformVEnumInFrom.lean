import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInModel

/-! The table phase `Enum.fromCurrent` in the call window, reduced to the
pending-slot loop `Enum.loop`. Clearing, seeding, the setup charge and the
final collection are proved here; stored vectors are bounded by the model
peak (`enumerate_out_tableW`, `cvp_out_width`). -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

section words
variable {m d : ℕ} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ)

theorem peak_le_base : (C5.enumerate B V t).peak ≤ enumBase B t V := by unfold enumBase; omega
theorem width_le_base : C5.width B ≤ enumBase B t V := by unfold enumBase; omega

end words

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)

theorem storeIn (dst src : R) (p T X : ℕ) (z : ℤ) (cap : 257 ≤ T) (address : p<T) (pw : p.size ≤ X)
    (zw : bits z ≤ X) (P : Memory → Prop) (dv : ∀ u, P u → u dst.val=(p : ℤ)) (sv : ∀ u, P u → u src.val=z) :
    FragW (op (.store dst src)) {p} P (fun b => b p=z) T X := by
  apply FragW.atom _ (by simp [Named.Op.lower])
  · intro w hT hX u h
    have high := cap.trans hT
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,dv u h,sv u h,dst.isLt.trans high,
      src.isLt.trans high,address.trans_le hT,show addressBits p ≤ _ from pw.trans hX,zw.trans hX]
  · intro u h
    constructor
    · simpa [Named.Op.lower,bank,Op.eval,dv u h] using SameOutside.update_singleton u p (u src.val)
    · simp [Named.Op.lower,bank,Op.eval,dv u h,sv u h]

/-- Counted loop in a window: every iteration, the controller and the
terminal test execute below the same height and operand width. -/
theorem FragW.times (i k len : R) (body : Text) (n T X : ℕ) (I : ℕ → Memory → Prop) (W : Finset ℕ)
    (ik : i.val ≠ k.val) (il : i.val ≠ len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W)
    (stable : ∀ j {a b}, SameOutside (cursors i k) a b → I j a → I j b)
    (cap : 257 ≤ T) (width : max 1 n.size ≤ X)
    (step : ∀ j : Fin n, FragW body W
      (fun u => I j.val u ∧ u i.val=(j.val : ℤ) ∧ u k.val=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (I (j.val+1)) T X) :
    FragW (MV.times i k len body) (cursors i k ∪ W)
      (fun u => I 0 u ∧ u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1) (I n) T X := by
  rintro w hT hX m ⟨initial,length,zeroM,oneM⟩
  have room : 256<w.hi := by omega
  have wide : n.size ≤ (w.env 0).width := (le_max_right _ _).trans (width.trans hX)
  have oneWide : bits (1:ℤ) ≤ (w.env 0).width := (le_max_left 1 _).trans (width.trans hX)
  have word {j : ℕ} (le : j ≤ n) : bits (j : ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans wide
  have reg (q : R) : q.val<w.hi := q.isLt.trans room
  have zeroWide : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  let C := cursors i k
  let D := C ∪ W
  let start : Ops := [.const i 0,mov k len]
  let tick : Ops := [inc i,dec k]
  let loop := Named.Stmt.whilePos k (.seq body (Layered.block tick))
  have ctlC : ctl∈C := by simp [C,cursors]
  have free : 45∉C := by simp [C,cursors,show ctl=256 from rfl]; omega
  have distinct (q : R) : q.val≠ctl := by have := q.isLt; change _≠256; omega
  have run (rem j : ℕ) (sum : j+rem=n) (a : Memory) (inv : I j a)
      (ix : a i.val=(j : ℤ)) (left : a k.val=(rem : ℤ)) (one : a 45=1) :
      ∃ v l, Steps w loop a v l ∧ SameOutside D a v ∧ I n v := by
    induction rem generalizing j a with
    | zero =>
      obtain rfl : j=n := by omega
      have fr := (SameOutside.refl C a).update ctlC 1
      exact ⟨_,3,Steps.whileDone (by rw [left]; decide) room (left ▸ zeroWide),
        fr.mono Finset.subset_union_left,stable _ fr inv⟩
    | succ rem ih =>
      have jlt : j<n := by omega
      have lte : rem+1 ≤ n := by omega
      have leftWidth := word lte
      obtain ⟨b,l,st,fr,out⟩ := step ⟨j,jlt⟩ w hT hX a
        ⟨inv,ix,by simpa only [show n-j=rem+1 by omega] using left,one⟩
      have bi := (fr _ fi).trans ix
      have bk := (fr _ fk).trans left
      have bo := (fr _ fo).trans one
      have tickSafe : safeBlock w tick b := by
        have iW := word jlt.le
        have ri := reg i
        have rk := reg k
        have ro : 45<w.hi := by omega
        simp (disch := omega) [tick,inc,dec,MV.one,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,
          Op.instruction,memoryAddresses,operands,Finsupp.update_apply,Ne.symm ik,show 45≠i.val by omega,
          bi,bk,bo,ri,rk,ro,oneWide,show addressBits j ≤ (w.env 0).width from iW,
          show bits ((rem : ℤ)+1) ≤ (w.env 0).width from leftWidth]
      let c := evalBlock tick b
      have tickFrame : SameOutside C b c := evalBlock_frame (by
        simp [C,tick,inc,dec,cursors,writesIn,Op.writeAddress,Named.Op.lower,bank])
      have after := tickFrame.update ctlC 1
      have ic : c i.val=((j+1 : ℕ) : ℤ) := by
        simp [c,tick,inc,dec,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ik,bi,bo]
      have kc : c k.val=(rem : ℤ) := by
        simp [c,tick,inc,dec,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          Ne.symm ik,show 45≠i.val by omega,bk,bo]
      obtain ⟨v,h,tail,gr,last⟩ := ih (j+1) (by omega) (c.update ctl 1) (stable _ after out)
        (by simpa [Finsupp.update_apply,distinct] using ic) (by simpa [Finsupp.update_apply,distinct] using kc)
        ((after 45 free).trans bo)
      exact ⟨v,_,Steps.whileMore (by rw [left]; positivity) room (left ▸ leftWidth)
        (st.seq (Steps.block tick tickSafe)) tail,
        ((fr.mono Finset.subset_union_right).trans (after.mono Finset.subset_union_left)).trans gr,last⟩
  have rs := reg len
  have ri := reg i
  have rk := reg k
  have safe : safeBlock w start m := by
    simp (disch := omega) [start,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,Ne.symm il,show 44≠i.val by omega,length,zeroM,rs,ri,rk,
      show 44<w.hi by omega,zeroWide,show addressBits n ≤ (w.env 0).width from wide]
  let a := evalBlock start m
  have fr : SameOutside C m a := evalBlock_frame (by
    simp [C,start,mov,cursors,writesIn,Named.Op.lower,bank,Op.writeAddress])
  obtain ⟨v,j,path,wr,out⟩ := run n 0 (Nat.zero_add n) a (stable _ fr initial)
    (by simp [a,start,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ik])
    (by simp [a,start,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      Ne.symm il,show 44≠i.val by omega,length,zeroM]) ((fr 45 free).trans oneM)
  exact ⟨v,_,(Steps.block start safe).seq path,(fr.mono Finset.subset_union_left).trans wr,out⟩

theorem clearRuns (p d n T X : ℕ) (hp : 257<p) (cap : 257 ≤ T) (top : p+n*(d+1) ≤ T) (addrW : T.size ≤ X)
    (P : Memory → Prop) (tb : ∀ u, P u → u table.val=(p : ℤ)) (rk : ∀ u, P u → u rank.val=(d : ℤ))
    (num : ∀ u, P u → u slots.val=(n : ℤ)) (lit : ∀ u, P u → Literals u) :
    RunsW Slots.clear P T X := by
  let W : Finset ℕ := {48,150} ∪ Slots.tagCells p d n
  let J (_ : ℕ) (u : Memory) := u 186=(p : ℤ) ∧ u 161=(d : ℤ) ∧ Literals u
  have regOut (k : ℕ) (hk : k<257) (n48 : k≠48) (n150 : k≠150) : k∉W := by
    intro hit
    rcases Finset.mem_union.mp hit with h|h
    · simp at h; omega
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; simp [Slots.atIndex] at hk; omega
  have keepJ {k a b} (h : J k a) {E : Finset ℕ} (sub : E ⊆ W) (fr : SameOutside E a b) : J k b := by
    have f := fr.mono sub
    exact ⟨(f 186 (regOut _ (by decide) (by decide) (by decide))).trans h.1,
      (f 161 (regOut _ (by decide) (by decide) (by decide))).trans h.2.1,
      ⟨(f 44 (regOut _ (by decide) (by decide) (by decide))).trans h.2.2.1,
        (f 45 (regOut _ (by decide) (by decide) (by decide))).trans h.2.2.2.1,
        (f 46 (regOut _ (by decide) (by decide) (by decide))).trans h.2.2.2.2⟩⟩
  have nT := tableSize_le_top top
  have step (j : Fin n) : FragW (seqs [Slots.entry 150 148,op (.store 150 zero)]) W
      (fun u => J j.val u ∧ u 148=(j.val : ℤ) ∧ u 149=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (J (j.val+1)) T X := by
    let k := Slots.atIndex p d j.val
    have ⟨_, endSlot, jT⟩ := slotIndex_bounds j top
    have kT : k < T := by omega
    have sub1 : ({48,(150 : R).val} : Finset ℕ) ⊆ W := by intro x hx; simp at hx; rcases hx with rfl|rfl <;> simp [W]
    have sub2 : ({k} : Finset ℕ) ⊆ W := by
      intro x hx; simp at hx; subst hx; exact Finset.mem_union_right _ (Slots.tag_mem j)
    have e1 := ((FragW.ofIn (UniformPrepared.slotEntryIn 150 148 p d j.val T X (by decide) cap addrW kT.le
      (by omega) jT) le_rfl le_rfl).weaken
      (P' := fun u => J j.val u ∧ u 148=(j.val : ℤ) ∧ u 149=((n-j.val : ℕ) : ℤ) ∧ u 45=1)
      (fun u h => ⟨h.1.1,h.1.2.1,h.2.1,h.2.2.2⟩) (fun _ => id)).retain sub1
      (S := fun b => J j.val b ∧ b 150=(k : ℤ)) (fun a b h fr out => ⟨keepJ (k := j.val) h.1 sub1 fr,out⟩)
    have st := (storeIn 150 zero k T X 0 cap kT ((Nat.size_le_size kT.le).trans addrW) (Nat.zero_le _)
      (fun u => J j.val u ∧ u 150=(k : ℤ)) (fun _ h => h.2) (fun _ h => h.1.2.2.1)).retain sub2
      (S := J (j.val+1)) (fun a b h fr _ => keepJ (k := j.val+1) ⟨h.1.1,h.1.2.1,h.1.2.2⟩ sub2 fr)
    exact e1.seq (st.seq (FragW.skip W _ T X))
  have free (x : ℕ) (e : x=148 ∨ x=149 ∨ x=45) : x∉W := by
    rcases e with rfl|rfl|rfl <;> exact regOut _ (by decide) (by decide) (by decide)
  have lp := FragW.times 148 149 slots _ n T X J W (by decide) (by decide) (by decide) (by decide)
    (free _ (by simp)) (free _ (by simp)) (free _ (by simp))
    (fun j a b fr h => ⟨(fr 186 (by decide)).trans h.1,(fr 161 (by decide)).trans h.2.1,
      local_literals (fr.mono (by decide : cursors 148 149 ⊆ locals 150)) h.2.2⟩) cap
    (max_le ((Nat.size_le_size (show 1 ≤ T by omega)).trans addrW) ((Nat.size_le_size nT).trans addrW)) step
  exact (lp.weaken (fun u h => ⟨⟨tb u h,rk u h,lit u h⟩,num u h,(lit u h).1,(lit u h).2.1⟩) (fun _ => id)).runs

/-- Write the active tag and copy the coefficient vector into the slot payload. -/
theorem installSlotW {d} (src : R) (sh : 120 ≤ src.val) (ne : src.val ≠ Relax.old.val)
    (z : Coeff d) (dp k T X : ℕ) (high : 257 < dp) (sep : dp + d ≤ k)
    (cap : 257 ≤ T) (kT : k + 1 + d ≤ T) (addrW : T.size ≤ X) (vals : ∀ i, bits (z i) ≤ X) :
    FragW (UniformVEnum.tagCopy src) (Relax.storeWrites k d)
      (fun a => a Relax.slot.val = (k : ℤ) ∧ a src.val = (dp : ℤ) ∧ a rank.val = (d : ℤ) ∧
        Literals a ∧ CoeffAt a dp z) (fun _ => True) T X := by
  let D := Relax.storeWrites k d
  let P0 (a : Memory) := a Relax.slot.val = (k : ℤ) ∧ a src.val = (dp : ℤ) ∧ a rank.val = (d : ℤ) ∧
    Literals a ∧ CoeffAt a dp z
  let P1 (c : Memory) := c Relax.old.val = ((k + 1 : ℕ) : ℤ) ∧ c src.val = (dp : ℤ) ∧ c rank.val = (d : ℤ) ∧
    Literals c ∧ CoeffAt c dp z
  have w2 : bits (2 : ℤ) ≤ X := by
    have h2 : bits (2 : ℤ) = 2 := by decide
    have hT := (Nat.size_le_size cap).trans addrW
    have : (257 : ℕ).size = 9 := by decide
    omega
  have s1 : FragW (op (.store Relax.slot two)) D P0 P0 T X := by
    have sub : ({k} : Finset ℕ) ⊆ D := Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (by simp [words]))
    apply (storeIn Relax.slot two k T X 2 cap (by omega) ((Nat.size_le_size (by omega : k ≤ T)).trans addrW) w2 P0
      (fun _ h => h.1) (fun _ h => h.2.2.2.1.2.2)).retain sub
    intro a b h ab _
    have rg (r : R) := ab r.val (by have := r.isLt; simp; omega)
    refine ⟨(rg Relax.slot).trans h.1, (rg src).trans h.2.1, (rg rank).trans h.2.2.1,
      ⟨(rg zero).trans h.2.2.2.1.1, (rg MV.one).trans h.2.2.2.1.2.1, (rg two).trans h.2.2.2.1.2.2⟩, ?_⟩
    rcases h.2.2.2.2 with h0 | ⟨_, hvals⟩
    · omega
    · exact Or.inr ⟨high, fun i => (ab _ (by have := i.isLt; simp; omega)).trans (hvals i)⟩
  have s2 : FragW (op (.add Relax.old Relax.slot MV.one)) D P0 P1 T X := by
    have sub : ({190} : Finset ℕ) ⊆ D := Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by simp))
    have wk : bits (k : ℤ) ≤ X := (Nat.size_le_size (by omega : k ≤ T)).trans addrW
    have w1 : bits (1 : ℤ) ≤ X := (Nat.size_le_size (by omega : 1 ≤ T)).trans addrW
    apply ((addWordW Relax.old Relax.slot MV.one k 1 T X cap wk w1).weaken (P' := P0)
      (fun _ h => ⟨h.1, h.2.2.2.1.2.1⟩) (fun _ h => by simpa [Nat.cast_add] using h)).retain sub
    intro _ _ h fr ptr
    exact ⟨ptr, (fr _ (by simpa [Relax.old] using ne)).trans h.2.1, (fr _ (by decide)).trans h.2.2.1,
      local_literals (fr.mono (by decide : ({190} : Finset ℕ) ⊆ locals 191)) h.2.2.2.1,
      h.2.2.2.2.bank fr (by decide)⟩
  have s3 : FragW (copyZ Relax.old src) D P1 (fun _ => True) T X := by
    have sub : vecTemps ∪ words (k + 1) d ⊆ D :=
      Finset.union_subset_union (Finset.subset_insert _ _) (by intro x hx; simp [words] at hx ⊢; omega)
    exact (FragW.ofIn (UniformPrepared.copyIn Relax.old src (k + 1) dp T X z (by omega) (by decide) sh
      (Or.inr (Or.inl (by omega))) (Or.inr (by omega)) kT addrW vals) le_rfl le_rfl).retain sub (fun _ _ _ _ _ => trivial)
  exact s1.seq (s2.seq (s3.seq (FragW.skip D _ T X)))

theorem seedRuns {d} (z : Coeff d) (zp tb n T X : ℕ) (hz : 257<zp) (sep : zp+d ≤ tb) (inside : C5.parity z<n)
    (cap : 257 ≤ T) (top : tb+n*(d+1) ≤ T) (addrW : T.size ≤ X)
    (keyW : addressBits zp+addressBits d+d+zwidth z+1 ≤ X) (vals : ∀ i, bits (z i) ≤ X)
    (P : Memory → Prop) (cur : ∀ u, P u → u current.val=(zp : ℤ)) (rk : ∀ u, P u → u rank.val=(d : ℤ))
    (tbl : ∀ u, P u → u table.val=(tb : ℤ)) (lit : ∀ u, P u → Literals u) (vec : ∀ u, P u → CoeffAt u zp z) :
    RunsW Enum.seedCurrent P T X := by
  let j := C5.parity z
  let k := Slots.atIndex tb d j
  have bounds := slotIndex_bounds (⟨j, inside⟩ : Fin n) top
  have kT : k + 1 + d ≤ T := bounds.2.1
  have jT : j ≤ T := bounds.2.2
  have low : zp + d ≤ k := sep.trans bounds.1
  let D := Enum.seedRegs ∪ words k (d+1)
  have regD (E : Finset ℕ) (sub : E ⊆ Enum.seedRegs) : E ⊆ D := sub.trans Finset.subset_union_left
  let S0 (u : Memory) := u table.val=(tb : ℤ) ∧ u rank.val=(d : ℤ) ∧ Literals u ∧ u current.val=(zp : ℤ) ∧ CoeffAt u zp z
  have keepS {a b : Memory} (h : S0 a) {E : Finset ℕ} (sub : E ⊆ locals 257) (n1 : (186 : ℕ)∉E) (n2 : (161 : ℕ)∉E)
      (n3 : (169 : ℕ)∉E) (fr : SameOutside E a b) : S0 b :=
    ⟨(fr _ n1).trans h.1,(fr _ n2).trans h.2.1,local_literals (fr.mono sub) h.2.2.1,(fr _ n3).trans h.2.2.2.1,
      h.2.2.2.2.bank fr (sub.trans (by intro x hx; simp [locals,show ctl=256 from rfl] at hx; simp [Face.bankArea]; omega))⟩
  have k1 : FragW (keyOf current 191) D S0 (fun v => S0 v ∧ v 191=(j : ℤ)) T X := by
    apply ((FragW.ofIn (UniformPrepared.keyIn z current 191 zp hz) (by change zp+d ≤ T; omega) keyW).weaken
      (P' := S0) (fun u h => ⟨h.2.2.2.1,h.2.1,h.2.2.1,fun i => by
        rcases h.2.2.2.2 with h0|h0
        · omega
        · exact h0.2 i⟩) (fun _ => id)).retain (regD _ (by decide))
    intro a b h fr q
    exact ⟨keepS h (by decide) (by decide) (by decide) (by decide) fr,q⟩
  have k2 : FragW (Slots.entry 192 191) D (fun v => S0 v ∧ v 191=(j : ℤ)) (fun v => S0 v ∧ v 192=(k : ℤ)) T X := by
    apply ((FragW.ofIn (UniformPrepared.slotEntryIn 192 191 tb d j T X (by decide) cap addrW (show k ≤ T by omega) (by omega) jT)
      le_rfl le_rfl).weaken (fun u h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.1.2.1⟩) (fun _ => id)).retain (regD _ (by decide))
    intro a b h fr q
    exact ⟨keepS h.1 (by decide) (by decide) (by decide) (by decide) fr,q⟩
  have tail : RunsW (seqs [Layered.block [.store 192 two, .add 190 192 MV.one], copyZ 190 current])
      (fun v => S0 v ∧ v 192 = (k : ℤ)) T X := by
    have copy := installSlotW current (by decide) (by decide) z zp k T X hz low cap kT addrW vals
    have linked : Impl.Grid.Link.Equiv (UniformVEnum.tagCopy current)
        (seqs [Layered.block [.store 192 two, .add 190 192 MV.one], copyZ 190 current]) := by
      intro pc
      simp [UniformVEnum.tagCopy, Relax.slot, Relax.old, Layered.block, seqs, List.append_assoc, Nat.add_assoc] <;> rfl
    exact (copy.equiv linked).runs.weaken (fun _ h => ⟨h.2, h.1.2.2.2.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2⟩)
  exact (RunsW.after k1 (RunsW.after k2 tail)).weaken (fun u h => ⟨tbl u h, rk u h, lit u h, cur u h, vec u h⟩)

theorem billRuns (d L T X : ℕ) (cap : 257 ≤ T) (ledW : (L+Enum.setupFee d).size ≤ X) (P : Memory → Prop)
    (sl : ∀ u, P u → u slots.val=((2^d : ℕ) : ℤ)) (rk : ∀ u, P u → u rank.val=(d : ℤ)) (lit : ∀ u, P u → Literals u)
    (led : ∀ u, P u → u ledger.val=(L : ℤ)) : RunsW (Layered.block Enum.seedBill) P T X := by
  apply RunsW.block
  intro w hT hX u h
  have s1 : u 187=((2^d : ℕ) : ℤ) := sl u h
  have r1 : u 161=(d : ℤ) := rk u h
  have l1 := lit u h
  have g1 : u 216=(L : ℤ) := led u h
  have rdz {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ ((L+Enum.setupFee d : ℕ) : ℤ)) := int_word ledW hX h0 h1
  have rda {n : ℕ} (h : n ≤ L+Enum.setupFee d) : addressBits n ≤ (w.env 0).width := word_le ledW hX h
  have p0 : (0:ℤ) ≤ 2^d := by positivity
  simp [Enum.seedBill,Enum.remaining,aux,slots,ledger,rank,inc,MV.one,mov,zero,safeBlock,safeOp,Named.Op.lower,bank,
    Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,s1,r1,l1.1,l1.2.1,g1]
  all_goals repeat' apply And.intro
  all_goals first | omega | exact rda (by simp only [Enum.setupFee]; omega) | (apply rdz <;> push_cast [Enum.setupFee] <;> first | omega | linarith)

section fromPhase
variable {m d : ℕ} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk T X : ℕ)

/-- After clearing, seeding and the setup charge. -/
def SeededAt (a : Memory) : Prop :=
  Enum.Frame B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d) (2^d) a ∧
    Slots.At (Enum.seedTable (C5.cvp B V t).out) (Enum.firstSlot zp m d) a ∧
    a Enum.output.val=(Enum.valuesBase zp m d (2^d) : ℤ) ∧
    Ledger a (ops+(C5.cvp B V t).localOps+Enum.setupFee d) (max pk (C5.cvp B V t).peak) ∧
    a Enum.remaining.val=((2^d : ℕ) : ℤ)

end fromPhase

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
