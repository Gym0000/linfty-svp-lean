import LinftySVP.Layered.Impl.Terminal.MatrixDet

/-! The n consecutive unit-column determinant calls of prepareLabels.
Each signed entry is written at the original coordinate's own address. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.CofactorPass
open Algorithm Structured Kit Model Prime.Prepare MatrixFill
open private Machine.determinant from LinftySVP.Layered.Impl.Terminal.Index

structure Arena (a : Input) (w : Window) (s M : ℕ) : Prop where
  parent : w.ptr ≤ s
  slots : s+44 ≤ M
  source : w.ptr+2+2*(a.n*a.n) ≤ M
  capacity : M+3*(a.n*a.n)+a.n ≤ w.hi

def base (M n : ℕ) := M+3*(n*n)
def saveOps : Ops := [.store 189 184,.add 189 189 Machine.one,.add 180 180 Machine.one]
def sweep := Machine.counted 190 (.seq Machine.determinant (block saveOps))
def regs := MatrixFill.detRegs ∪ {180,189}
def writes (M n : ℕ) := regs ∪ Finset.Ico M (base M n+n)
def fixedRegs : Finset ℕ := {0,181,182,240,241,242,243,244}

structure Fixed (a : Input) (w : Window) (s M : ℕ) (j : Fin a.n) (m : Memory) : Prop where
  raw : Packet.Stored m (w.ptr+2) (pairs (entries a.B))
  parent : m 0=w.ptr
  rest : Bootstrap.Restored s m
  matrixPtr : m (s+36)=M
  dimension : m (s+37)=a.n
  pivot : m 181=j.val
  denominator : m 182=denominator a.B

theorem Fixed.keep {a w s M j m u} (h : Fixed a w s M j m) (A : Arena a w s M)
    (reg : ∀ i ∈ fixedRegs, u i=m i) (heap : ∀ i, w.ptr ≤ i → i < M → u i=m i) : Fixed a w s M j u := by
  obtain ⟨lo,gap,input,cap⟩ := A
  refine ⟨?_,(reg 0 (by decide)).trans h.parent,
    ⟨(reg 240 (by decide)).trans h.rest.zero,(reg 241 (by decide)).trans h.rest.one,
     (reg 242 (by decide)).trans h.rest.two,(reg 243 (by decide)).trans h.rest.three,(reg 244 (by decide)).trans h.rest.spill⟩,
    (heap _ (by omega) (by omega)).trans h.matrixPtr,(heap _ (by omega) (by omega)).trans h.dimension,
    (reg 181 (by decide)).trans h.pivot,(reg 182 (by decide)).trans h.denominator⟩
  intro i hi
  rw [pairs_length,entries_length] at hi
  exact (heap _ (by omega) (by omega)).trans (h.raw i (by rwa [pairs_length,entries_length]))

theorem reg_high {i : ℕ} (high : 256 < i) : i ∉ regs := fun h =>
  Nat.not_lt_of_ge high (Finset.mem_range.mp ((by decide : regs ⊆ Finset.range 257) h))

theorem det_high {i : ℕ} (high : 256 < i) : i ∉ detRegs := fun h => reg_high high (Finset.mem_union_left _ h)

theorem Fixed.det_keep {a w s M j m u} (h : Fixed a w s M j m) (A : Arena a w s M)
    (f : SameOutside (detWrites M a.n) m u) : Fixed a w s M j u := by
  have above := w.above; have low := A.parent; have slots := A.slots
  apply h.keep A
  · intro i hi
    have bound := Finset.mem_range.mp ((by decide : fixedRegs ⊆ Finset.range 257) hi)
    have ne := Finset.disjoint_left.mp (by decide : Disjoint fixedRegs detRegs) hi
    exact f i (by simp [detWrites,ne,Finset.mem_Ico]; omega)
  · intro i hi hM
    exact f i (by simp [detWrites,det_high (by omega : 256 < i),Finset.mem_Ico]; omega)

private theorem save {w : Window} {m : Memory} {p i : ℕ} {v : ℤ} (pos : m 189=p)
    (sel : m 180=(i+1 : ℕ)) (one : m 241=1) (res : m 184=v) (low : 257 < p) (room : p < w.hi)
    (bound : i+1 ≤ w.hi) (wide : bits v ≤ (w.env 0).width) :
    let u := evalBlock saveOps m
    Steps w (block saveOps) m u 3 ∧ SameOutside ({p,180,189}:Finset ℕ) m u ∧
      u p=v ∧ u 189=((p+1 : ℕ) : ℤ) ∧ u 180=((i+2 : ℕ) : ℤ) := by
  have pw : addressBits p ≤ (w.env 0).width := Merge.Rank.address_word w room.le
  have iw : bits ((i : ℤ)+1) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w bound
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have sp (a : ℕ) (h : a ≤ 256) : a ≠ p := by omega
  have ps (a : ℕ) (h : a ≤ 256) : p ≠ a := by omega
  have safe : safeBlock w saveOps m := by
    simp (disch := omega) [saveOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      memoryAddresses,operands,pos,sel,one,res,sp,pw,iw,ow,wide]; omega
  have fr : writesIn {p,180,189} saveOps m := by
    simp [saveOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,pos]
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by simp (disch := omega) [saveOps,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,pos,sel,one,res,sp,ps] <;> omega⟩

theorem path {a w s M j m} (A : Arena a w s M) (fixed : Fixed a w s M j m) (wide : stdWidth a ≤ w.width)
    (selector : m 180=1) (head : m 189=(base M a.n : ℤ)) (count : m 190=a.n) :
    ∃ u k, Steps w sweep m u k ∧ k ≤ (detFuel a.n+7)*a.n+3 ∧
      SameOutside (insert 190 (insert ctl (writes M a.n))) m u ∧
      ∀ i : Fin a.n, u (base M a.n+i.val)=signed a j (some i) := by
  let C := base M a.n
  let I := fun i u => Fixed a w s M j u ∧ u 180=((i+1 : ℕ) : ℤ) ∧ u 189=((C+i : ℕ) : ℤ) ∧
    ∀ t : Fin a.n, t.val < i → u (C+t.val)=signed a j (some t)
  have lo := A.parent; have slots := A.slots; have src := A.source; have cap := A.capacity
  have above := w.above; have pos := a.valid.1
  have Cval : C=M+3*(a.n*a.n) := rfl
  have reg (i : ℕ) (low : i ≤ 256) (ne : i ∉ regs) : i ∉ writes M a.n := by simp [writes,ne,Finset.mem_Ico]; omega
  have stable (i : ℕ) (v : Memory) (addr : ℕ) (x : ℤ) (wh : addr=(190 : Fin 256).val ∨ addr=ctl)
      (h : I i v) : I i (v.update addr x) := by
    rcases wh with rfl|rfl
    all_goals refine ⟨h.1.keep A ?_ ?_,?_,?_,?_⟩
    all_goals first
      | (intro t ht; have h := (by decide : Disjoint fixedRegs ({190,ctl}:Finset ℕ)); have := Finset.disjoint_left.mp h ht
         simp [Finsupp.update_apply,show ctl=256 by rfl] at *; omega)
      | (intro t ht ht'; simp [Finsupp.update_apply,show ctl=256 by rfl,show t≠190 by omega,show t≠256 by omega])
      | (simpa [Finsupp.update_apply,show ctl=256 by rfl] using h.2.1)
      | (simpa [Finsupp.update_apply,show ctl=256 by rfl] using h.2.2.1)
      | (intro t ht; simpa [Finsupp.update_apply,show ctl=256 by rfl,show C+t.val≠190 by omega,show C+t.val≠256 by omega] using h.2.2.2 t ht)
  have go (i : ℕ) (hi : i<a.n) (v : Memory) (h : I i v) (_ : v 190=((a.n-i : ℕ) : ℤ)) (_ : v 241=1) :
      ∃ t k, Steps w (.seq Machine.determinant (block saveOps)) v t k ∧ k ≤ detFuel a.n+3 ∧
        SameOutside (writes M a.n) v t ∧ I (i+1) t := by
    let idx : Fin a.n := ⟨i,hi⟩
    let f := h.1
    obtain ⟨u,k,run,b,fr,word,_⟩ := determinant_run j (some idx) f.raw f.parent f.rest f.matrixPtr f.dimension
      h.2.1 f.pivot f.denominator (by omega) (by omega) src (by omega) wide
    have fixed' := f.det_keep A fr
    have lowreg (x : ℕ) (small : x ≤ 256) (notReg : x ∉ detRegs) := fr x (by simp [detWrites,notReg,Finset.mem_Ico]; omega)
    obtain ⟨put,g,out,next,inc⟩ := save ((lowreg 189 (by decide) (by decide)).trans h.2.2.1)
      ((lowreg 180 (by decide) (by decide)).trans h.2.1) fixed'.rest.one word (by omega) (by omega) (by omega) (signed_width a j (some idx) wide)
    have both := fr.union_trans g
    have sub : detWrites M a.n ∪ {C+i,180,189} ⊆ writes M a.n := by
      intro x hx; simp only [detWrites,writes,regs,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hx ⊢
      rcases hx with (e|e)|e|e|e <;> first | exact .inl (.inl e) | exact .inl (.inr (.inl e)) | exact .inl (.inr (.inr e)) | right; dsimp [base]; omega
    refine ⟨_,_,run.seq put,by omega,both.mono sub,fixed'.keep A ?_ ?_,inc,by simpa only [Nat.add_assoc] using next,?_⟩
    · intro x hx
      have b := Finset.mem_range.mp ((by decide : fixedRegs ⊆ Finset.range 257) hx)
      have out := Finset.disjoint_left.mp (by decide : Disjoint fixedRegs ({180,189}:Finset ℕ)) hx
      apply g; simp at out ⊢; omega
    · intro x xl xh; apply g; simp; omega
    · intro t ht
      by_cases eq : t.val=i
      · have e : t=idx := Fin.ext eq
        simpa [e,idx] using out
      · have a := h.2.2.2 t (by omega)
        have far := det_high (by omega : 256<C+t.val)
        exact (g _ (by simp; omega)).trans ((fr _ (by simp [detWrites,far,Finset.mem_Ico]; omega)).trans a)
  have init : I 0 m := ⟨fixed,selector,by simpa using head,by intros; omega⟩
  obtain ⟨u,k,run,b,fr,out⟩ := counted_rows (r := 190) a.n (detFuel a.n+3) I (by change 256 < _; omega)
    (by omega) (by decide) (reg _ (by decide) (by decide)) (reg _ (by decide) (by decide)) stable go init count fixed.rest.one
  exact ⟨u,k,run,b,fr,fun i => out.2.2.2 i i.isLt⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.CofactorPass
