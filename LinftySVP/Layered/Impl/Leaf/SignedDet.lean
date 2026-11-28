import LinftySVP.Layered.Impl.Leaf.Limit
import LinftySVP.Layered.Impl.Prime.BirdOuter

/-! A signed determinant for the leaf inverse, using the physical Bird pass.
The sign recovery preserves the same signed value for zero determinants. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.SignedDet

open Algorithm Structured Model Kit
open Prime.Prepare.Bird
open private pass one_pass swapSet from LinftySVP.Layered.Impl.Prime.BirdOuter

private def finish : Ops :=
  [.load 63 61,.sub 64 6 3,.emod 64 64 4,.mul 64 64 4,.sub 64 3 64,.mul 63 63 64]
def code : Text := .seq (.atom (.sub 69 6 3)) (.seq (.whilePos 69 pass) (block finish))
def writes {n w} (l : Layout w n) := workSet l ∪ {63,64}
def growth (n U : ℕ) := 2*(n+1)*U
def envelope (n U : ℕ) := growth n U^(n+1)

def stage (n : ℕ) (A : Array ℤ) (t : ℕ) : Values :=
  (BirdDet.stepEntry n A)^[t] (BirdDet.get n A)

private theorem growth_pos {n U : ℕ} (one : 1 ≤ U) : 0 < growth n U := by
  unfold growth
  positivity

private theorem stage_bound {n U : ℕ} {A : Array ℤ} (h : magnitude n (BirdDet.get n A) U)
    (t : ℕ) : magnitude n (stage n A t) (growth n U^(t+1)) := by
  induction t with
  | zero =>
    intro i hi j hj
    change (BirdDet.get n A i j).natAbs ≤ (growth n U)^1
    rw [pow_one]
    exact (h i hi j hj).trans (Nat.le_mul_of_pos_left U (by positivity : 0 < 2*(n+1)))
  | succ t ih =>
    intro i hi j hj
    have eq : stage n A (t+1) = BirdDet.stepEntry n A (stage n A t) := by
      simp [stage,Function.iterate_succ_apply']
    rw [eq]
    apply (step_size A (stage n A t) h ih i hi j hj).trans
    calc
      _ ≤ 2*(n+1)*(growth n U^(t+1)*U) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))
      _ = _ := by simp only [pow_succ' (growth n U) (t+1)]; unfold growth; ring

private theorem step_width {w : Window} {n U : ℕ} {A : Array ℤ} {l : Layout w n}
    (one : 1 ≤ U) (h : magnitude n (BirdDet.get n A) U)
    (wide : bits (envelope n U : ℤ) ≤ (w.env 0).width) {t : ℕ} (ht : t+1 ≤ n) :
    Width l (BirdDet.get n A) (stage n A t) U (growth n U^(t+1)) := by
  have positive := growth_pos (n := n) one
  have m : 2*n*(growth n U^(t+1)*U) ≤ envelope n U := by
    calc
      _ ≤ 2*(n+1)*(growth n U^(t+1)*U) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))
      _ = growth n U^(t+2) := by
        rw [show t+2 = (t+1)+1 by omega,pow_succ]; unfold growth; ring
      _ ≤ _ := Nat.pow_le_pow_right positive (by omega)
  exact ⟨one,Nat.one_le_pow _ _ positive,h,stage_bound h t,(cast_bits_le m).trans wide⟩

private theorem iterate {w : Window} {n U : ℕ} {A : Array ℤ} (pos : 0 < n)
    (one : 1 ≤ U) (h : magnitude n (BirdDet.get n A) U)
    (wide : bits (envelope n U : ℤ) ≤ (w.env 0).width)
    (t r : ℕ) (l : Layout w n) (m : Memory) (st : Data l (BirdDet.get n A) (stage n A t) m)
    (left : m 69 = r) (eq : t+r = n-1) :
    ∃ u k, ∃ l' : Layout w n, Steps w (.whilePos 69 pass) m u k ∧
      k ≤ r*(passMax n+3)+3 ∧ SameOutside (workSet l) m u ∧ workSet l' = workSet l ∧
      Data l' (BirdDet.get n A) (stage n A (n-1)) u := by
  induction r generalizing t m l with
  | zero =>
    have room : ctl < w.hi := by change 256 < w.hi; have := l.lowA; have := l.capA; omega
    have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
    refine ⟨_,3,l,Steps.whileDone (by change ¬0 < m 69; omega) room (left ▸ zero),by simp,
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) 1,rfl,?_⟩
    have tEq : t = n-1 := by omega
    exact tEq ▸ st.keep ((SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) 1)
  | succ r ih =>
    have room : ctl < w.hi := by change 256 < w.hi; have := l.lowA; have := l.capA; omega
    have nFits : n ≤ w.hi := (Nat.le_mul_self n).trans (by have := l.capA; omega)
    have ws := step_width (l := l) one h wide (show t+1 ≤ n by omega)
    obtain ⟨v,i,work,wi,save,st',rk⟩ := one_pass ws m st r left (by omega)
    let v' := v.update ctl 1
    have frame : SameOutside (workSet l) m v' :=
      save.update (Finset.mem_union_left _ (by decide : ctl ∈ outerRegs)) 1
    have edge : SameOutside (rowRegs ∪ cellRange l.swap.g (n*n)) v v' :=
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) 1
    have step : stage n A (t+1) = nextValue n (BirdDet.get n A) (stage n A t) := by
      funext i j
      simp [stage,Function.iterate_succ_apply',nextValue,BirdDet.stepEntry_eq]
    have reg : v' 69 = r := by simpa [v',Finsupp.update_apply,show ctl = 256 from rfl] using rk
    obtain ⟨u,j,l',rest,jb,fr,regs,out⟩ := ih (t+1) l.swap v' (step ▸ st'.keep edge) reg (by omega)
    have flag : 0 < m 69 := by rw [left]; positivity
    have ww : bits (m 69) ≤ (w.env 0).width :=
      left ▸ address_word (show r+1 ≤ w.hi by omega)
    refine ⟨u,1+i+2+j,l',Steps.whileMore flag room ww work rest,?_,
      frame.trans ((swapSet l) ▸ fr),regs.trans (swapSet l),out⟩
    rw [Nat.succ_mul]
    omega

private theorem coeff (n : ℕ) : 1-((n%2 : ℕ) : ℤ)*2 = (-1 : ℤ)^n := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> norm_num [h]

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

private theorem final_path {w : Window} {m : Memory} {n p : ℕ} {x : ℤ}
    (dim : m 6 = n) (one : m 3 = 1) (two : m 4 = 2) (ptr : m 61 = p) (raw : m p = x)
    (hn : 0 < n) (nFit : n ≤ w.hi) (pAbove : 257 < p) (pFit : p < w.hi) (word : bits x ≤ (w.env 0).width) :
    let u := evalBlock finish m
    Steps w (block finish) m u 6 ∧ SameOutside {63,64} m u ∧ u 63 = (-1 : ℤ)^(n-1)*x := by
  have wp : addressBits p ≤ (w.env 0).width := address_word (w := w) (addr := p) pFit.le
  have wn : addressBits n ≤ (w.env 0).width := address_word (w := w) (addr := n) nFit
  have d : (n : ℤ)-1 = (n-1 : ℕ) := by rw [Nat.cast_sub hn]; rfl
  have wn' : addressBits (n-1) ≤ (w.env 0).width := address_word (by omega : n-1 ≤ w.hi)
  have e : ((n-1 : ℕ) : ℤ)%2 = ((n-1)%2 : ℕ) := (Int.natCast_emod _ _).symm
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits 2 ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have minWidth : 1 ≤ (w.env 0).width := w1
  have ne : (n-1)%2=0 ∨ (n-1)%2=1 := by omega
  have safe : safeBlock w finish m := by
    rcases ne with hh|hh
    all_goals simp [finish,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,dim,one,two,ptr,raw,d,e,hh,wn',wp,wn,word,w1,w2,
      show bits (-1 : ℤ) = 1 by decide]
    all_goals omega
  have frames : writesIn ({63,64} : Finset ℕ) finish m := by
    simp [finish,writesIn,Op.writeAddress,Named.Op.lower,bank]
  refine ⟨Steps.block _ safe,evalBlock_frame frames,?_⟩
  simp only [finish,evalBlock,Named.Op.lower,bankAddr,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Op.eval,Finsupp.update_apply,Int.toNat_natCast,
    ite_true,ite_false,Nat.reduceEqDiff,dim,one,two,ptr,raw,d,e]
  rw [coeff (n-1),mul_comm]

/-- Run all iterations on the installed contiguous integer matrices.  The
output is signed and the input matrix remains available for further minors. -/
theorem path {w : Window} {n U : ℕ} {A : Array ℤ} (l : Layout w n) (m : Memory)
    (len : A.size = n*n) (pos : 0 < n) (unit : 1 ≤ U) (mag : magnitude n (BirdDet.get n A) U)
    (wide : bits (envelope n U : ℤ) ≤ (w.env 0).width)
    (st : Data l (BirdDet.get n A) (BirdDet.get n A) m) (two : m 4 = 2) :
    ∃ u k, Steps w code m u k ∧ k ≤ 10+(n-1)*(passMax n+3) ∧ SameOutside (writes l) m u ∧
      u 63 = (Matrix.ofArray A len).det := by
  have low := l.lowA
  have cap := l.capA
  have nRoom : n ≤ w.hi := (Nat.le_mul_self n).trans (by omega)
  let v := m.update 69 ((n : ℤ)-1)
  have first : Steps w (.atom (.sub 69 6 3)) m v 1 := by
    have w1 : bits 1 ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
    have wn : addressBits n ≤ (w.env 0).width := address_word nRoom
    simpa [v,Named.Op.lower,bank,Op.eval,st.dim,st.one] using
      (Steps.atom (w := w) (m := m) (.sub 69 6 3) (by simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,st.dim,st.one,w1,wn]; omega))
  have init : Data l (BirdDet.get n A) (stage n A 0) v := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [v,Finsupp.update_apply] using st.a
    · simpa [v,Finsupp.update_apply] using st.f
    · simpa [v,Finsupp.update_apply] using st.g
    · simpa [v,Finsupp.update_apply] using st.dim
    · simpa [v,Finsupp.update_apply] using st.one
    · simpa [v,Finsupp.update_apply] using st.zero
    · intro i hi j hj
      simpa [v,Finsupp.update_apply,show l.a+(i*n+j) ≠ 69 by omega] using st.input i hi j hj
    · intro i hi j hj
      have f := l.lowF
      simpa [v,Finsupp.update_apply,stage,show l.f+(i*n+j) ≠ 69 by omega] using st.previous i hi j hj
  obtain ⟨s,k,l',run,cost,frame,ws,endData⟩ :=
    iterate pos unit mag wide 0 (n-1) l v init (by simp [v,Nat.cast_sub pos]) (by simp)
  have keep4 : 4 ∉ workSet l := by
    have x := l.lowF; have y := l.lowG
    simp [workSet,outerRegs,rowRegs,innerRegs,cellRange]; omega
  have savedTwo : s 4 = 2 := (frame 4 keep4).trans (by simp [v,Finsupp.update_apply,two])
  have words : bits (stage n A (n-1) 0 0) ≤ (w.env 0).width := by
    have x := stage_bound mag (n-1) 0 pos 0 pos
    have y := Nat.pow_le_pow_right (growth_pos (n := n) unit) (show n-1+1 ≤ n+1 by omega)
    exact (cast_bits_le (x.trans y)).trans wide
  have location := l'.capF
  obtain ⟨last,kf,value⟩ := final_path endData.dim endData.one savedTwo endData.f
    (by simpa only [Nat.zero_mul,Nat.add_zero] using endData.previous 0 pos 0 pos)
    pos nRoom l'.lowF (by have := Nat.mul_pos pos pos; omega) words
  have active : 69 ∈ workSet l := Finset.mem_union_left _ (by decide)
  refine ⟨_,1+(k+6),first.seq (run.seq last),by omega,
    (((SameOutside.refl _ _).update active _).trans frame).union_trans kf,?_⟩
  rw [value,BirdDet.det_eq_birdDet A len,BirdDet.birdDet_eq n (n-1) A (by omega)]
  rfl

end LinftySVP.Layered.Main.Impl.Leaf.SignedDet
