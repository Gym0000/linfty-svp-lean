import LinftySVP.Layered.Impl.Grid.MeshPass
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

namespace LinftySVP.Layered.Main.Impl.Grid.MeshPass
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def basisCells : Finset ℕ := {150,151,152,154,156,158,159,ctl}

structure DenStream (m : Memory) (p a : ℕ) (qs : List ℚ) : Prop where
  one : m 9=1
  zero : m 10=0
  two : m 162=2
  ptr : m 150=p
  count : m 151=qs.length
  value : m 159=a
  read : ∀ i (hi : i < qs.length), m (p+2*i)=(qs[i].den:ℤ)

private theorem prod_pos (qs : List ℚ) : 0 < (qs.map Rat.den).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih => exact Nat.mul_pos q.den_pos ih

private theorem regAddress (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "lcm_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,Gamma.Charge.smallBlock,
    Gamma.Charge.arithmeticFits,writesIn,evalBlock,Named.Op.lower,regAddress,Op.instruction,
    Op.writeAddress,Op.eval,Finsupp.update_apply,memoryAddresses,operands,basisCells,show ctl=256 from rfl,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

theorem basis_run {w : Window} {B K : ℕ} (fit : K.size ≤ B) (wide : B ≤ (w.env 0).width)
    (qs : List ℚ) (a p : ℕ) (m : Memory) (pos : 0 < a) (low : 256 < p)
    (cap : p+2*qs.length ≤ w.hi) (budget : a*(qs.map Rat.den).prod ≤ K) (st : DenStream m p a qs) :
    ∃ u k, Gamma.Charge.Steps w B basisLoop m u k ∧ k ≤ qs.length*(12*B+13)+3 ∧
      SameOutside basisCells m u ∧ u 159=(Mesh.colsDen qs a : ℕ) := by
  have room : 256 < w.hi := by omega
  induction qs generalizing a p m with
  | nil =>
    have off : m 151=0 := st.count
    have quit := Gamma.Charge.Steps.whileDone (w := w) (b := B) (r := 151) (body := basisStep)
      (by change ¬0 < m 151; omega) room (show bits (m 151) ≤ _ by rw [off]; exact Nat.zero_le _)
    exact ⟨_,3,quit,by simp,(SameOutside.refl basisCells m).update (by decide) 1,
      by simpa [Mesh.colsDen,Finsupp.update_apply,show ctl=256 from rfl] using st.value⟩
  | cons q qs ih =>
    have bound : a*q.den*(qs.map Rat.den).prod ≤ K := by simpa [Nat.mul_assoc] using budget
    have raw : a*q.den ≤ K := (Nat.le_mul_of_pos_right _ (prod_pos qs)).trans bound
    have ab : addressBits a ≤ B := (Nat.size_le_size ((Nat.le_mul_of_pos_right _ q.den_pos).trans raw)).trans fit
    have qb : addressBits q.den ≤ B := (Nat.size_le_size ((Nat.le_mul_of_pos_left _ pos).trans raw)).trans fit
    have gb : addressBits (a.gcd q.den) ≤ B := (Nat.size_le_size (Nat.gcd_le_left _ pos)).trans ab
    have rb : bits ((a:ℤ)*q.den) ≤ B := by rw [← Nat.cast_mul]; exact (Nat.size_le_size raw).trans fit
    have gBig := gb.trans wide
    have aBig := ab.trans wide
    have qBig := qb.trans wide
    have rBig := rb.trans wide
    have endp : p+2*(qs.length+1) ≤ w.hi := cap
    have pw : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
    have countW : bits ((qs.length:ℤ)+1) ≤ (w.env 0).width := by
      rw [← Nat.cast_succ]; exact addressWidth (by omega)
    have twoW : bits (2:ℤ) ≤ (w.env 0).width := addressWidth (show 2 ≤ w.hi by omega)
    have oneW : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
    have word : m p = q.den := st.read 0 (by simp)
    obtain ⟨one,zero,two,ptr,kcnt,cur,vals⟩ := st
    have count : m 151=(qs.length:ℤ)+1 := by simpa using kcnt
    let z := evalBlock loadDen m
    have load : Gamma.Charge.Steps w B (block loadDen) m z 3 := by
      apply Gamma.Charge.Steps.block <;> unfold loadDen <;> lcm_step
    have fl : SameOutside ({158,152,154}:Finset ℕ) m z := evalBlock_frame (ops := loadDen) (by unfold loadDen; lcm_step)
    have rawRegs : z 152=a ∧ z 154=q.den ∧ z 158=q.den := by unfold z loadDen; lcm_step
    obtain ⟨v,path,fr,gcd⟩ := Period.euclid_run room wide a q.den z
      ((fl 10 (by decide)).trans zero) rawRegs.1 rawRegs.2.1 ab qb
    have g : SameOutside basisCells m v := (fl.mono (by decide)).trans (fr.mono (by decide))
    have same (i : ℕ) (a : i ∉ ({158,152,154}:Finset ℕ)) (b : i ∉ Period.scratch) := (fr _ b).trans (fl _ a)
    have valA := (same 159 (by decide) (by decide)).trans cur
    have rq := (fr 158 (by decide)).trans rawRegs.2.2
    have vp := (same 150 (by decide) (by decide)).trans ptr
    have vl := (same 151 (by decide) (by decide)).trans count
    have v1 := (same 9 (by decide) (by decide)).trans one
    have v2 := (same 162 (by decide) (by decide)).trans two
    let t := evalBlock updateDen v
    have changeDen : Gamma.Charge.Steps w B (block updateDen) v t 4 := by
      apply Gamma.Charge.Steps.block <;> unfold updateDen <;> lcm_step
    have ft : SameOutside basisCells v t := evalBlock_frame (ops := updateDen) (by unfold updateDen; lcm_step)
    let y := t.update ctl 1
    have frame : SameOutside basisCells m y := (g.trans ft).update (by decide) 1
    have next : DenStream y (p+2) (a.lcm q.den) qs := by
      refine ⟨(frame 9 (by decide)).trans one,(frame 10 (by decide)).trans zero,(frame 162 (by decide)).trans two,?_,?_,?_,?_⟩
      · unfold y t updateDen; push_cast; lcm_step
      · unfold y t updateDen; lcm_step
      · unfold y t updateDen; rw [Nat.lcm_eq_mul_div,Int.natCast_ediv,Nat.cast_mul]; lcm_step
      · intro i hi
        have was := vals (i+1) (by simpa using hi)
        have eq : p+2*(i+1)=p+2+2*i := by omega
        rw [eq] at was
        exact (frame _ (by simp [basisCells,show ctl=256 from rfl]; omega)).trans was
    have budget' := (Nat.mul_le_mul_right (qs.map Rat.den).prod (Nat.lcm_le_mul pos q.den_pos)).trans bound
    obtain ⟨endState,k,rest,hk,fe,out⟩ := ih _ _ _ (Nat.lcm_pos pos q.den_pos) (by omega) (by omega) budget' next
    have on : 0 < m 151 := by omega
    refine ⟨endState,_,Gamma.Charge.Steps.whileMore (r := 151) on room (count ▸ countW)
      (load.seq (path.seq changeDen)) rest,?_,frame.trans fe,out⟩
    have iter := (FasterSVP.GDD26.Lib.Binary.gcdIterations_le_size a q.den).trans (Nat.mul_le_mul_left 2 qb)
    simp only [List.length_cons,Nat.succ_mul qs.length]; omega

end LinftySVP.Layered.Main.Impl.Grid.MeshPass
