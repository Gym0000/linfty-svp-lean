import LinftySVP.Layered.Impl.ReduceBasis.MVSlotState

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel

abbrev Best (d : ℕ) := Option (ℕ × ℚ × Coeff d)
def Selected {d} (m : Memory) : Best d → Prop
  | none => m winner.val=0
  | some (i,q,z) => m index.val=(i : ℤ) ∧ Rational.Pair m score.val q ∧
    ∃ p : ℕ, 257<p ∧ m winner.val=(p : ℤ) ∧ CoeffAt m p z

theorem selected_keep {d a b D} {x : Best d} (h : Selected a x) (f : SameOutside D a b)
    (bank : D⊆locals 256) (scoreN : 144∉D) (scoreD : 145∉D) (w : 146∉D) (idx : 147∉D) :
    Selected b x := by
  cases x with
  | none => exact (f _ w).trans h
  | some e =>
    obtain ⟨i,q,z⟩ := e
    obtain ⟨j,val,p,high,pointer,rep⟩ := h
    exact ⟨(f _ idx).trans j,keepPair f scoreN scoreD val,p,high,(f _ w).trans pointer,
      rep.keep (by decide) (f.mono bank)⟩

def select {d} (x : Best d) (i : ℕ) (q : ℚ) (z : Coeff d) : Best d :=
  match x with
  | none => some (i,q,z)
  | some (_,old,_) => if q<old then some (i,q,z) else x
def selectCode : Text := .ifPos winner (qlt metric score take .skip) take
def selectWrites : Finset ℕ := {47,48,49,144,145,146,147,ctl}

theorem take_path {d} (m : Memory) {i p : ℕ} {q : ℚ} {z : Coeff d} (high : 257<p) (ix : m 148=(i : ℤ))
    (ptr : m 151=(p : ℤ)) (val : Rational.Pair m 108 q) (vec : CoeffAt m p z) (lit : Literals m) :
    ∃ v, Physical take m v ∧ SameOutside selectWrites m v ∧ Selected v (some (i,q,z)) := by
  let os := qmov score metric ++ [mov winner 151,mov index 148]
  obtain ⟨path, fr⟩ := Physical.blockFrame os m selectWrites
  refine ⟨_,path,fr,?_,?_,p,high,?_,vec.keep (by decide : 256≤257) (fr.mono (by decide))⟩
  all_goals try constructor
  all_goals simp [os,score,winner,index,metric,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,lit.1,ix,ptr,val.num,val.den]

theorem select_path {d} (m : Memory) (x : Best d) (old : Selected m x) {i p : ℕ} {q : ℚ} {z : Coeff d}
    (high : 257<p) (ix : m 148=(i : ℤ)) (ptr : m 151=(p : ℤ))
    (val : Rational.Pair m 108 q) (vec : CoeffAt m p z) (lit : Literals m) :
    ∃ v, Physical selectCode m v ∧ SameOutside selectWrites m v ∧ Selected v (select x i q z) := by
  cases x with
  | none =>
    obtain ⟨v,first,fr,out⟩ := take_path m high ix ptr val vec lit
    have off : ¬0 < m winner.val := by change m winner.val=0 at old; omega
    have small := (SameOutside.refl ({ctl} : Finset ℕ) v).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    exact ⟨_,Physical.no (r := winner) off first,fr.update (by decide) 1,
      selected_keep out small (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  | some e =>
    obtain ⟨j,b,w⟩ := e
    obtain ⟨oldIdx,oldScore,prior,hp,oldPtr,oldVec⟩ := old
    have on : 0 < m winner.val := by rw [oldPtr]; exact_mod_cast (show 0<prior by omega)
    let os : Ops := [.mul addr metric (score+1),.mul aux score (metric+1),.sub flag aux addr]
    let a := evalBlock os m
    obtain ⟨compare,test,fr⟩ := qlt_path (a := metric) (b := score) val oldScore
      (by decide) (by decide) (by decide) (by decide)
    by_cases lt : q<b
    · obtain ⟨v,copy,far,h⟩ := take_path a high ((fr _ (by decide)).trans ix) ((fr _ (by decide)).trans ptr)
        (keepPair fr (by decide) (by decide) val) (vec.keep (by decide : 256≤257) (fr.mono (by decide)))
        (local_literals (fr.mono (by decide : ({47,48,49} : Finset ℕ)⊆locals 50)) lit)
      have yes := Physical.yes (r := flag) (b := (.skip : Text)) (compare.mpr lt) copy
      exact ⟨v,Physical.yes (r := winner) on (test.seq yes),(fr.mono (by decide)).trans far,by simpa [select,lt] using h⟩
    · have no := Physical.no (r := flag) (a := take) (fun pos => lt (compare.mp pos)) (Physical.skip a)
      let D : Finset ℕ := {47,48,49,ctl}
      have far := (fr.mono (show ({47,48,49} : Finset ℕ)⊆D by decide)).update (by decide : ctl∈D) 1
      have old : Selected m (some (j,b,w)) := ⟨oldIdx,oldScore,prior,hp,oldPtr,oldVec⟩
      exact ⟨_,Physical.yes (r := winner) on (test.seq no),far.mono (by decide),by
        simpa [select,lt] using selected_keep old far (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
