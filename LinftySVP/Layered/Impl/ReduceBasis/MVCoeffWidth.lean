import LinftySVP.Layered.Impl.ReduceBasis.MVWordPaths
import LinftySVP.Layered.Impl.ReduceBasis.MVCounted
import LinftySVP.Layered.Impl.ReduceBasis.LLLWidth

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

/-- The sentinel is used only for the all-zero vector. A nonnull pointer
contains exactly the signed words needed by future readers. -/
def CoeffAt {d} (m : Memory) (p : ℕ) (z : Coeff d) : Prop :=
  (p=0 ∧ z=0) ∨ (257<p ∧ ∀ j : Fin d, m (p+j.val)=z j)

theorem coeffWidth_path {d} (src dst : R) (p : ℕ) (z : Coeff d) (m : Memory)
    (sh : 67 ≤ src.val) (dh : 67≤dst.val) (ne : src.val≠dst.val) (dr : dst.val≠rank.val)
    (lit : Literals m) (ranked : m rank.val=(d : ℤ)) (base : m src.val=(p : ℤ)) (stored : CoeffAt m p z) :
    ∃ v, Physical (coeffWidth src dst) m v ∧ SameOutside (insert dst.val (locals 67)) m v ∧
      v dst.val=(zwidth z : ℤ) := by
  let D := insert dst.val (locals 67)
  let W := insert dst.val (insert 63 (insert 65 (locals 50 ∪ integerScratch)))
  let term (i : Fin d) : ℤ := ((z i).natAbs.size : ℤ)+1
  let sum (j : ℕ) : ℤ := 1+LLL.prefSum term j
  let Inv (j : ℕ) (v : Memory) := SameOutside D m v ∧ v dst.val=sum j
  have sub : W ⊆ D := by
    intro i hi; simp [W,D,integerScratch,locals] at hi ⊢; omega
  have ctr : cursors 61 62 ⊆ D := by
    intro i hi; simp [cursors,D,locals] at hi ⊢; omega
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 61 62) a b) (v : Inv j a) : Inv j b :=
    ⟨v.1.trans (f.mono ctr),(f _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans v.2⟩
  have keepLit {u : Memory} (f : SameOutside D m u) : Literals u := by
    rcases lit with ⟨l,h,t⟩
    refine ⟨(f _ ?_).trans l,(f _ ?_).trans h,(f _ ?_).trans t⟩ <;> simp [D,locals,show ctl=256 from rfl] <;> omega
  have heap : p=0 ∨ 257<p := stored.imp And.left And.left
  have step (j : Fin d) (a : Memory) (state : Inv j.val a) (idx : a 61=(j.val : ℤ))
      (_ : a 62=((d-j.val : ℕ) : ℤ)) (oneA : a 45=1) :
      ∃ v, Physical (seqs [getZ 63 src 61,bitLength 63 65,block [.add dst dst 65,inc dst]]) a v ∧
        SameOutside W a v ∧ Inv (j.val+1) v := by
    have ap := (state.1 src.val (by simp [D,ne,outside_reg src sh])).trans base
    obtain ⟨u,fetch,fr,data⟩ := getZ_path 63 src 61 a p j.val heap ap idx
    have s₁ : insert (63 : ℕ) (locals 50) ⊆ W := by intro i hi; simp [W] at hi ⊢; tauto
    have s₂ : insert (65 : ℕ) integerScratch ⊆ W := by intro i hi; simp [W] at hi ⊢; tauto
    have a₁ := state.1.trans (fr.mono (s₁.trans sub))
    change u 63=_ at data
    have word : u 63=z j := by
      rw [data]
      rcases stored with ⟨rfl,rfl⟩|⟨high,rep⟩
      · simp
      · rw [if_neg (by omega)]
        exact (state.1 _ (by have := dst.isLt; simp [D,locals,show ctl=256 from rfl]; omega)).trans (rep j)
    obtain ⟨v,measure,fs,sz⟩ := bitLength_path 63 65 u (keepLit a₁)
    have a₂ := a₁.trans (fs.mono (s₂.trans sub))
    have prev : v dst.val=sum j.val :=
      (fs _ (by have := dst.isLt; simp [integerScratch,show ctl=256 from rfl]; omega)).trans
        ((fr _ (by simp [locals,show ctl=256 from rfl]; have := dst.isLt; omega)).trans state.2)
    let os : Ops := [.add dst dst 65,inc dst]
    have st := Physical.blockRun os v (by simp [os,inc,Named.Op.lower])
    have touched : writesIn W os v := by simp [W,os,inc,writesIn,Named.Op.lower,bank,Op.writeAddress]
    have vf := evalBlock_frame touched
    refine ⟨_,fetch.seq (measure.seq (st.seq (Physical.skip _))),(fr.mono s₁).trans ((fs.mono s₂).trans vf),
      a₂.trans (vf.mono sub),?_⟩
    change v 65=((u 63).natAbs.size : ℤ) at sz
    have h65 : v 65=((z j).natAbs.size : ℤ) := by simpa only [word] using sz
    have vv := (keepLit a₂).2.1
    simp [os,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      show 45≠dst.val by omega,prev,h65,vv,sum,LLL.sum_step,term]
    ring
  let a := m.update dst.val 1
  have st : Physical (op (.const dst 1)) m a := by
    simpa [a,op,Named.Op.lower,bank,Op.eval] using Physical.instruction (.const dst 1) m (by simp [Named.Op.lower])
  have init : Inv 0 a := ⟨(SameOutside.refl D m).update (by simp [D]) _,by simp [a,sum]⟩
  have l := keepLit init.1
  obtain ⟨v,loop,_,out⟩ := times_path 61 62 rank _ d Inv W (by decide) (by decide) (by decide) (by decide)
    (by simp [W,locals,integerScratch,show ctl=256 from rfl]; omega)
    (by simp [W,locals,integerScratch,show ctl=256 from rfl]; omega)
    (by simp [W,locals,integerScratch,show ctl=256 from rfl]; omega)
    stable step a init (by simp [a,Finsupp.update_apply,Ne.symm dr,ranked]) l.1 l.2.1
  refine ⟨v,st.seq (loop.seq (Physical.skip _)),out.1,?_⟩
  simpa [sum,term,zwidth] using out.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
