import LinftySVP.Layered.Impl.ReduceBasis.MVLoopTariffV2
import LinftySVP.Layered.Impl.ReduceBasis.MVSortMergeCostV2
import LinftySVP.Layered.Impl.ReduceBasis.SlidePaidCoeffMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlidePaidMatrixMeter

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

theorem Executed.paid {t D P Q fee u} (f : SlideSteps.Paid t D P Q fee) (pre : P u) :
    Executed.count t u ≤ fee := by
  obtain ⟨b,go⟩ := f
  obtain ⟨v,j,path,pay,_⟩ := go b.window b.fits_window u pre
  exact Executed.of_steps path ▸ pay

theorem dense_width_count {m d p} (A : Mat m d) {u : Memory} (mat : BasisAt A p (2*d) u) (lit : Literals u) :
    Executed.count basisWidth u ≤ SlideMemory.matrixFee m d (width A) := by
  apply Executed.paid (SlideMemory.paidMatrix A p mat.above)
  simp only [SlideMemory.matrixArgs,SlideMemory.literals,List.cons_append,List.nil_append,SlideMemory.known_cons,
    SlideMemory.known_nil,and_true,SlideMemory.reg,SlideMemory.scalar_holds,SlideMemory.basis_holds]
  refine ⟨lit.1,lit.2.1,lit.2.2,mat.height,mat.columns,mat.first,mat.pitch,SlideWire.fromPairs _ _ _ ?_⟩
  intro i j
  simpa only [show p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) by ring] using mat.cell i j

theorem coeffWidth_count {d} (src dst : R) (p : ℕ) (z : Coeff d) (m : Memory)
    (sh : 67 ≤ src.val) (dh : 67≤dst.val) (ne : src.val≠dst.val) (dr : dst.val≠rank.val)
    (lit : Literals m) (ranked : m rank.val=(d : ℤ)) (base : m src.val=(p : ℤ)) (stored : CoeffAt m p z) :
    Executed.count (coeffWidth src dst) m ≤ SlideMemory.vectorFee d (zwidth z) := by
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
        SameOutside W a v ∧ Inv (j.val+1) v ∧ Executed.count (seqs [getZ 63 src 61,bitLength 63 65,
          block [.add dst dst 65,inc dst]]) a ≤ 15+5*zwidth z := by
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
      · rw [ite_eq_right (by omega)]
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
    have costFetch := Executed.straight_bound fetch (k := 4) (by rfl)
    have costBits := Executed.paid (SlideMeasure.bitMeter 63 65 (z j)) (show Literals u ∧ u 63=z j from ⟨keepLit a₁,word⟩)
    have digit := SlideMemory.digit_le_width z j
    have cost : Executed.count (seqs [getZ 63 src 61,bitLength 63 65,block os]) a ≤ 15+5*zwidth z := by
      have last := st.seq (Physical.skip _)
      change Executed.count (.seq _ (.seq _ (.seq _ .skip))) a ≤ _
      rw [Executed.seq fetch (measure.seq last),Executed.seq measure last,Executed.seq st (Physical.skip _),
        Executed.skip,Executed.block os v (by simp [os,inc,Named.Op.lower])]
      change _+(_+(2+0)) ≤ _
      omega
    refine ⟨_,fetch.seq (measure.seq (st.seq (Physical.skip _))),(fr.mono s₁).trans ((fs.mono s₂).trans vf),
      ⟨a₂.trans (vf.mono sub),?_⟩,cost⟩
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
  let termCode := seqs [getZ 63 src 61,bitLength 63 65,block [.add dst dst 65,inc dst]]
  have free (i : ℕ) (h : i=61 ∨ i=62 ∨ i=45) : i∉W := by
    simp [W,locals,integerScratch,show ctl=256 from rfl]; omega
  have num : a rank.val=(d : ℤ) := by simp [a,Finsupp.update_apply,Ne.symm dr,ranked]
  obtain ⟨v,loop,_,_,upper⟩ := Executed.times_const_path (i := 61) (k := 62) (len := rank) (t := termCode)
    (15+5*zwidth z) (by decide) (by decide) (by decide) (by decide)
    (free _ (by simp)) (free _ (by simp)) (free _ (by simp)) stable step a init num l.1 l.2.1
  change Executed.count (.seq _ (.seq (times 61 62 rank termCode) .skip)) m ≤ _
  rw [Executed.seq st (loop.seq (Physical.skip _)),Executed.seq loop (Physical.skip _),Executed.skip,
    Executed.atom _ m (by simp [Named.Op.lower])]
  exact Nat.add_le_add_left (by simpa [SlideMeasure.cost] using upper) 1

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
