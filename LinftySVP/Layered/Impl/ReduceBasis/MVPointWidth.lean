import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def digitWrites : Finset ℕ := pairWrites 63 ∪ (insert 65 integerScratch ∪ insert 66 integerScratch)

/-- Numerator and denominator bit lengths are computed on the real signed
words by two executions of bitLength. The cursors and the enclosing sum survive. -/
theorem digit_paths {v : Memory} {q : ℚ} (pair : Rational.Pair v 63 q) (lit : Literals v) :
    ∃ a b, Physical (bitLength 63 65) v a ∧ Physical (bitLength 64 66) a b ∧
      SameOutside digitWrites v b ∧ b 65=(q.num.natAbs.size : ℤ) ∧ b 66=(q.den.size : ℤ) := by
  obtain ⟨a,st,fr,sz⟩ := bitLength_path 63 65 v lit
  have f := fr.mono (show insert (65 : ℕ) integerScratch⊆locals 67 by decide)
  obtain ⟨b,du,fs,ds⟩ := bitLength_path 64 66 a (local_literals f lit)
  change a 65=((v 63).natAbs.size : ℤ) at sz
  change b 66=((a 64).natAbs.size : ℤ) at ds
  rw [pair.num] at sz
  rw [(fr 64 (by decide)).trans pair.den] at ds
  exact ⟨a,b,st,du,(fr.mono (by decide)).trans (fs.mono (by decide)),(fs 65 (by decide)).trans sz,by simpa using ds⟩

theorem pointWidth_path {m} (x : Point m) (src dst : R) (p : ℕ) (v : Memory)
    (sh : 67 ≤ src.val) (dh : 67 ≤ dst.val) (ne : src.val≠dst.val) (dim : dst.val≠rows.val)
    (lit : Literals v) (height : v rows.val=(m : ℤ)) (ptr : v src.val=(p : ℤ)) (rep : PointAt v p x) :
    ∃ u, Physical (pointWidth src dst) v u ∧ SameOutside (insert dst.val (locals 67)) v u ∧ u dst.val=(pwidth x : ℤ) := by
  let D := insert dst.val (locals 67)
  let W := insert dst.val digitWrites
  let term (i : Fin m) : ℤ := ((x i).num.natAbs.size : ℤ)+(x i).den.size+1
  let sum (k : ℕ) : ℤ := 1+LLL.prefSum term k
  let Inv (k : ℕ) (a : Memory) := SameOutside D v a ∧ a dst.val=sum k
  have sub : W⊆D := Finset.insert_subset_insert _ (by decide)
  have ctr : cursors 61 62⊆D := (show cursors 61 62⊆locals 67 by decide).trans (Finset.subset_insert ..)
  have bw : D⊆locals 256 := by
    intro i hi; have := dst.isLt; simp [D,locals] at hi ⊢; omega
  have lin {a : Memory} (fr : SameOutside D v a) := local_literals (fr.mono bw) lit
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 61 62) a b) (old : Inv k a) : Inv k b :=
    ⟨old.1.trans (fr.mono ctr),(fr _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans old.2⟩
  have step (i : Fin m) (a : Memory) (old : Inv i.val a) (ix : a 61=(i.val : ℤ))
      (_ : a 62=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical (seqs [getQ 63 src 61,bitLength 63 65,bitLength 64 66,
          block [.add dst dst 65,.add dst dst 66,inc dst]]) a b ∧ SameOutside W a b ∧ Inv (i.val+1) b := by
    have bp := (old.1 _ (by simp [D,ne,outside_reg src sh])).trans ptr
    have current := rep.keep (by decide : 256≤257) (old.1.mono bw)
    obtain ⟨b,load,fr,q⟩ := getQ_path 63 src 61 a p i.val (x i) (by decide) (by decide)
      (by omega) bp ix (lin old.1).2.1 (current.cell i)
    have ab := fr.mono (show pairWrites 63⊆digitWrites by decide)
    have db := (Finset.subset_insert dst.val digitWrites).trans sub
    obtain ⟨c,e,num,den,fs,n,d⟩ := digit_paths q (lin (old.1.trans (ab.mono db)))
    have ae := ab.trans fs
    have far : dst.val∉digitWrites := by
      have := dst.isLt; simp [digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl]; omega
    have oneE := (lin (old.1.trans (ae.mono db))).2.1
    let os : Ops := [.add dst dst 65,.add dst dst 66,inc dst]
    have add := Physical.blockRun os e (by simp [os,inc,Named.Op.lower])
    have endF := evalBlock_frame (d := W) (ops := os) (m := e) (by
      simp [W,os,inc,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have done := (ae.mono (Finset.subset_insert ..)).trans endF
    refine ⟨_,load.seq (num.seq (den.seq (add.seq (Physical.skip _)))),done,old.1.trans (done.mono sub),?_⟩
    simp [os,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show 45≠dst.val by omega,
      show 66≠dst.val by omega,(ae _ far).trans old.2,n,d,oneE,sum,term,LLL.sum_step]
    ring
  let a := v.update dst.val 1
  have st : Physical (op (.const dst 1)) v a := by
    simpa [a,op,Named.Op.lower,bank,Op.eval] using Physical.instruction (.const dst 1) v (by simp [Named.Op.lower])
  have init : Inv 0 a := ⟨(SameOutside.refl D v).update (by simp [D]) _,by simp [a,sum]⟩
  have high (i : ℕ) (eq : i=61 ∨ i=62 ∨ i=45) : i∉W := by
    rcases eq with rfl|rfl|rfl <;> simp [W,digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl] <;> omega
  obtain ⟨u,loop,_,h⟩ := times_path 61 62 rows _ m Inv W (by decide) (by decide) (by decide) (by decide)
    (high 61 (by simp)) (high 62 (by simp)) (high 45 (by simp)) stable step a init
    (by simp [a,Finsupp.update_apply,Ne.symm dim,height]) (lin init.1).1 (lin init.1).2.1
  exact ⟨u,st.seq (loop.seq (Physical.skip _)),h.1,by simpa [sum,term,pwidth] using h.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
