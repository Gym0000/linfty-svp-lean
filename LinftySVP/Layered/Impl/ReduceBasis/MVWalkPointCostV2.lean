import LinftySVP.Layered.Impl.ReduceBasis.MVPointWidth
import LinftySVP.Layered.Impl.ReduceBasis.MVWidthCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkFace

/-! The point-width meter of each walk iteration at its actual count. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def pointTime (m W : ℕ) := 5+(5+(27+5*W))*m+1

theorem point_digits_le {m} (x : Point m) (i : Fin m) : (x i).num.natAbs.size+(x i).den.size ≤ pwidth x := by
  have one := Finset.single_le_sum (s := Finset.univ) (f := fun j => (x j).num.natAbs.size+(x j).den.size+1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold pwidth; omega

theorem pointWidth_count {m} (x : Point m) (src dst : R) (p : ℕ) (v : Memory)
    (sh : 67 ≤ src.val) (dh : 67 ≤ dst.val) (ne : src.val≠dst.val) (dim : dst.val≠rows.val)
    (lit : Literals v) (height : v rows.val=(m : ℤ)) (ptr : v src.val=(p : ℤ)) (rep : PointAt v p x) :
    Executed.count (pointWidth src dst) v ≤ pointTime m (pwidth x) := by
  let D := insert dst.val (locals 67)
  let W := insert dst.val digitWrites
  let term (i : Fin m) : ℤ := ((x i).num.natAbs.size : ℤ)+(x i).den.size+1
  let sum (k : ℕ) : ℤ := 1+LLL.prefSum term k
  let Inv (k : ℕ) (a : Memory) := SameOutside D v a ∧ a dst.val=sum k
  let per := 27+5*pwidth x
  have sub : W⊆D := Finset.insert_subset_insert _ (by decide)
  have ctr : cursors 61 62⊆D := (show cursors 61 62⊆locals 67 by decide).trans (Finset.subset_insert ..)
  have bw : D⊆locals 256 := by
    intro i hi; have := dst.isLt; simp [D,locals] at hi ⊢; omega
  have lin {a : Memory} (fr : SameOutside D v a) := local_literals (fr.mono bw) lit
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 61 62) a b) (old : Inv k a) : Inv k b :=
    ⟨old.1.trans (fr.mono ctr),(fr _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans old.2⟩
  let body := seqs [getQ 63 src 61,bitLength 63 65,bitLength 64 66,block [.add dst dst 65,.add dst dst 66,inc dst]]
  have step (i : Fin m) (a : Memory) (old : Inv i.val a) (ix : a 61=(i.val : ℤ))
      (_ : a 62=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical body a b ∧ SameOutside W a b ∧ Inv (i.val+1) b ∧ Executed.count body a ≤ per := by
    have bp := (old.1 _ (by simp [D,ne,outside_reg src sh])).trans ptr
    have current := rep.keep (by decide : 256≤257) (old.1.mono bw)
    obtain ⟨b,load,fr,q⟩ := getQ_path 63 src 61 a p i.val (x i) (by decide) (by decide)
      (by omega) bp ix (lin old.1).2.1 (current.cell i)
    have ab := fr.mono (show pairWrites 63⊆digitWrites by decide)
    have db := (Finset.subset_insert dst.val digitWrites).trans sub
    have litB := lin (old.1.trans (ab.mono db))
    obtain ⟨c,e,num,den,fs,n,d⟩ := digit_paths q litB
    obtain ⟨c',num',fr1,_⟩ := bitLength_path 63 65 b litB
    obtain rfl : c'=c := Physical.same num' num
    have litC := local_literals (fr1.mono (show insert (65 : ℕ) integerScratch⊆locals 67 by decide)) litB
    have costLoad := Executed.straight_bound load (k := 6) (by rfl)
    have costNum := Executed.paid (SlideMeasure.bitMeter 63 65 (x i).num) (show Literals b ∧ b 63=(x i).num from ⟨litB,q.num⟩)
    have costDen := Executed.paid (SlideMeasure.bitMeter 64 66 ((x i).den : ℤ))
      (show Literals c' ∧ c' 64=((x i).den : ℤ) from ⟨litC,(fr1 64 (by decide)).trans q.den⟩)
    have ae := ab.trans fs
    have far : dst.val∉digitWrites := by
      have := dst.isLt; simp [digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl]; omega
    have oneE := (lin (old.1.trans (ae.mono db))).2.1
    let os : Ops := [.add dst dst 65,.add dst dst 66,inc dst]
    have add := Physical.blockRun os e (by simp [os,inc,Named.Op.lower])
    have endF := evalBlock_frame (d := W) (ops := os) (m := e) (by
      simp [W,os,inc,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have done := (ae.mono (Finset.subset_insert ..)).trans endF
    have digits := point_digits_le x i
    have bound : Executed.count body a ≤ per := by
      have last := add.seq (Physical.skip _)
      have dl := den.seq last
      have ndl := num.seq dl
      change Executed.count (.seq _ (.seq _ (.seq _ (.seq _ .skip)))) a ≤ _
      rw [Executed.seq load ndl,Executed.seq num dl,Executed.seq den last,Executed.seq add (Physical.skip _),Executed.skip,
        Executed.block os e (by simp [os,inc,Named.Op.lower])]
      change _+(_+(_+(3+0))) ≤ _
      change Executed.count (bitLength 63 65) b ≤ 9+5*(x i).num.natAbs.size at costNum
      change Executed.count (bitLength 64 66) c' ≤ 9+5*((x i).den : ℤ).natAbs.size at costDen
      simp only [Int.natAbs_natCast] at costDen
      dsimp only [per]; omega
    refine ⟨_,load.seq (num.seq (den.seq (add.seq (Physical.skip _)))),done,⟨old.1.trans (done.mono sub),?_⟩,bound⟩
    simp [os,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show 45≠dst.val by omega,
      show 66≠dst.val by omega,(ae _ far).trans old.2,n,d,oneE,sum,term,LLL.sum_step]
    ring
  let a := v.update dst.val 1
  have st : Physical (op (.const dst 1)) v a := by
    simpa [a,op,Named.Op.lower,bank,Op.eval] using Physical.instruction (.const dst 1) v (by simp [Named.Op.lower])
  have init : Inv 0 a := ⟨(SameOutside.refl D v).update (by simp [D]) _,by simp [a,sum]⟩
  have high (i : ℕ) (eq : i=61 ∨ i=62 ∨ i=45) : i∉W := by
    rcases eq with rfl|rfl|rfl <;> simp [W,digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl] <;> omega
  have num : a rows.val=(m : ℤ) := by simp [a,Finsupp.update_apply,Ne.symm dim,height]
  obtain ⟨u,loop,_,_,upper⟩ := Executed.times_const_path (i := 61) (k := 62) (len := rows) (t := body) per
    (by decide) (by decide) (by decide) (by decide) (high 61 (by simp)) (high 62 (by simp)) (high 45 (by simp))
    stable step a init num (lin init.1).1 (lin init.1).2.1
  change Executed.count (.seq (op (.const dst 1)) (.seq (times 61 62 rows body) .skip)) v ≤ _
  rw [Executed.seq st (loop.seq (Physical.skip _)),Executed.seq loop (Physical.skip _),Executed.skip,
    Executed.atom _ v (by simp [Named.Op.lower])]
  unfold pointTime
  dsimp only [per] at upper
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
