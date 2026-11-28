import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBasisMeter
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkPointCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
set_option linter.unusedSimpArgs false

private def pointAdd : Ops := [.add wt wt 65,.add wt wt 66,inc wt]
private def digitTerm {m} (x : Point m) (i : Fin m) : ℤ := ((x i).num.natAbs.size:ℤ)+(x i).den.size+1
private def subtotal {m} (x : Point m) (i : ℕ) : ℤ := 1+LLL.prefSum (digitTerm x) i
private def pointArgs {m} (x : Point m) (i : Fin m) : List (ℕ × ℤ) :=
  [(45,1),(65,(x i).num.natAbs.size),(66,(x i).den.size),(153,subtotal x i.val)]

noncomputable def pointMeterWords {m} (x : Point m) :=
  max (max 2 m.size) (max (pwidth x) (Finset.univ.sup (fun i : Fin m => blockWords pointAdd (pointArgs x i))))
def pointMeterSteps {m} (x : Point m) := 1+SlideMeasure.cost m (27+5*pwidth x)

/-- The active layer target always occupies a real rational packet. -/
theorem pointMeterIn {m p T X : ℕ} (x : Point m) (hp : 257<p) (room : p+2*m≤T) (aw : T.size≤X)
    (width : pointMeterWords x≤X) :
    FragmentIn (pointWidth target wt) (insert wt.val (locals 67))
      (fun v => Literals v ∧ v rows.val=(m:ℤ) ∧ v target.val=(p:ℤ) ∧ PointAt v p x)
      (fun u => u wt.val=(pwidth x:ℤ)) ⟨pointMeterSteps x,T,X⟩ := by
  apply runWithSpec (fun v h => pointWidth_path x target wt p v (by decide) (by decide) (by decide) (by decide) h.1 h.2.1 h.2.2.1 h.2.2.2)
  rintro w fit v ⟨lit,height,ptr,rep⟩
  let D := insert wt.val (locals 67)
  let W := insert wt.val digitWrites
  let Inv (j : ℕ) (a : Memory) := SameOutside D v a ∧ a 153=subtotal x j
  let row := seqs [getQ 63 target 61,bitLength 63 65,bitLength 64 66,block pointAdd]
  have cap : 257≤T := by omega
  change max (max 2 m.size) (max (pwidth x) (Finset.univ.sup (fun i : Fin m => blockWords pointAdd (pointArgs x i))))≤X at width
  have stable (j : ℕ) {a b : Memory} (fr : SameOutside (cursors 61 62) a b) (h : Inv j a) : Inv j b :=
    ⟨h.1.trans (fr.mono (by decide)),(fr _ (by decide)).trans h.2⟩
  have step (i : Fin m) : FragmentIn row W (fun a => Inv i.val a ∧ a 61=(i.val:ℤ) ∧ a 62=((m-i.val:ℕ):ℤ) ∧ a 45=1)
      (Inv (i.val+1)) ⟨27+5*pwidth x,T,X⟩ := by
    rintro win fi a ⟨h,ix,_,_⟩
    have old := h.1.mono (by decide : D⊆locals 154)
    have la := local_literals old lit
    have cell : Rational.Pair a (p+2*i.val) (x i) := by
      rcases (rep.keep (by decide : 154≤257) old).cell i with zero|stored
      · omega
      · exact stored.2
    have size := MV.point_digits_le x i
    have qq : Rational.Width (x i) X := UniformPreparedScore.width_of _ (size.trans (by omega))
    obtain ⟨b,k,load,kf,ab,val⟩ := getQIn 63 target 61 p i.val T X (x i) (by decide) (by decide) (by decide) hp
      (by have := i.isLt; omega) aw qq win fi a ⟨(h.1 _ (by decide)).trans ptr,ix,la.2.1,cell⟩
    have bankCap := cap.trans fi.1
    have lb := local_literals (ab.mono (by decide : pairWrites 63⊆locals 67)) la
    obtain ⟨c,j,num,jf,bc,nx⟩ := bitLengthIn 63 65 (x i).num win
      ⟨bankCap,(max_le (by omega : 2≤X) qq.num).trans fi.2⟩ b ⟨lb,val.num⟩
    have lc := local_literals (bc.mono (by decide : insert 65 integerScratch⊆locals 67)) lb
    obtain ⟨e,l,den,lf,ce,dx⟩ := bitLengthIn 64 66 ((x i).den:ℤ) win
      ⟨bankCap,(max_le (by omega : 2≤X) qq.den).trans fi.2⟩ c ⟨lc,(bc _ (by decide)).trans val.den⟩
    have ae : SameOutside digitWrites a e := ((ab.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide))
    have acc := (ae 153 (by decide)).trans h.2
    have oneE := (ae 45 (by decide)).trans la.2.1
    have pins : ∀ k∈pointArgs x i,e k.1=k.2 := by
      simp only [pointArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨oneE, (ce 65 (by decide)).trans nx, dx, acc⟩
    have chk : (UniformVEnum.Scalar.check (block pointAdd) (registerKeys (pointArgs x i))).isSome=true := by
      rw [show registerKeys (pointArgs x i)={45,65,66,153} from rfl]; decide
    have fw := Finset.le_sup (f:=fun k : Fin m => blockWords pointAdd (pointArgs x k)) (s:=Finset.univ) (Finset.mem_univ i)
    have add := scalarBlockRun pointAdd _ e chk (by simp [pointAdd,inc,Named.Op.lower]) pins win bankCap ((by omega : blockWords pointAdd (pointArgs x i)≤X).trans fi.2)
    have ef := evalBlock_frame (d:=W) (ops:=pointAdd) (m:=e) (by simp [W,pointAdd,wt,inc,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have af := (ae.mono (Finset.subset_insert ..)).trans ef
    refine ⟨_,_,load.seq (num.seq (den.seq (add.seq (Steps.skip _ _)))),?_,af,h.1.trans (af.mono (by decide)),?_⟩
    · change k≤6 at kf; change j≤9+5*(x i).num.natAbs.size at jf; change l≤9+5*(x i).den.size at lf
      change k+(j+(l+(3+0)))≤27+5*pwidth x; omega
    · have nE : e 65=((x i).num.natAbs.size:ℤ) := (ce 65 (by decide)).trans nx
      have dE : e 66=((x i).den.size:ℤ) := dx
      simp [pointAdd,wt,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nE,dE,acc,oneE,subtotal,LLL.sum_step,digitTerm]
      ring
  let a := v.update 153 1
  have start : Inv 0 a := ⟨(SameOutside.refl _ _).update (by decide : 153∈D) 1,by simp [a,subtotal]⟩
  have lc := local_literals (start.1.mono (by decide : D⊆locals 154)) lit
  have loop := FragmentIn.times 61 62 rows row m _ T X Inv W (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) stable cap (by omega) step
  obtain ⟨u,j,go,fee,_⟩ := loop w fit a ⟨start,(start.1 _ (by decide)).trans height,lc.1,lc.2.1⟩
  have init : Steps w (op (.const wt 1)) v a 1 :=
    constStep wt 1 (cap.trans fit.1) ((by omega : 1≤X).trans fit.2)
  exact ⟨_,_,init.seq (go.seq (Steps.skip _ _)),by change 1+(j+0)≤1+SlideMeasure.cost m (27+5*pwidth x); simpa only [Nat.add_zero] using Nat.add_le_add_left fee 1⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
