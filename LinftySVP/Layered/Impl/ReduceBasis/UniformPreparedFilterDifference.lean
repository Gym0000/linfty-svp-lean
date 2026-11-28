import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterVectors
import LinftySVP.Layered.Impl.ReduceBasis.MVMetricWidthsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open private vectorRun fetchAt cellSub from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterVectors
set_option linter.unusedSimpArgs false

def differenceWords {d} (x z : Coeff d) :=
  max (zwidth x+1) (max (zwidth z) (zwidth ((2:ℤ) • x-z)))

theorem differenceIn {d sp zp dp T X : ℕ} (x z : Coeff d) (hi : 257 < dp) (sx : ReadableDuring sp dp d)
    (sz : ReadableDuring zp dp d) (spEnd : sp=0 ∨ sp+d≤T) (zpEnd : zp=0 ∨ zp+d≤T) (endAt : dp+d≤T)
    (aw : T.size≤X) (values : differenceWords x z≤X) :
    FragmentIn Filter.difference (vecTemps∪words dp d)
      (fun a => a Filter.member.val=(sp:ℤ) ∧ a Filter.vec.val=(zp:ℤ) ∧ a Filter.diff.val=(dp:ℤ) ∧
        a rank.val=(d:ℤ) ∧ Literals a ∧ CoeffAt a sp x ∧ CoeffAt a zp z)
      (fun u => CoeffAt u dp ((2:ℤ) • x-z)) ⟨SlideMeasure.cost d 12,T,X⟩ := by
  apply runWithSpec (fun a h => Filter.difference_path x z hi h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2 sx sz)
  rintro w fit m ⟨xp,zz,dst,dim,lit,xd,zd⟩
  let y := (2:ℤ) • x-z
  change max (zwidth x+1) (max (zwidth z) (zwidth y))≤X at values
  apply vectorRun m _ 12 hi endAt aw dim lit _ w fit.1 fit.2
  intro i win top wide a fr ix
  have cap : 257≤T := by omega
  have tmp : vecBodyTemps⊆vecTemps := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have xw : bits (x i) ≤ zwidth x := SlideMemory.digit_le_width x i
  have zw : bits (z i) ≤ zwidth z := SlideMemory.digit_le_width z i
  obtain ⟨b,k,get,kf,ab,xval⟩ := fetchAt 118 Filter.member (by decide) x i hi cap spEnd aw (xw.trans (by omega))
    xp xd sx fr ix win top wide
  have ab' := ab.mono (show insert 118 (locals 50)⊆vecBodyTemps by decide)
  obtain ⟨c,j,second,jf,bc,zval⟩ := fetchAt 119 Filter.vec (by decide) z i hi cap zpEnd aw (zw.trans (by omega))
    zz zd sz (fr.trans (ab'.mono (tmp.trans Finset.subset_union_left))) ((ab _ (by decide)).trans ix) win top wide
  let os : Ops := [.add 118 118 118,.sub 118 118 119]
  let e := evalBlock os c
  have ce := evalBlock_frame (ops := os) (m := c) (d := vecBodyTemps) (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]; decide)
  have ae := (ab'.trans (bc.mono (by decide))).trans ce
  have xx : c 118=x i := (bc 118 (by decide)).trans xval
  change c 119=z i at zval
  have doubled : bits (x i+x i) ≤ (win.env 0).width := (Random.bits_add_le _ _ xw xw).trans ((by omega : zwidth x+1≤X).trans wide)
  have safe : safeBlock win os c := by
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,xx,zval,
      xw.trans ((by omega : zwidth x≤X).trans wide),zw.trans ((by omega : zwidth z≤X).trans wide),doubled] <;> omega
  have digit : e 118=y i := by
    change e 118=(2:ℤ)*x i-z i
    simp [e,os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xx,zval,two_mul]
  have ptr := (outside_cursor hi (fr.trans (ae.mono (tmp.trans Finset.subset_union_left))) Filter.diff (by decide)).trans dst
  obtain ⟨u,l,set,lf,eu,_⟩ := setZIn Filter.diff 116 118 dp i.val T X (y i) cap (by have := i.isLt; omega) aw
    ((SlideMemory.digit_le_width y i).trans (by omega)) (by decide) win ⟨top,wide⟩ e ⟨ptr,(ae _ (by decide)).trans ix,digit⟩
  refine ⟨_,_,get.seq (second.seq ((Steps.block os safe).seq (set.seq (Steps.skip _ _)))),?_,
    (ae.mono (Finset.subset_insert ..)).trans (eu.mono (cellSub _))⟩
  change l≤2 at lf
  change k+(j+(2+(l+0)))≤12
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
