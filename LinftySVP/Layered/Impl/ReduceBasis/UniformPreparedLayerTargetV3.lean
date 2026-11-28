import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSetPair
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerTarget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Layer (Frame point pointAt index targetValue targetRegs)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

noncomputable def targetOperands {m r} (B : Mat m (r+1)) (i : ℕ) :=
  max (UniformPreparedScore.wq (i:ℚ)) (Finset.univ.sup (fun j : Fin m =>
    max (UniformPreparedScore.wq (B j (Fin.last r))) (UniformPreparedScore.wq (targetValue B i j))))

noncomputable def targetWords {m r} (B : Mat m (r+1)) (i : ℕ) :=
  max (max 1 i.size) (2*targetOperands B i+1)
noncomputable def targetSteps {m r} (B : Mat m (r+1)) (i : ℕ) :=
  3+SlideMeasure.cost m (7+((74+60*targetOperands B i)+5))

theorem targetIn {m r p s vp tb n T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (i : ℕ)
    (pitch : s≤T) (rankTop : r+1≤T) (room : pointAt tb (r+1) n+2*m≤T)
    (aw : T.size≤X) (allow : targetWords B i≤X) :
    FragmentIn Layer.targetPoint (targetRegs∪MV.words (pointAt tb (r+1) n) (2*m))
      (fun a => Frame B V p s vp tb n a ∧ a index.val=(i:ℤ)) (fun u => PointAt u (pointAt tb (r+1) n) (targetValue B i))
      ⟨targetSteps B i,T,X⟩ := by
  apply runWithSpec (fun a h => Layer.target_path h.1 i h.2)
  rintro w fit a ⟨h,iv⟩
  let pt := pointAt tb (r+1) n
  let K := targetOperands B i
  let D := targetRegs∪MV.words pt (2*m)
  let regs : Finset ℕ := pairWrites 94∪insert 104 (insert 105 (locals 44))
  let W := regs∪MV.words pt (2*m)
  let row := seqs [basisCell 94 116 123,qbin .mul 104 112 94,setQ point 116 104]
  let I (_ : ℕ) (v : Memory) := SameOutside D a v ∧ v 123=(r:ℤ) ∧ Rational.Pair v 112 (i:ℚ)
  have lo : tb≤pt := by dsimp [pt,pointAt,Layer.joinedAt]; omega
  have ht := h.base.data.tableHigh
  have hi : 257<pt := by omega
  have cap : 257≤T := by change pt+2*m≤T at room; omega
  have hm : m≤T := by change pt+2*m≤T at room; omega
  have wk : 2*K+1≤X := (le_max_right ..).trans allow
  have kX : K≤X := by omega
  have baseI := UniformPreparedScore.width_of (i:ℚ) (le_max_left _ _ : _≤K)
  have sub : W⊆D := Finset.union_subset_union (by decide : regs⊆targetRegs) (by rfl)
  have ctr : cursors 116 117⊆D := (show cursors 116 117⊆targetRegs by decide).trans Finset.subset_union_left
  have reg (q : R) (safe : q.val∉targetRegs) : q.val∉D := by have := q.isLt; simp [D,MV.words,safe]; omega
  have stable (k : ℕ) {u v : Memory} (fr : SameOutside (cursors 116 117) u v) (st : I k u) : I k v :=
    ⟨st.1.trans (fr.mono ctr),(fr _ (by decide)).trans st.2.1,keepPair fr (by decide) (by decide) st.2.2⟩
  have each (j : Fin m) : FragmentIn row W (fun v => I j.val v ∧ v 116=(j.val:ℤ) ∧ v 117=((m-j.val:ℕ):ℤ) ∧ v 45=1)
      (I (j.val+1)) ⟨7+((74+60*K)+5),T,X⟩ := by
    rintro win fj v ⟨st,ix,_,_⟩
    have mat := Height.keep_basis_below h.base.mat h.base.data.before ht st.1 (by decide) (by decide)
      (fun _ hit => lo.trans (Finset.mem_Ico.mp hit).1)
    have lit : Literals v := ⟨(st.1 _ (reg 44 (by decide))).trans h.base.literals.1,(st.1 _ (reg 45 (by decide))).trans h.base.literals.2.1,
      (st.1 _ (reg 46 (by decide))).trans h.base.literals.2.2⟩
    let f := fun j : Fin m => max (UniformPreparedScore.wq (B j (Fin.last r))) (UniformPreparedScore.wq (targetValue B i j))
    have bounds : f j≤K := (Finset.le_sup (f:=f) (s:=Finset.univ) (Finset.mem_univ j)).trans (le_max_right ..)
    have cellK := UniformPreparedScore.width_of (B j (Fin.last r)) ((le_max_left ..).trans bounds)
    have ansK := UniformPreparedScore.width_of (targetValue B i j) (((le_max_right ..).trans bounds).trans kX)
    have end1 : p+j.val*s+2*r+2≤T := by have e := h.base.data.before j (Fin.last r); change p+j.val*s+2*r+1<tb at e; change pt+2*m≤T at room; omega
    obtain ⟨b,kg,get,gf,vb,x⟩ := basisCellIn 94 116 123 p s j.val r T X (B j (Fin.last r)) (by decide) (by decide) (by decide) mat.above end1 aw
      ((Nat.size_le_size (j.isLt.le.trans hm)).trans aw) ((Nat.size_le_size pitch).trans aw) (MV.width_mono cellK kX) win fj v
      ⟨mat.first,mat.pitch,ix,st.2.1,lit.2.1,mat.cell j (Fin.last r)⟩
    obtain ⟨c,km,mul,mf,bc,q⟩ := qbinIn .mul 104 112 94 (i:ℚ) _ K baseI cellK (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) win ⟨cap.trans fj.1,wk.trans fj.2⟩ b
      ⟨local_literals (vb.mono (by decide : pairWrites 94⊆locals 96)) lit,keepPair vb (by decide) (by decide) st.2.2,x⟩
    have vc : SameOutside regs v c := (vb.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
    have end2 : pt+2*j.val+2≤T := by have := j.isLt; change pt+2*m≤T at room; omega
    obtain ⟨u,ks,set,sf,cu,_⟩ := setPairIn point 116 104 pt j.val T X (targetValue B i j) hi (by decide) (by decide)
      (by decide) end2 aw ansK win fj c ⟨(vc _ (by decide)).trans ((st.1 _ (reg point (by decide))).trans h.targetPtr),
        (vc _ (by decide)).trans ix,q,(vc _ (by decide)).trans lit.2.1⟩
    let pos := pt+2*j.val
    let E := regs∪({pos,pos+1}:Finset ℕ)
    have vu : SameOutside E v u := (vc.mono Finset.subset_union_left).trans (cu.mono (by
      intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl|rfl|rfl <;>
        first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ (by simp [pos])))
    have cover : E⊆W := Finset.union_subset_union (by rfl) (by intro l hl; simp [pos] at hl; simp [MV.words]; have := j.isLt; omega)
    have free (z : R) (ok : z.val∉regs) : z.val∉E := by have := z.isLt; simp [E,pos,ok]; omega
    refine ⟨_,_,get.seq (mul.seq (set.seq (Steps.skip _ _))),?_,vu.mono cover,st.1.trans (vu.mono (cover.trans sub)),
      (vu _ (free 123 (by decide))).trans st.2.1,keepPair vu (free 112 (by decide)) (free 113 (by decide)) st.2.2⟩
    change kg≤7 at gf; change km≤74+60*K at mf; change ks≤5 at sf
    change kg+(km+(ks+0))≤7+((74+60*K)+5); omega
  let os : Ops := [.sub 123 rank one,mov 112 index,.const 113 1]
  let v := evalBlock os a
  have av := evalBlock_frame (ops:=os) (m:=a) (d:=targetRegs) (by simp [os,mov,targetRegs,locals,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have d0 : a 161=((r+1:ℕ):ℤ) := h.base.mat.columns
  have i0 : a 209=(i:ℤ) := iv
  have start : I 0 v := by
    refine ⟨av.mono Finset.subset_union_left,?_,⟨?_,?_⟩⟩ <;>
      simp [v,os,rank,one,zero,index,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,d0,i0,h.base.literals.2.1,h.base.literals.1]
  have bankCap := cap.trans fit.1
  have oneW : bits (1:ℤ)≤(w.env 0).width := (le_max_left ..).trans ((le_max_left ..).trans (allow.trans fit.2))
  have rW : bits ((r:ℤ)+1)≤(w.env 0).width := by
    have x : bits (((r+1:ℕ):ℤ))≤(w.env 0).width := (Nat.size_le_size rankTop).trans (aw.trans fit.2)
    simpa only [Nat.cast_add,Nat.cast_one] using x
  have ok : safeBlock w os a := by
    simp [os,rank,one,zero,index,mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,d0,i0,h.base.literals.2.1,h.base.literals.1,rW,oneW,show bits (0:ℤ)≤_ from Nat.zero_le _,
      show addressBits i≤_ from (le_max_right ..).trans ((le_max_left ..).trans (allow.trans fit.2))] <;> omega
  have free (z : R) (fresh : z.val∉regs) : z.val∉W := by have := z.isLt; simp [W,MV.words,fresh]; omega
  have loop := FragmentIn.times 116 117 rows row m _ T X I W (by decide) (by decide) (by decide) (by decide)
    (free 116 (by decide)) (free 117 (by decide)) (free 45 (by decide)) stable cap
    (max_le ((le_max_left ..).trans ((le_max_left ..).trans allow)) ((Nat.size_le_size hm).trans aw)) each
  have lv := local_literals av h.base.literals
  obtain ⟨u,k,go,fee,_⟩ := loop w fit v ⟨start,(av _ (by decide)).trans h.base.mat.height,lv.1,lv.2.1⟩
  exact ⟨_,_,(Steps.block os ok).seq (go.seq (Steps.skip _ _)),by change 3+(k+0)≤3+SlideMeasure.cost m (7+((74+60*K)+5)); simpa only [Nat.add_zero] using Nat.add_le_add_left fee 3⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
