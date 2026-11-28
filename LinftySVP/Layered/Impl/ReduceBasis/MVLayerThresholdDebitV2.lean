import LinftySVP.Layered.Impl.ReduceBasis.MVHeightPaidV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerTarget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit ArrayKernel C5 FasterSVP.GDD26
set_option maxRecDepth 12000
open private Height.inv_width Height.ceil_size_le from LinftySVP.Layered.Impl.ReduceBasis.MVHeightFuelDebitV2

def indexWidth {m d} (B : Mat m d) := 3*Height.sumLimit d (SlideVolume.volumeWidth B)+2
def controlWidth {m d} (B : Mat m d) := 2*indexWidth B+SlideVolume.volumeWidth B+C5.width B+1

theorem layer_index_width {m r} (B : Mat m (r+1)) (rk : FullColRank B) (i : ℕ) (limit : i≤layerFuel B) :
    i.size ≤ indexWidth B := by
  let G := SlideVolume.volumeWidth B
  let H := Height.sumLimit (r+1) G
  let q := (∑ j,gsSq B j)/gsSq B (Fin.last r)
  have sq (j : Fin (r+1)) : Rational.Width (gsSq B j) G := (SlideVolume.operands B rk j).2.1
  have sum : Rational.Width (∑ j,gsSq B j) H := by simpa only [H,Height.sumLimit,qsum_full] using width_sum _ sq (r+1) le_rfl
  have gh : G≤H := by dsimp only [H,Height.sumLimit]; rw [Nat.succ_mul]; omega
  have ratio : Rational.Width q (H+2*H) := by
    dsimp only [q]; rw [div_eq_mul_inv]; exact width_times sum (Height.inv_width (width_mono (sq _) gh))
  have ceil := (Height.ceil_size_le q).trans ratio.num
  let b := ⌈q⌉₊
  change i≤b.sqrt+3 at limit
  have value := Nat.sqrt_le_self b
  have power := Nat.lt_size_self b
  have lower := Nat.one_le_two_pow (n := b.size)
  have size : i.size ≤ b.size+2 := Nat.size_le.mpr (by rw [pow_add]; norm_num; omega)
  change b.size≤_ at ceil
  change i.size ≤ 3*H+2; omega

private theorem nat_width (i w : ℕ) (lo : 1≤w) (sz : i.size≤w) : Rational.Width (i : ℚ) w := by
  constructor
  · rw [Rat.num_natCast]; exact sz
  · simpa [Rat.den_natCast,Kern.bits_one] using lo

theorem threshold_count {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a)
    (rk : FullColRank B) (i : ℕ) (limit : i≤layerFuel B) (iv : a index.val=(i : ℤ)) :
    Executed.count (seqs lowerParts) a≤76+60*controlWidth B := by
  let K := controlWidth B
  let os : Ops := [.mul 112 index index,.const 113 1]
  let c := evalBlock os a
  have init := Physical.blockRun os a (by simp [os,Named.Op.lower])
  have ac := evalBlock_frame (ops := os) (m := a) (d := ({112,113} : Finset ℕ)) (by
    simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have sq : Rational.Pair c 112 ((i*i : ℕ) : ℚ) := by
    change a 209=(i : ℤ) at iv
    constructor
    · rw [Rat.num_natCast]; simp [c,os,index,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,iv]
    · rw [Rat.den_natCast]; simp [c,os,index,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,iv]
  have wi := nat_width i (indexWidth B) (by dsimp [indexWidth]; omega) (layer_index_width B rk i limit)
  have pow : Rational.Width ((i*i : ℕ) : ℚ) K := by
    rw [Nat.cast_mul]
    exact width_mono (width_times wi wi) (by dsimp [K,controlWidth]; omega)
  have last := width_mono (SlideVolume.operands B rk (Fin.last r)).2.1 (show SlideVolume.volumeWidth B≤K by dsimp [K,controlWidth]; omega)
  have lit := local_literals (ac.mono (by decide : ({112,113} : Finset ℕ)⊆locals 114)) h.base.literals
  have old := keepPair ac (by decide) (by decide) h.height
  obtain ⟨b,mul,_,_⟩ := qbin_path .mul lower 112 Height.square c _ _ lit sq old (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cost := qbin_count .mul lower 112 Height.square c _ _ K pow last lit sq old (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change Executed.count (.seq (block os) (.seq (qbin .mul lower 112 Height.square) .skip)) a≤_
  rw [Executed.seq init (mul.seq (Physical.skip _)),Executed.seq mul (Physical.skip _),Executed.skip,
    Executed.block os _ (by simp [os,Named.Op.lower])]
  change 2+(_+0) ≤ 76+60*K; omega

theorem target_count {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a)
    (rk : FullColRank B) (i : ℕ) (limit : i≤layerFuel B) (iv : a index.val=(i : ℤ)) :
    Executed.count targetPoint a ≤ 8+(91+60*controlWidth B)*m := by
  let K := controlWidth B
  let pt := pointAt tb (r+1) n
  let D := targetRegs∪words pt (2*m)
  let regs : Finset ℕ := pairWrites 94 ∪ insert 104 (insert 105 (locals 44))
  let W := regs∪words pt (2*m)
  let I (_ : ℕ) (v : Memory) := SameOutside D a v ∧ v 123=(r : ℤ) ∧ Rational.Pair v 112 (i : ℚ)
  have tbHigh := h.base.data.tableHigh
  have lo : tb≤pt := by dsimp [pt,pointAt,joinedAt]; omega
  have hi : 257<pt := by omega
  have sub : W⊆D := Finset.union_subset_union (by decide : regs⊆targetRegs) (by rfl)
  have stable (k : ℕ) {u v : Memory} (fr : SameOutside (cursors 116 117) u v) (st : I k u) : I k v :=
    ⟨st.1.trans (fr.mono ((by decide : cursors 116 117⊆targetRegs).trans Finset.subset_union_left)),(fr _ (by decide)).trans st.2.1,
      keepPair fr (by decide) (by decide) st.2.2⟩
  have reg (q : R) (safe : q.val∉targetRegs) : q.val∉D := by have := q.isLt; simp [D,words,safe]; omega
  let row := seqs [basisCell 94 116 123,qbin .mul 104 112 94,setQ point 116 104]
  have each (j : Fin m) (v : Memory) (st : I j.val v) (ix : v 116=(j.val : ℤ)) (_ : v 117=((m-j.val : ℕ) : ℤ)) (_ : v 45=1) :
      ∃ b, Physical row v b ∧ SameOutside W v b ∧ I (j.val+1) b ∧ Executed.count row v≤86+60*K := by
    have mat := Height.keep_basis_below h.base.mat h.base.data.before tbHigh st.1 (by decide) (by decide) (fun _ hit => lo.trans (Finset.mem_Ico.mp hit).1)
    have lit : Literals v := ⟨(st.1 _ (reg 44 (by decide))).trans h.base.literals.1,(st.1 _ (reg 45 (by decide))).trans h.base.literals.2.1,
      (st.1 _ (reg 46 (by decide))).trans h.base.literals.2.2⟩
    obtain ⟨b,get,vb,x⟩ := basisCell_path 94 116 123 v p s j.val r (B j (Fin.last r)) (by decide) (by decide) (by decide)
      mat.above mat.first mat.pitch ix st.2.1 lit.2.1 (mat.cell j (Fin.last r))
    have ib := keepPair vb (by decide) (by decide) st.2.2
    have lb := local_literals (vb.mono (by decide : pairWrites 94⊆locals 96)) lit
    obtain ⟨c,mul,bc,q⟩ := qbin_path .mul 104 112 94 b (i : ℚ) _ lb ib x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have vc : SameOutside regs v c := (vb.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
    have qq : Rational.Pair c 104 (targetValue B i j) := q
    obtain ⟨u,save,cu,_⟩ := setQ_path point 116 104 pt j.val _ c hi (by decide) (by decide) (by decide)
      ((vc _ (by decide)).trans ((st.1 _ (reg point (by decide))).trans h.targetPtr)) ((vc _ (by decide)).trans ix) qq ((vc 45 (by decide)).trans lit.2.1)
    let k := pt+2*j.val
    let T := regs∪({k,k+1} : Finset ℕ)
    have vu : SameOutside T v u := (vc.mono Finset.subset_union_left).trans (cu.mono (by
      intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl|rfl|rfl <;>
        first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ (by simp [k])))
    have tw : T⊆W := Finset.union_subset_union (by rfl) (by intro l hl; simp [k] at hl; simp [words]; have := j.isLt; omega)
    have free (q : R) (safe : q.val∉regs) : q.val∉T := by have := q.isLt; simp [T,k,safe]; omega
    have ii := nat_width i K (by dsimp [K,controlWidth]; omega) ((layer_index_width B rk i limit).trans (by dsimp [K,controlWidth]; omega))
    have wb := SlideArrayCost.widthAt B j (Fin.last r) (show C5.width B≤K by dsimp [K,controlWidth]; omega)
    have mc := qbin_count .mul 104 112 94 b _ _ K ii wb lb ib x (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have gc := Executed.straight_bound get (k := 7) rfl
    have sc := Executed.straight_bound save (k := 5) rfl
    refine ⟨_,get.seq (mul.seq (save.seq (Physical.skip _))),vu.mono tw,⟨st.1.trans (vu.mono (tw.trans sub)),
      (vu _ (free 123 (by decide))).trans st.2.1,keepPair vu (free 112 (by decide)) (free 113 (by decide)) st.2.2⟩,?_⟩
    change Executed.count (.seq (basisCell 94 116 123) (.seq (qbin .mul 104 112 94) (.seq (setQ point 116 104) .skip))) v≤_
    rw [Executed.seq get (mul.seq (save.seq (Physical.skip _))),Executed.seq mul (save.seq (Physical.skip _)),Executed.seq save (Physical.skip _),Executed.skip]; omega
  let os : Ops := [.sub 123 rank one,mov 112 index,.const 113 1]
  let v := evalBlock os a
  have init := Physical.blockRun os a (by simp [os,mov,Named.Op.lower])
  have av := evalBlock_frame (d := targetRegs) (m := a) (ops := os) (by simp [os,mov,targetRegs,writesIn,Op.writeAddress,Named.Op.lower,bank,locals])
  have d0 : a 161=((r+1 : ℕ) : ℤ) := h.base.mat.columns
  have i0 : a 209=(i : ℤ) := iv
  have start : I 0 v := by
    refine ⟨av.mono Finset.subset_union_left,?_,⟨?_,?_⟩⟩ <;>
      simp [v,os,rank,one,zero,index,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,d0,i0,h.base.literals.2.1,h.base.literals.1]
  have free (q : R) (ok : q.val∉regs) : q.val∉W := by have := q.isLt; simp [W,words,ok]; omega
  have lv := local_literals av h.base.literals
  have rowsV := (av _ (by decide : rows.val∉targetRegs)).trans h.base.mat.height
  obtain ⟨b,run,_,_,cap⟩ := Executed.times_const_path (i := 116) (k := 117) (len := rows) (t := row) (86+60*K)
    (by decide) (by decide) (by decide) (by decide) (free 116 (by decide)) (free 117 (by decide)) (free 45 (by decide)) stable each v start rowsV lv.1 lv.2.1
  change Executed.count (.seq (block os) (.seq (times 116 117 rows row) .skip)) a ≤ _
  rw [Executed.seq init (run.seq (Physical.skip _)),Executed.seq run (Physical.skip _),Executed.skip,Executed.block os _ (by simp [os,mov,Named.Op.lower])]
  change 3+(_+0) ≤ 8+(91+60*K)*m
  rw [show 5+(86+60*K)=91+60*K by omega] at cap; omega

theorem control_eighth {m r} (B : Mat m (r+1)) :
    8*(32+(76+60*controlWidth B)+(8+(91+60*controlWidth B)*m)) ≤ arithmeticFee (width B) := by
  let s := C5.width B
  have mr : m ≤ s := by dsimp [s,C5.width]; omega
  have d : r+1 ≤ s := by dsimp [s,C5.width]; omega
  let v := 6*s*s+2*s+2
  let k := 2*(3*(1+s*(v+1))+2)+v+s+1
  have wide : controlWidth B ≤ k := by dsimp only [controlWidth,indexWidth,Height.sumLimit,SlideVolume.volumeWidth,v,k,s]; gcongr
  have big : 2 ≤ s := by dsimp [s,C5.width]; omega
  calc
    _ ≤ 8*(32+(76+60*k)+(8+(91+60*k)*s)) := by gcongr
    _ ≤ arithmeticFee s := by dsimp only [k,v,arithmeticFee]; obtain ⟨x,e⟩ := Nat.exists_eq_add_of_le big; rw [e]; ring_nf; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
