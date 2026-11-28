import LinftySVP.Layered.Impl.ReduceBasis.MVLayerFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
set_option maxRecDepth 12000

def targetRegs := locals 124
def targetValue {m r} (B : Mat m (r+1)) (i : ℕ) := (i : ℚ) • col B (Fin.last r)
def lowerValue {m r} (B : Mat m (r+1)) (i : ℕ) := (i : ℚ)^2 * gsSq B (Fin.last r)
def lowerParts := [block [.mul 112 index index,.const 113 1],qbin .mul lower 112 Height.square]
def lowerRegs : Finset ℕ := locals 114 ∪ {218,219}

theorem threshold_path {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (i : ℕ) (iv : a index.val=(i : ℤ)) :
    ∃ b, Physical (seqs lowerParts) a b ∧ SameOutside lowerRegs a b ∧ Rational.Pair b lower.val (lowerValue B i) := by
  let os : Ops := [.mul 112 index index,.const 113 1]
  let c := evalBlock os a
  obtain ⟨init, ac⟩ := Physical.blockFrame os a {112,113}
  have sq : Rational.Pair c 112 (((i*i : ℕ) : ℚ)) := by
    change a 209=(i : ℤ) at iv
    constructor
    · rw [Rat.num_natCast]; simp [c,os,index,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,iv]
    · rw [Rat.den_natCast]; simp [c,os,index,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,iv]
  obtain ⟨b,calcLo,cb,q⟩ := qbinAt .mul lower 112 Height.square
    (local_literals (ac.mono (by decide : ({112,113} : Finset ℕ)⊆locals 114)) h.base.literals) sq
    (keepPair ac (by decide) (by decide) h.height)
  exact ⟨_,init.seq (calcLo.seq (Physical.skip _)),(ac.mono (by decide)).trans (cb.mono (by decide)),
    by simpa [lowerValue,pow_two,Rational.Kind.value] using q⟩

theorem target_path {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (i : ℕ) (iv : a index.val=(i : ℤ)) :
    let pt := pointAt tb (r+1) n
    ∃ b, Physical targetPoint a b ∧ SameOutside (targetRegs∪words pt (2*m)) a b ∧ PointAt b pt (targetValue B i) := by
  intro pt
  let D := targetRegs∪words pt (2*m)
  let regs : Finset ℕ := pairWrites 94 ∪ insert 104 (insert 105 (locals 44))
  let W := regs∪words pt (2*m)
  let value := targetValue B i
  let I (k : ℕ) (v : Memory) := SameOutside D a v ∧ v 123=(r : ℤ) ∧ Rational.Pair v 112 (i : ℚ) ∧
    ∀ j : Fin m, j.val<k → Rational.Pair v (pt+2*j.val) (value j)
  have tbHigh := h.base.data.tableHigh
  have lo : tb≤pt := by dsimp [pt,pointAt,joinedAt]; omega
  have hi : 257<pt := by omega
  have sub : W⊆D := Finset.union_subset_union (by decide : regs⊆targetRegs) (by rfl)
  have ctr : cursors 116 117⊆D := (show cursors 116 117⊆targetRegs by decide).trans Finset.subset_union_left
  have reg (q : R) (safe : q.val∉targetRegs) : q.val∉D := by have := q.isLt; simp [D,words,safe]; omega
  have stable (k : ℕ) {u v : Memory} (fr : SameOutside (cursors 116 117) u v) (st : I k u) : I k v :=
    ⟨st.1.trans (fr.mono ctr),(fr _ (by decide)).trans st.2.1,keepPair fr (by decide) (by decide) st.2.2.1,
      fun j hj => keepPair fr (by simp [cursors,show ctl=256 from rfl]; omega) (by simp [cursors,show ctl=256 from rfl]; omega) (st.2.2.2 j hj)⟩
  let row := seqs [basisCell 94 116 123,qbin .mul 104 112 94,setQ point 116 104]
  have each (j : Fin m) (v : Memory) (st : I j.val v) (ix : v 116=(j.val : ℤ)) (_ : v 117=((m-j.val : ℕ) : ℤ)) (_ : v 45=1) :
      ∃ b, Physical row v b ∧ SameOutside W v b ∧ I (j.val+1) b := by
    have mat := Height.keep_basis_below h.base.mat h.base.data.before tbHigh st.1 (by decide) (by decide) (fun _ hit => lo.trans (Finset.mem_Ico.mp hit).1)
    have lit : Literals v := ⟨(st.1 _ (reg 44 (by decide))).trans h.base.literals.1,(st.1 _ (reg 45 (by decide))).trans h.base.literals.2.1,
      (st.1 _ (reg 46 (by decide))).trans h.base.literals.2.2⟩
    obtain ⟨b,get,vb,x⟩ := basisCell_path 94 116 123 v p s j.val r (B j (Fin.last r)) (by decide) (by decide)
      (by decide) mat.above mat.first mat.pitch ix st.2.1 lit.2.1 (mat.cell j (Fin.last r))
    obtain ⟨c,mul,bc,q⟩ := qbinAt .mul 104 112 94 (local_literals (vb.mono (by decide : pairWrites 94⊆locals 96)) lit)
      (keepPair vb (by decide) (by decide) st.2.2.1) x
    have vc : SameOutside regs v c := (vb.mono Finset.subset_union_left).trans (bc.mono Finset.subset_union_right)
    have qq : Rational.Pair c 104 (value j) := q
    obtain ⟨u,save,cu,stored⟩ := setQ_path point 116 104 pt j.val _ c hi (by decide) (by decide) (by decide)
      ((vc _ (by decide)).trans ((st.1 _ (reg point (by decide))).trans h.targetPtr)) ((vc _ (by decide)).trans ix) qq
      ((vc 45 (by decide)).trans lit.2.1)
    let k := pt+2*j.val
    let T := regs∪({k,k+1} : Finset ℕ)
    have vu : SameOutside T v u := (vc.mono Finset.subset_union_left).trans (cu.mono (by
      intro l hl; simp only [Finset.mem_insert,Finset.mem_singleton] at hl; rcases hl with rfl|rfl|rfl|rfl <;>
        first | exact Finset.mem_union_left _ (by decide) | exact Finset.mem_union_right _ (by simp [k])))
    have tw : T⊆W := Finset.union_subset_union (by rfl) (by intro l hl; simp [k] at hl; simp [words]; have := j.isLt; omega)
    have notWord (q : R) (safe : q.val∉regs) : q.val∉T := by have := q.isLt; simp [T,k,safe]; omega
    refine ⟨_,get.seq (mul.seq (save.seq (Physical.skip _))),vu.mono tw,st.1.trans (vu.mono (tw.trans sub)),
      (vu _ (notWord 123 (by decide))).trans st.2.1,keepPair vu (notWord 112 (by decide)) (notWord 113 (by decide)) st.2.2.1,?_⟩
    intro l hl
    by_cases e : l=j
    · subst l; exact stored
    · have ne : l.val≠j.val := fun eq => e (Fin.ext eq)
      have safe (off : ℕ) (small : off≤1) : pt+2*l.val+off∉T := by
        have no : pt+2*l.val+off∉regs := fun x => by
          have g := (show regs⊆Face.bankArea by decide) x; simp [Face.bankArea] at g; omega
        simp [T,k,no]; omega
      exact keepPair vu (by simpa using safe 0 (by decide)) (safe 1 (by decide)) (st.2.2.2 l (by omega))
  let os : Ops := [.sub 123 rank one,mov 112 index,.const 113 1]
  let v := evalBlock os a
  obtain ⟨init, av⟩ := Physical.blockFrame os a targetRegs
  have d0 : a 161=((r+1 : ℕ) : ℤ) := h.base.mat.columns
  have i0 : a 209=(i : ℤ) := iv
  have start : I 0 v := by
    refine ⟨av.mono Finset.subset_union_left,?_,⟨?_,?_⟩,by simp⟩ <;>
      simp [v,os,rank,one,zero,index,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,d0,i0,h.base.literals.2.1,h.base.literals.1]
  have free (r : R) (ok : r.val∉regs) : r.val∉W := by have := r.isLt; simp [W,words,ok]; omega
  have lv := local_literals av h.base.literals
  obtain ⟨u,go,_,out⟩ := times_path 116 117 rows row m I W (by decide) (by decide) (by decide) (by decide)
    (free 116 (by decide)) (free 117 (by decide)) (free 45 (by decide)) stable each v start ((av _ (by decide)).trans h.base.mat.height) lv.1 lv.2.1
  exact ⟨_,init.seq (go.seq (Physical.skip _)),out.1,Or.inr ⟨hi,fun j => out.2.2.2 j j.isLt⟩⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
