import LinftySVP.Layered.Impl.ReduceBasis.MVKeyAndMarkDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsert

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

theorem copy_slice_count {d : ℕ} (len dst src : R) (lenH : 120≤len.val) (dp sp : ℕ) (u : Memory) (high : 257<dp) (source : sp=0 ∨ 257<sp)
    (dh : 120≤dst.val) (sh : 120 ≤ src.val) (dest : u dst.val=(dp : ℤ)) (ptr : u src.val=(sp : ℤ))
    (dim : u len.val=(d : ℤ)) (lit : Literals u) : Executed.count (times 116 117 len (seqs [getZ 118 src 116,setZ dst 116 118])) u ≤ 5+11*d := by
  let P (_ : ℕ) (v : Memory) := v dst.val=(dp : ℤ) ∧ v src.val=(sp : ℤ)
  let W := insert (118 : ℕ) (locals 50) ∪ words dp d
  have free (x : ℕ) (possible : x=116 ∨ x=117 ∨ x=45) : x∉W := by
    rcases possible with rfl|rfl|rfl <;> simp [W,locals,words,show ctl=256 from rfl] <;> omega
  have untouched (x : R) (lo : 120≤x.val) : x.val∉W := by
    have lt := x.isLt; simp [W,locals,words,show ctl=256 from rfl]; omega
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 116 117) a b) (h : P k a) : P k b :=
    ⟨(fr _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans h.1,
      (fr _ (by have := src.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans h.2⟩
  apply Executed.times_const (P := P) (D := W) 6 (by decide) (by change (116 : ℕ)≠len.val; omega) (by decide) (by decide)
    (free _ (by decide)) (free _ (by decide)) (free _ (by decide)) stable _ u ⟨dest,ptr⟩ dim lit.1 lit.2.1
  intro i a h ix _ _
  obtain ⟨b,get,fr,_⟩ := getZ_path 118 src 116 a sp i.val source h.2 ix
  have sub : insert (118 : ℕ) (locals 50) ⊆ W := Finset.subset_union_left
  have pB := (fr _ (fun h => untouched dst dh (sub h))).trans h.1
  obtain ⟨v,set,written,_⟩ := setZ_path dst 116 118 b dp i.val (b 118) pB
    ((fr _ (by decide)).trans ix) rfl (by decide)
  have cells : ({48,dp+i.val} : Finset ℕ)⊆W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact sub (by decide)
    · obtain rfl : x=dp+i.val := Finset.mem_singleton.mp h
      exact Finset.mem_union_right _ (by simp [words,i.isLt])
  have f := (fr.mono sub).trans (written.mono cells)
  have path := get.seq set
  exact ⟨v,path,f,⟨(f _ (untouched dst dh)).trans h.1,(f _ (untouched src sh)).trans h.2⟩,
    Executed.straight_bound path (k := 6) (by rfl)⟩

namespace Layer

private theorem join_count {r} (x : Coeff r) (p src n : ℕ) (v : Memory) (high : 257<p) (atP : v joined.val=(p : ℤ))
    (atX : v item.val=(src : ℤ)) (i : v index.val=(n : ℤ)) (rk : v rank.val=((r+1 : ℕ) : ℤ))
    (lit : Literals v) (vec : CoeffAt v src x) (apart : src=0 ∨ src+r ≤ p ∨ p+r+1 ≤ src) :
    Executed.count (seqs joinParts) v ≤ 8+11*r := by
  let a := v.update 122 (r : ℤ)
  have rr : v 161=((r+1 : ℕ) : ℤ) := rk
  have start : Physical (op (.sub 122 rank one)) v a := by
    simpa [a,op,rank,one,Named.Op.lower,bank,Op.eval,rr,lit.2.1] using Physical.instruction (.sub 122 rank one) v (by simp [Named.Op.lower])
  have va : SameOutside {122} v a := (SameOutside.refl _ _).update (by decide : 122∈({122} : Finset ℕ)) _
  have la := local_literals (va.mono (by decide : ({122} : Finset ℕ)⊆locals 123)) lit
  have safe : src=0 ∨ src+r ≤ p ∨ p+r ≤ src := by omega
  obtain ⟨b,copy,ab,first⟩ := prefixCopy_path 122 joined item p src x a high (by decide) (by decide) (by decide)
    ((va _ (by decide)).trans atP) ((va _ (by decide)).trans atX) (by simp [a]) la (vec.bank va (by decide)) safe
  have reg (k : R) (h : 120 ≤ k.val) := outside_cursor high ab k h
  have bp := (reg joined (by decide)).trans ((va _ (by decide)).trans atP)
  have br : b 122=(r : ℤ) := (reg 122 (by decide)).trans (by simp [a])
  have bi := (reg index (by decide)).trans ((va _ (by decide)).trans i)
  obtain ⟨c,last,bc,atLast⟩ := setZ_path joined 122 index b p r n bp br bi (by decide)
  have cap := copy_slice_count 122 joined item (by decide) p src a high (vec.imp And.left And.left) (by decide) (by decide)
    ((va _ (by decide)).trans atP) ((va _ (by decide)).trans atX) (show a 122=(r : ℤ) by simp [a]) la
  have endCost := Executed.straight_bound last (k := 2) rfl
  let tail := last.seq (Physical.skip _)
  change Executed.count (.seq (op (.sub 122 rank one)) (.seq (times 116 117 122 (seqs [getZ 118 item 116,setZ joined 116 118]))
    (.seq (setZ joined 122 index) .skip))) v ≤ _
  rw [Executed.seq start (copy.seq tail),Executed.seq copy tail,Executed.seq last (Physical.skip _),Executed.skip,
    Executed.atom _ _ (by simp [Named.Op.lower])]; omega

theorem prep_count {m r B A p s tb dp a} (h : @TableInput m (r+1) B A p s tb dp a) {src n : ℕ} (x : Coeff r)
    (ptr : a item.val=(src : ℤ)) (coord : a index.val=(n : ℤ)) (vec : CoeffAt a src x)
    (apart : src=0 ∨ src+r ≤ dp ∨ dp+r+1 ≤ src) :
    let z := joinedVector x n
    Executed.count (seqs prepParts) a ≤ 27+20*r+SlideMemory.vectorFee (r+1) (zwidth z) := by
  intro z
  have high : 257 < dp := by have := h.stored.above; have := h.tableBelow; omega
  obtain ⟨b,join,ab,data⟩ := join_path x dp src n a high h.dest ptr coord h.matrix.columns h.literals vec apart
  have hb := h.keep (ab.mono (Finset.union_subset_union (by decide : joinRegs⊆insertRegs) (by rfl)))
  obtain ⟨e,key,be,j⟩ := key_path z joined Relax.key dp b high hb.dest hb.matrix.columns hb.literals
    (data.elim (fun h => by omega) And.right)
  have he := hb.keep (be.mono ((show keyWrites Relax.key⊆insertRegs by decide).trans Finset.subset_union_left))
  have ze := data.bank be (by decide)
  obtain ⟨c,wide,ec,zw⟩ := coeffWidth_path joined 140 dp z e (by decide) (by decide) (by decide) (by decide)
    he.literals he.matrix.columns he.dest ze
  have copyCost := join_count x dp src n a high h.dest ptr coord h.matrix.columns h.literals vec apart
  have kn := key_count z joined Relax.key dp b high hb.dest hb.matrix.columns hb.literals
    (data.elim (fun q => by omega) And.right)
  have wc := coeffWidth_count joined 140 dp z e (by decide) (by decide) (by decide) (by decide)
    he.literals he.matrix.columns he.dest ze
  let fin := wide.seq (Physical.skip _)
  change Executed.count (seqs (joinParts++[keyOf joined Relax.key,coeffWidth joined 140])) a ≤ _
  rw [Executed.append_count (xs := joinParts) (ys := [keyOf joined Relax.key,coeffWidth joined 140]) join (key.seq fin)]
  change _+Executed.count (.seq (keyOf joined Relax.key) (.seq (coeffWidth joined 140) .skip)) b ≤ _
  rw [Executed.seq key fin,Executed.seq wide (Physical.skip _),Executed.skip,kn]; omega

private theorem write_count {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d) (j : Fin A.size)
    (source : CoeffAt a dp z) (slot : a Relax.slot.val=(Slots.atIndex tb d j.val : ℤ)) :
    Executed.count writeSettled a ≤ 7+11*d := by
  let k := Slots.atIndex tb d j.val
  have high := h.stored.above
  have low : tb ≤ k := Nat.le_add_right ..
  have small := (Finset.mem_Ico.mp (Slots.member tb j (Nat.le_refl d))).2
  have past : k+1+d ≤ dp := by have := h.tableBelow; omega
  let os : Ops := [.store Relax.slot one,.add Relax.old Relax.slot one]
  let b := evalBlock os a
  have set := Physical.blockRun os a (by simp [os,Named.Op.lower])
  change a 192=(k : ℤ) at slot
  have ab := evalBlock_frame (ops := os) (m := a) (d := ({190,k} : Finset ℕ)) (by
    simp [os,Relax.old,Relax.slot,writesIn,Named.Op.lower,bank,Op.writeAddress,slot])
  have head : b k=1 := by simp [b,os,Relax.old,Relax.slot,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    slot,h.literals.2.1,show k≠190 by omega]
  have dest : b 190=((k+1 : ℕ) : ℤ) := by simp [b,os,Relax.old,Relax.slot,one,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,slot,h.literals.2.1,show 192≠k by omega,show 45≠k by omega]
  have reg (r : R) (notOld : r.val≠190) := ab r.val (by have := r.isLt; simp [notOld]; omega)
  have lit : Literals b := ⟨(reg 44 (by decide)).trans h.literals.1,(reg 45 (by decide)).trans h.literals.2.1,
    (reg 46 (by decide)).trans h.literals.2.2⟩
  have sb := source.untouched ab (by intro i; simp; omega)
  obtain ⟨u,copy,bu,out⟩ := copyZ_path Relax.old joined (k+1) dp z b (by omega) (by decide) (by decide) dest
    ((reg joined (by decide)).trans h.dest) ((reg rank (by decide)).trans h.matrix.columns) lit sb (ReadableDuring.right past)
  have cost := copyZ_count Relax.old joined (k+1) dp b (by omega) (Or.inr (by omega)) (by decide) (by decide) dest
    ((reg joined (by decide)).trans h.dest) ((reg rank (by decide)).trans h.matrix.columns) lit
  change Executed.count (.seq (block os) (.seq (copyZ Relax.old joined) .skip)) a≤_
  rw [Executed.seq set (copy.seq (Physical.skip _)),Executed.seq copy (Physical.skip _),Executed.skip,
    Executed.block os _ (by simp [os,Named.Op.lower])]
  change 2+(_+0)≤_; omega

theorem commit_count {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d)
    (source : CoeffAt a dp z) (choice : Relax.Decision B 0 (C5.score B 0 z) A tb (C5.parity z) a) :
    Executed.count (.ifPos Relax.improve writeSettled .skip) a ≤ 8+11*d := by
  let k := C5.parity z
  by_cases good : Relax.eligible B 0 (C5.score B 0 z) A k=true
  · have inside : k<A.size := by by_contra hn; simp [Relax.eligible,hn] at good
    obtain ⟨u,st,_,_⟩ := write_path h z ⟨k,inside⟩ source (choice.location inside)
    have on : 0<a Relax.improve.val := by rw [choice.improves]; change 0<(if Relax.eligible B 0 (C5.score B 0 z) A k then (1 : ℤ) else 0); simp [good]
    have cost := write_count h z ⟨k,inside⟩ source (choice.location inside)
    rw [Executed.yes on st]; omega
  · have off : ¬0<a Relax.improve.val := by rw [choice.improves]; change ¬0<(if Relax.eligible B 0 (C5.score B 0 z) A k then (1 : ℤ) else 0); simp [good]
    rw [Executed.no off (Physical.skip a),Executed.skip]; omega

end Layer
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
