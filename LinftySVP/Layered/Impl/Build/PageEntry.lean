import LinftySVP.Layered.Impl.Build.Reload

/-! Per-page writes and the descriptor of a newly entered non-root node. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open private locCells copyCells from LinftySVP.Layered.Impl.Build.PlaceVectors
open private stored_parts from LinftySVP.Layered.Impl.Build.StartFrame

structure Directory (x : Ctx) (m : Memory) : Prop where
  base : m 0 = x.w.ptr
  br : m 1 = 257
  high : m 2 = x.w.hi
  head : m x.w.ptr = x.payload.length
  payload : Stored m (x.w.ptr+1) x.payload
  stride : m (x.base+1) = x.stride
  child : m (x.base+2) = x.child.ptr
  len : m (x.base+3) = x.common.length
  depth : m (x.base+4) = treeDepth x.a.n
  dim : m (x.base+5) = x.a.n
  link : m (x.child.ptr-1) = x.w.ptr

theorem Frame.directory {x : Ctx} {σ m} (f : Frame x σ m) : Directory x m :=
  ⟨f.call.base,f.call.brkReg,f.call.top,f.call.head,f.call.payload,f.stride,f.call.child,
    f.prefixLength,f.depth,f.dim,f.call.link⟩

def areaWrites (x : Ctx) (i j : ℕ) := tempBank ∪ {x.base} ∪ Finset.Ico (x.slot i+8) (x.slot (j+1)-1)

theorem Ctx.page_vectors (x : Ctx) (i : ℕ) : x.tail i+2*x.a.n+1 < x.slot (i+1) := by
  have pos : 1 ≤ Lcap x.a.n := Implementation.ClosureThreshold.Lmax_pos _
  have cap := x.frame_room i (xs := [x.c]) (ys := []) pos (Nat.zero_le _)
  simp only [Ctx.lists,listWords_length,List.length_singleton,List.length_nil,Nat.mul_one,Nat.mul_zero] at cap
  omega

theorem Ctx.stride_pos (x : Ctx) : 0 < x.stride := by unfold Ctx.stride page pageFactor; positivity

theorem area_subset {x : Ctx} {i j a b : ℕ} (left : a ≤ i) (right : j ≤ b) :
    areaWrites x i j ⊆ areaWrites x a b := by
  have l := x.slot_mono left
  have r := x.slot_mono (Nat.succ_le_succ right)
  change x.slot (j+1) ≤ x.slot (b+1) at r
  intro p hp
  rcases Finset.mem_union.mp hp with old|cell
  · exact Finset.mem_union_left _ old
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp cell).1; omega,
      by have := (Finset.mem_Ico.mp cell).2; omega⟩)

theorem area_owned (x : Ctx) (i : ℕ) {j : ℕ} (live : j ≤ x.k.val) : areaWrites x i j ⊆ footprint x.w := by
  have le := x.slot_mono (Nat.succ_le_succ live)
  change x.slot (j+1) ≤ x.slot (x.k.val+1) at le
  rw [← x.child_ptr] at le
  have a := x.slot_low i
  have b := x.base_low
  have dir := x.scalar_room (i := 0) (Nat.zero_le _)
  rw [x.slot_zero] at dir
  have h := x.child_room
  intro p hp
  simp only [areaWrites,tempBank,footprint,Finset.mem_union,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_range] at *
  omega

theorem Directory.keep {x : Ctx} {m u} {i j : ℕ} (d : Directory x m) (live : j ≤ x.k.val)
    (same : SameOutside (areaWrites x i j) m u) : Directory x u := by
  have above := x.w.above
  have b := x.base_low
  have lo : x.base ≤ x.slot i := Nat.le_add_right ..
  have endPage := x.slot_mono (Nat.succ_le_succ live)
  change x.slot (j+1) ≤ x.slot (x.k.val+1) at endPage
  rw [← x.child_ptr] at endPage
  have cap := x.scalar_room (i := 0) (Nat.zero_le _)
  rw [x.slot_zero] at cap
  have keep (p : ℕ) (outside : p < 3 ∨ x.w.ptr ≤ p ∧
      (p < x.base ∨ x.base < p ∧ p < x.base+8 ∨ p = x.child.ptr-1)) : u p = m p := by
    apply same
    simp only [areaWrites,tempBank,Finset.mem_union,Finset.mem_singleton,Finset.mem_Ico]; omega
  have payload := d.payload.keep (fun p lo hi => keep p (Or.inr ⟨by omega,Or.inl (by unfold Ctx.base; omega)⟩))
  exact ⟨(keep 0 (by omega)).trans d.base,(keep 1 (by omega)).trans d.br,(keep 2 (by omega)).trans d.high,
    (keep _ (by omega)).trans d.head,payload,(keep _ (by omega)).trans d.stride,(keep _ (by omega)).trans d.child,
    (keep _ (by omega)).trans d.len,(keep _ (by omega)).trans d.depth,(keep _ (by omega)).trans d.dim,
    (keep _ (by omega)).trans d.link⟩

theorem Ancestor.keepPage {x : Ctx} {m u : Memory} {i k : ℕ} {f : Susp x.a.n}
    (h : Ancestor x i k f m) (cap : ∀ xs, f.left = some xs → xs.length ≤ Lcap x.a.n)
    (same : ∀ p, x.slot i+8 ≤ p → p < x.slot (i+1) → u p = m p) : Ancestor x i k f u := by
  have room := x.page_vectors i
  have cur : x.current i = x.slot i+32 := rfl
  have le : x.leftOffset i = x.current i+2*x.a.n := rfl
  have ri : x.rightOffset i = x.leftOffset i+2*x.a.n := rfl
  have ma : x.marker i = x.rightOffset i+2*x.a.n := rfl
  have wi : x.wire i = x.marker i+1 := rfl
  have ta : x.tail i = x.wire i+x.common.length := rfl
  have keep {p : ℕ} {ws : List ℤ} (s : SavedWords x p ws m) (lo : x.slot i+8 ≤ p)
      (hi : p+ws.length ≤ x.slot (i+1)) : SavedWords x p ws u :=
    ⟨s.low,s.before,s.data.keep (fun a l r => same a (by omega) (by omega))⟩
  refine ⟨(same _ (by omega) (by omega)).trans h.level,(same _ (by omega) (by omega)).trans h.phase,
    keep h.input (by omega) (by rw [vector_length]; omega),keep h.common (by omega) (by omega),
    keep h.sampled (by omega) (by rw [vector_length]; omega),
    keep h.right (by omega) (by rw [vector_length]; omega),?_⟩
  intro xs hx
  have lr := x.frame_room i (cap xs hx) (ys := []) (Nat.zero_le _)
  apply keep (h.left xs hx) (by unfold Ctx.lists; omega) (by omega)

theorem ancestor_before {x : Ctx} {m u i j b k} {f : Susp x.a.n} (h : Ancestor x i k f m)
    (valid : f.Good x k) (lt : i < j) (fr : SameOutside (areaWrites x j b) m u) :
    Ancestor x i k f u := by
  obtain ⟨l,_,_,_,left⟩ := valid
  have hi := x.slot_mono (show i+1 ≤ j from lt)
  have lo : x.base ≤ x.slot i := Nat.le_add_right ..
  have b := x.base_low
  have above := x.w.above
  apply h.keepPage (fun xs hx => build_length _ _ _ _ _ (left xs hx))
  intro p l r
  apply fr
  simp only [areaWrites,tempBank,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]; omega

structure EntryData (x : Ctx) (i k : ℕ) (c : Vec x.a.n) (u : Memory) : Prop where
  mark : Marked x i k u
  current : Stored u (x.current i) (wordsV c)
  common : Stored u (x.wire i) x.common
  offset : Stored u (x.tail i) (wordsV c)

theorem enter_page {x : Ctx} {m : Memory} {i k src : ℕ} (c : Vec x.a.n) (live : i ≤ x.k.val)
    (small : k ≤ treeDepth x.a.n) (zero : m 149 = 0) (one : m 150 = 1)
    (base : m 151 = x.base) (word : m 154 = (2*x.a.n : ℕ)) (len : m 156 = x.common.length)
    (level : m 158 = k) (active : m 164 = x.slot i) (prefixPtr : m 171 = (x.w.ptr+1 : ℕ))
    (offsetPtr : m 172 = src) (input : Stored m src (wordsV c)) (payload : Stored m (x.w.ptr+1) x.payload)
    (srcLow : 257 < src) (srcHigh : src+2*x.a.n ≤ x.current i) (cw : WordBound x.a (wordsV c)) :
    ∃ u j, Steps x.w Controller.enterNode m u j ∧ j ≤ 8*(x.common.length+4*x.a.n)+52 ∧
      SameOutside (areaWrites x i i) m u ∧ EntryData x i k c u := by
  obtain ⟨b,f,cur,mid,mark,tail⟩ := x.port_order i
  have above := x.w.above
  have room := x.page_vectors i
  have wp : WordBound x.a x.common := fun z hz => x.call.2.2 z (List.mem_append_left _ (List.mem_append_left _ hz))
  rw [x.payload_eq,List.append_assoc] at payload
  obtain ⟨t,placed,fr,p,atCur,atWire,atTail⟩ := place_vectors c live zero one word len active prefixPtr
    offsetPtr input (stored_parts payload).1 srcLow srcHigh cw wp
  have r (a : ℕ) (hr : a ∈ ({149,150,151,154,156,158,164} : Finset ℕ)) : t a = m a := by
    apply fr
    simp only [vectorWrites,locCells,copyCells,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_Ico,
      Finset.mem_insert,Finset.mem_singleton] at hr ⊢; omega
  obtain ⟨u,j,last,hj,fe,marked⟩ := mark_entry live small p ((r 158 (by decide)).trans level)
    ((r 164 (by decide)).trans active) ((r 151 (by decide)).trans base) ((r 150 (by decide)).trans one)
    ((r 149 (by decide)).trans zero) ((r 156 (by decide)).trans len) ((r 154 (by decide)).trans word)
  have vc := vector_length c
  have keep (a : ℕ) (lo : x.current i ≤ a) (ne : a ≠ x.marker i) : u a = t a := by
    apply fe; simp only [markWrites,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]; omega
  refine ⟨u,_,placed.seq last,by omega,(fr.mono ?_).trans (fe.mono ?_),marked,
    atCur.keep (fun a l h => keep a l (by omega)),atWire.keep (fun a l _ => keep a (by omega) (by omega)),
    atTail.keep (fun a l _ => keep a (by omega) (by omega))⟩
  all_goals intro a ha
  all_goals simp only [areaWrites,tempBank,vectorWrites,locCells,copyCells,Leaf.Copy.bankWrites,markWrites,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at ha ⊢
  all_goals omega

end LinftySVP.Layered.Main.Impl.Build
