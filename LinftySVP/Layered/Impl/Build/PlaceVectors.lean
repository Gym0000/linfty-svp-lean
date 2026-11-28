import LinftySVP.Layered.Impl.Build.InitialDirectory

/-! Populate a new page from a saved offset and the immutable basis/grid prefixLen. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open Merge.Words

structure PagePointers (x : Ctx) (i : ℕ) (m : Memory) : Prop where
  current : m 160 = x.current i
  left : m 178 = x.leftOffset i
  right : m 179 = x.rightOffset i
  marker : m 161 = x.marker i
  wire : m 162 = x.wire i
  tail : m 163 = x.tail i

theorem Ctx.vector_room (x : Ctx) {i : ℕ} (live : i ≤ x.k.val) :
    x.tail i+2*x.a.n+1 ≤ x.child.ptr-1 := by
  have pos : 1 ≤ Lcap x.a.n := Implementation.ClosureThreshold.Lmax_pos _
  have h := x.below_link live (xs := [x.c]) (ys := []) pos (Nat.zero_le _)
  simp only [Ctx.lists,listWords_length,List.length_singleton,List.length_nil,Nat.mul_one,Nat.mul_zero] at h
  omega

theorem Ctx.port_order (x : Ctx) (i : ℕ) :
    x.w.ptr < x.base ∧ x.base ≤ x.slot i ∧ x.slot i+31 < x.current i ∧
    x.current i+2*x.a.n ≤ x.marker i ∧ x.marker i+1 = x.wire i ∧ x.wire i+x.common.length = x.tail i := by
  refine ⟨x.base_low,Nat.le_add_right ..,by unfold current; omega,?_,rfl,rfl⟩
  unfold marker rightOffset leftOffset; omega

private def locCells : Finset ℕ := {160,178,179,161,162,163}
private def copyCells (x : Ctx) (i : ℕ) := Leaf.Copy.bankWrites ∪
  (Finset.Ico (x.current i) (x.current i+2*x.a.n) ∪ Finset.Ico (x.wire i) (x.tail i+2*x.a.n))
def vectorWrites (x : Ctx) (i : ℕ) := locCells ∪ copyCells x i

private theorem locations_path {w : Window} {m : Memory} (f width prefixLen : ℕ)
    (page : m 164 = f) (v : m 154 = width) (p : m 156 = prefixLen) (one : m 150 = 1)
    (low : 257 < f) (hi : f+32+width+width+width+1+prefixLen ≤ w.hi) :
    let cur := f+32
    let l := cur+width
    let r := l+width
    let mark := r+width
    let z := evalBlock Controller.locations m
    Steps w (block Controller.locations) m z 7 ∧ SameOutside locCells m z ∧
      z 160 = cur ∧ z 178 = l ∧ z 179 = r ∧ z 161 = mark ∧ z 162 = (mark+1 : ℕ) ∧
      z 163 = (mark+1+prefixLen : ℕ) := by
  let cur := f+32
  let l := cur+width
  let r := l+width
  let mark := r+width
  let tr : List Instruction := [.lit 160 32,.add 160 164 160 f 32,.add 178 160 154 cur width,
    .add 179 178 154 l width,.add 161 179 154 r width,.add 162 161 150 mark 1,.add 163 162 156 (mark+1) prefixLen]
  have ok : Merge.Words.valid w locCells tr m := by
    simp [tr,cur,l,r,mark,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.dest,
      Instruction.value,Finsupp.update_apply,locCells,page,v,p,one] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨safe,wr,e⟩ := Merge.Words.trace (by change 256 < _; omega) ok
  change evalBlock Controller.locations m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [e]; simp [tr,cur,l,r,mark,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply]

private theorem copy_reg {p n : ℕ} {m u : Memory} (h : SameOutside (Leaf.Copy.writes p n) m u)
    (lo : 257 < p) (r : ℕ) (hr : 24 < r) (hi : r < 256) : u r = m r :=
  h r (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_Ico]; omega)

private theorem copy_stored {p n s : ℕ} {xs : List ℤ} {m u : Memory}
    (h : SameOutside (Leaf.Copy.writes p n) m u) (sl : 257 < s)
    (apart : s+xs.length ≤ p ∨ p+n ≤ s) (stored : Stored m s xs) : Stored u s xs :=
  stored.keep (fun a lo hi => h a (by
    simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico]; omega))

private theorem copy_part {x : Ctx} {i d n : ℕ} (region :
    (x.current i ≤ d ∧ d+n ≤ x.current i+2*x.a.n) ∨ (x.wire i ≤ d ∧ d+n ≤ x.tail i+2*x.a.n)) :
    Leaf.Copy.writes d n ⊆ copyCells x i := by
  intro a ha
  simp only [copyCells,Leaf.Copy.writes,Finset.mem_union,Finset.mem_Ico] at ha ⊢
  rcases ha with ha|ha
  · exact Or.inl ha
  · right; rcases region with r|r <;> first | left; constructor <;> omega | right; constructor <;> omega

theorem place_vectors {x : Ctx} {i src : ℕ} {m : Memory} (c : Vec x.a.n) (live : i ≤ x.k.val)
    (zero : m 149 = 0) (one : m 150 = 1) (width : m 154 = (2*x.a.n : ℕ)) (len : m 156 = x.common.length)
    (page : m 164 = x.slot i) (prefixPtr : m 171 = (x.w.ptr+1 : ℕ)) (offsetPtr : m 172 = src)
    (input : Stored m src (wordsV c)) (original : Stored m (x.w.ptr+1) x.common)
    (srcLow : 257 < src) (srcHigh : src+2*x.a.n ≤ x.current i)
    (cw : WordBound x.a (wordsV c)) (pw : WordBound x.a x.common) :
    ∃ z, Steps x.w Controller.placeVectors m z (8*(x.common.length+4*x.a.n)+28) ∧
      SameOutside (vectorWrites x i) m z ∧ PagePointers x i z ∧
      Stored z (x.current i) (wordsV c) ∧ Stored z (x.wire i) x.common ∧ Stored z (x.tail i) (wordsV c) := by
  obtain ⟨b,baseLo,curLo,mid,mark,tail⟩ := x.port_order i
  have above := x.w.above
  have big := x.vector_room live
  have endRoom := x.child_room
  have origRoom : x.w.ptr+1+x.common.length ≤ x.base := by
    unfold Ctx.base; have len := x.original_length; omega
  obtain ⟨loc,fl,current,left,right,marker,wire,tailPtr⟩ := locations_path (x.slot i) (2*x.a.n) x.common.length
    page width len one (by omega) (show x.tail i ≤ x.w.hi from (by omega))
  let u := evalBlock Controller.locations m
  have atR (j : ℕ) (h : j ∉ locCells) : u j = m j := fl j h
  have keepData {p : ℕ} {xs : List ℤ} (h : Stored m p xs) (lo : 257 < p) : Stored u p xs :=
    h.keep (fun a aa _ => fl a (by simp [locCells]; omega))
  have ww (xs) (wd : WordBound x.a xs) (z) (hz : z ∈ xs) := (wd z hz).trans
    ((payload_fits_word x.a).trans (x.fits.2.trans (show x.w.width ≤ (x.w.env 0).width by simp [Window.env]; omega)))
  have vc := vector_length c
  obtain ⟨v,cp1,f1,stored1⟩ := Moves.copy_path 172 160 154 src (x.current i) (wordsV c)
    (by decide) (by decide) (by decide) ((atR 149 (by decide)).trans zero)
    ((atR 172 (by decide)).trans offsetPtr) current (vc ▸ (atR 154 (by decide)).trans width)
    srcLow (by omega) (by omega) (by omega) (Or.inr (by omega)) (keepData input srcLow) (ww _ cw)
  have reg1 (r) (hr : 24 < r) (hl : r < 256) := copy_reg f1 (by omega) r hr hl
  have common1 := copy_stored f1 (by omega) (Or.inl (by omega)) (keepData original (by omega))
  obtain ⟨a,cp2,f2,stored2⟩ := Moves.copy_path 171 162 156 (x.w.ptr+1) (x.wire i) x.common
    (by decide) (by decide) (by decide) ((reg1 149 (by decide) (by decide)).trans ((atR 149 (by decide)).trans zero))
    ((reg1 171 (by decide) (by decide)).trans ((atR 171 (by decide)).trans prefixPtr))
    ((reg1 162 (by decide) (by decide)).trans wire) ((reg1 156 (by decide) (by decide)).trans ((atR 156 (by decide)).trans len))
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) common1 (ww _ pw)
  have reg2 (r) (hr : 24 < r) (hl : r < 256) := (copy_reg f2 (by omega) r hr hl).trans (reg1 r hr hl)
  have current2 := copy_stored f2 (by omega) (Or.inl (by omega)) stored1
  obtain ⟨z,cp3,f3,stored3⟩ := Moves.copy_path 160 163 154 (x.current i) (x.tail i) (wordsV c)
    (by decide) (by decide) (by decide) ((reg2 149 (by decide) (by decide)).trans ((atR 149 (by decide)).trans zero))
    ((reg2 160 (by decide) (by decide)).trans current) ((reg2 163 (by decide) (by decide)).trans tailPtr)
    (vc ▸ (reg2 154 (by decide) (by decide)).trans ((atR 154 (by decide)).trans width))
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) current2 (ww _ cw)
  have reg3 (r) (hr : 24 < r) (hl : r < 256) := (copy_reg f3 (by omega) r hr hl).trans (reg2 r hr hl)
  have f := (f1.mono (copy_part (x := x) (i := i) (Or.inl ⟨le_rfl,by omega⟩))).trans
    ((f2.mono (copy_part (Or.inr ⟨le_rfl,by omega⟩))).trans (f3.mono (copy_part (Or.inr ⟨by omega,by omega⟩))))
  refine ⟨z,?_,(fl.mono Finset.subset_union_left).trans (f.mono Finset.subset_union_right),
    ⟨(reg3 160 (by decide) (by decide)).trans current,(reg3 178 (by decide) (by decide)).trans left,
      (reg3 179 (by decide) (by decide)).trans right,(reg3 161 (by decide) (by decide)).trans marker,
      (reg3 162 (by decide) (by decide)).trans wire,(reg3 163 (by decide) (by decide)).trans tailPtr⟩,
    copy_stored f3 (by omega) (Or.inl (by omega)) current2,copy_stored f3 (by omega) (Or.inl (by omega)) stored2,stored3⟩
  rw [show 8*(x.common.length+4*x.a.n)+28 =
    7+((8*(wordsV c).length+7)+((8*x.common.length+7)+(8*(wordsV c).length+7))) by omega]
  exact loc.seq (cp1.seq (cp2.seq cp3))

end LinftySVP.Layered.Main.Impl.Build
