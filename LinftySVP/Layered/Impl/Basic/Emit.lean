import LinftySVP.Layered.Impl.Basic.Parts

/-! Emitting stored word blocks to consecutive cells. A segment names a
register holding its source address and a register holding its length; the
destination cursor is register 13 and register 8 holds zero. The copy loop
reads every source word before it is overwritten, so all sources must lie
below the destination. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)
open Merge

/-- Registers a segment may name: neither the cursor, the zero register nor
a register of the copy loop. -/
def Free (r : Fin 256) : Prop :=
  r.val ≠ 8 ∧ r.val ≠ 13 ∧ r.val ≠ 16 ∧ r.val ≠ 17 ∧ r.val ≠ 18 ∧ r.val ≠ 19 ∧ r.val ≠ 20

/-- Cells and registers written while emitting `len` words at `dst`. -/
def emitWrites (dst len : ℕ) : Finset ℕ := insert 13 (Leaf.Copy.writes dst len)

def segHead (src cnt : Fin 256) : Ops := [.add 16 src 8,.add 17 13 8,.add 18 cnt 8]

/-- Copy one block and advance the cursor by its length. -/
def seg (src cnt : Fin 256) : Text :=
  .seq (block (segHead src cnt)) (.seq Leaf.Copy.code (block [.add 13 13 cnt]))

def emit : List (Fin 256 × Fin 256) → Text
  | [] => .skip
  | (src,cnt) :: rest => .seq (seg src cnt) (emit rest)

theorem emitWrites_low {dst len i : ℕ} (low : 257 < dst) (h : i ≤ 255) (h8 : i ≠ 13)
    (h16 : i ≠ 16) (h17 : i ≠ 17) (h18 : i ≠ 18) (h19 : i ≠ 19) (h20 : i ≠ 20) :
    i ∉ emitWrites dst len := by
  simp only [emitWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_insert,Finset.mem_union,
    Finset.mem_singleton,Finset.mem_Ico]
  omega

theorem emitWrites_cell {dst len i : ℕ} (low : 257 < i) (h : i < dst ∨ dst+len ≤ i) :
    i ∉ emitWrites dst len := by
  simp only [emitWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_insert,Finset.mem_union,
    Finset.mem_singleton,Finset.mem_Ico]
  omega

theorem seg_path {w : Window} {m : Memory} {src cnt : Fin 256} {p dst : ℕ} {xs : List ℤ}
    (fs : Free src) (fc : Free cnt) (low : 257 < p) (below : p+xs.length ≤ dst)
    (room : dst+xs.length ≤ w.hi) (zero : m 8 = 0) (hp : m src.val = p)
    (hc : m cnt.val = xs.length) (hd : m 13 = dst) (data : Stored m p xs)
    (width : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w (seg src cnt) m u (8*xs.length+8) ∧
      SameOutside (emitWrites dst xs.length) m u ∧ Stored u dst xs ∧
      u 13 = (dst+xs.length : ℕ) := by
  obtain ⟨f8,f13,f16,f17,f18,f19,f20⟩ := fs
  obtain ⟨g8,g13,g16,g17,g18,g19,g20⟩ := fc
  let tr : List Words.Instruction :=
    [.add 16 src 8 p 0,.add 17 13 8 dst 0,.add 18 cnt 8 xs.length 0]
  have ok : Words.valid w ({16,17,18} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,zero,hp,hc,hd] <;>
    (repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock (segHead src cnt) m = _ at e
  set v := evalBlock (segHead src cnt) m with hv
  have keep1 : ∀ i, i ∉ ({16,17,18} : Finset ℕ) → v i = m i := evalBlock_frame fr
  have cur : Leaf.Copy.Cursor v p dst xs.length := by
    refine ⟨?_,?_,?_⟩ <;> rw [e] <;>
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
       Finsupp.update_apply]
  have data1 : Stored v p xs :=
    stored_keep data (fun i lo _ => keep1 i (by simp; omega))
  obtain ⟨u2,run,same2,stored⟩ := Leaf.Copy.path (w := w) (xs := xs) (m := v) (src := p) (dst := dst)
    low (by omega) (by omega) room (Or.inr below) cur data1 width
  have keep2 : ∀ i, i ∉ Leaf.Copy.writes dst xs.length → u2 i = v i := same2
  have c13 : u2 13 = dst :=
    (keep2 13 (Leaf.Copy.reg_outside (by decide) (by omega))).trans ((keep1 13 (by decide)).trans hd)
  have cc : u2 cnt.val = xs.length := by
    rw [keep2 _ (Leaf.Copy.reg_outside (by simp [Leaf.Copy.bankWrites]; omega) (by omega)),
      keep1 _ (by simp; omega),hc]
  let tr2 : List Words.Instruction := [.add 13 13 cnt dst xs.length]
  have ok2 : Words.valid w ({13} : Finset ℕ) tr2 u2 := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr2,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,c13,cc] <;>
    (repeat' apply And.intro) <;>
    first | trivial | rfl | omega | skip
  obtain ⟨safe2,fr2,e2⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok2
  change evalBlock [.add 13 13 cnt] u2 = _ at e2
  have last : evalBlock [.add 13 13 cnt] u2 = u2.update 13 ((dst+xs.length : ℕ) : ℤ) := by
    rw [e2]; rfl
  have s1 : Steps w (block (segHead src cnt)) m v 3 := Steps.block (segHead src cnt) safe
  have s3 : Steps w (block [.add 13 13 cnt]) u2 (u2.update 13 ((dst+xs.length : ℕ) : ℤ)) 1 := by
    rw [← last]; exact Steps.block _ safe2
  have fr1 : SameOutside ({16,17,18} : Finset ℕ) m v := evalBlock_frame fr
  refine ⟨u2.update 13 ((dst+xs.length : ℕ) : ℤ),?_,?_,?_,?_⟩
  · have h := s1.seq (run.seq s3)
    rwa [show 3+(8*xs.length+4+1) = 8*xs.length+8 by omega] at h
  · refine (fr1.mono ?_).trans ((same2.mono ?_).trans
      ((SameOutside.refl _ u2).update (Finset.mem_insert_self _ _) _))
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      simp only [emitWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_insert,
        Finset.mem_union,Finset.mem_singleton]
      omega
    · intro i hi
      exact Finset.mem_insert_of_mem hi
  · intro i hi
    rw [Finsupp.update_apply,ite_eq_right_iff.mpr (fun h => by omega)]
    exact stored i hi
  · simp

/-- A block of words with its source cell and the two registers naming it. -/
structure Seg where
  src : Fin 256
  cnt : Fin 256
  addr : ℕ
  words : List ℤ

def Seg.regs (x : Seg) : Fin 256 × Fin 256 := (x.src,x.cnt)

/-- The segment can be emitted from memory `m` to a cursor at or above `dst`. -/
def Seg.Ready (w : Window) (m : Memory) (dst : ℕ) (x : Seg) : Prop :=
  Free x.src ∧ Free x.cnt ∧ 257 < x.addr ∧ x.addr+x.words.length ≤ dst ∧
    m x.src.val = x.addr ∧ m x.cnt.val = x.words.length ∧ Stored m x.addr x.words ∧
    ∀ z ∈ x.words, bits z ≤ (w.env 0).width

theorem Free.reg {r : Fin 256} (h : Free r) {dst len : ℕ} (low : 257 < dst) :
    r.val ∉ emitWrites dst len := by
  obtain ⟨_,h13,h16,h17,h18,h19,h20⟩ := h
  exact emitWrites_low low (by have := r.isLt; omega) h13 h16 h17 h18 h19 h20

theorem emit_path {w : Window} : ∀ (xs : List Seg) (m : Memory) (dst : ℕ),
    (∀ x ∈ xs, x.Ready w m dst) → m 8 = 0 → m 13 = dst → 257 < dst →
    dst+(xs.flatMap Seg.words).length ≤ w.hi →
    ∃ u, Steps w (emit (xs.map Seg.regs)) m u (8*(xs.flatMap Seg.words).length+8*xs.length) ∧
      SameOutside (emitWrites dst (xs.flatMap Seg.words).length) m u ∧
      Stored u dst (xs.flatMap Seg.words) ∧ u 13 = (dst+(xs.flatMap Seg.words).length : ℕ)
  | [], m, dst, _, _, hd, _, _ => ⟨m,by exact Steps.skip w m,SameOutside.refl _ _,
      stored_nil _ _,by simpa using hd⟩
  | x :: xs, m, dst, ready, zero, hd, low, room => by
    obtain ⟨fs,fc,lo,below,hp,hc,data,width⟩ := ready x List.mem_cons_self
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.length_cons] at room ⊢
    obtain ⟨u,run,same,stored,cursor⟩ := seg_path fs fc lo below (by omega) zero hp hc hd data width
    have keepCell : ∀ i, 257 < i → i < dst → u i = m i := fun i lo hi =>
      same _ (emitWrites_cell lo (Or.inl hi))
    have ready' : ∀ y ∈ xs, y.Ready w u (dst+x.words.length) := by
      intro y hy
      obtain ⟨fs',fc',lo',below',hp',hc',data',width'⟩ := ready y (List.mem_cons_of_mem _ hy)
      exact ⟨fs',fc',lo',by omega,(same _ (fs'.reg low)).trans hp',(same _ (fc'.reg low)).trans hc',
        stored_keep data' (fun i l h => keepCell i (by omega) (by omega)),width'⟩
    have z8 : u 8 = 0 := (same 8 (emitWrites_low low (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))).trans zero
    obtain ⟨v,run',same',stored',cursor'⟩ := emit_path xs u (dst+x.words.length) ready' z8 cursor
      (by omega) (by omega)
    have back : ∀ i, 257 < i → i < dst+x.words.length → v i = u i := fun i lo hi =>
      same' _ (emitWrites_cell lo (Or.inl hi))
    refine ⟨v,?_,?_,?_,?_⟩
    · have steps := run.seq run'
      rw [show 8*x.words.length+8+(8*(xs.flatMap Seg.words).length+8*xs.length) =
        8*(x.words.length+(xs.flatMap Seg.words).length)+8*(xs.length+1) by ring] at steps
      exact steps
    · refine (same.mono ?_).trans (same'.mono ?_) <;> intro i hi <;>
      simp only [emitWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_insert,
        Finset.mem_union,Finset.mem_singleton,Finset.mem_Ico] at hi ⊢ <;> omega
    · refine stored_append.mpr ⟨stored_keep stored (fun i lo hi => back i (by omega) hi),?_⟩
      exact stored'
    · rw [cursor']
      push_cast
      ring

end LinftySVP.Layered.Main.Impl.Basic
