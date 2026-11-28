import LinftySVP.Layered.Enumeration.Impl.Radix.CompactInit

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input)
open Main.Impl.Kit Main.Model Main.Impl.Leaf
open Main.Impl.Terminal (vector_length)
open Main.Impl.Terminal.Packet (Stored)
open Search.Terminal.Radix (Record)

set_option linter.unusedSimpArgs false

private theorem copy_cursor_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    {count left src : ℕ} {prev : ℤ} {x : Record}
    (c : CompactCursor p a j m src count left prev) (id : m 33 = x.id)
    (ix : x.id.toNat < liveCount j) (pos : 0 ≤ x.id) (countCap : count ≤ p.slots a)
    (usedCap : j.rows.length ≤ p.slots a) :
    let v := evalBlock copyCursorOps m
    Steps (p.window a) (block copyCursorOps) m v 5 ∧
    SameOutside ({16,17,18} : Finset ℕ) m v ∧
    Copy.Cursor v (rowBase p a (j.first+x.id.toNat)) (vectorBase p a count) (2*a.n) := by
  let i := j.first+x.id.toNat
  have hix : i < j.rows.length := by dsimp [i]; unfold liveCount at ix; omega
  have h := slot_le p a i (hix.le.trans usedCap)
  have lo := log_index p a; have high := (p.handle_addresses_lt a).2.1
  have reg := window_low p a; have dim := a.valid.1
  have stride : 3*a.n ≤ p.slots a*(3*a.n) := Nat.le_mul_of_pos_left _ (by unfold Prices.slots; omega)
  have wprod := Write.addrWidth (p.window a) ((Nat.le_add_left (i*(3*a.n)) (rowsBase p a)).trans (h.trans high.le))
  have wrow := Write.addrWidth (p.window a) (lo.trans high.le)
  have wm := Write.addrWidth (p.window a) (vector_le p a count countCap)
  have wi := slots_width p a (hix.le.trans usedCap)
  have wf := slots_width p a ((Nat.le_add_right j.first x.id.toNat).trans (hix.le.trans usedCap))
  have wd := slots_width p a (ix.le.trans ((Nat.sub_le ..).trans usedCap))
  have w0 := literal_width p a (i := 0) (by decide)
  have wst := Write.addrWidth (p.window a) (stride.trans ((Nat.le_add_left _ (rowsBase p a)).trans high.le))
  have wvec := Write.addrWidth (p.window a) ((show 2*a.n ≤ 3*a.n by omega).trans (stride.trans ((Nat.le_add_left _ (rowsBase p a)).trans high.le)))
  have k := c.regs; have dst := c.dst
  have first := k.first; have base := k.rows; have st := k.stride; have vn := k.vectorWords; have zero := k.descriptor.zero
  have idWord : m 33 = (x.id.toNat : ℤ) := id.trans (Int.toNat_of_nonneg pos).symm
  have eq1 : (j.first : ℤ)+(x.id.toNat : ℤ) = (i : ℤ) := (Int.natCast_add j.first _).symm
  have eq2 : (i : ℤ)*((3*a.n : ℕ) : ℤ) = ((i*(3*a.n) : ℕ) : ℤ) := (Int.natCast_mul ..).symm
  have eq3 : (rowsBase p a : ℤ)+((i*(3*a.n) : ℕ) : ℤ) = (rowBase p a i : ℤ) := (Int.natCast_add ..).symm
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := copyCursorOps) ?_,⟨?_,?_,?_⟩⟩
  · ram_step [copyCursorOps,idWord,first,base,st,vn,zero,dst,eq1,eq2,wprod,wrow,wm,wi,wf,wd,w0,wst,wvec]
  · unfold copyCursorOps; ram_eval
  all_goals ram_step [copyCursorOps,idWord,first,base,st,vn,zero,dst,eq1,eq2,eq3]

private theorem advance_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    {count left src : ℕ} {prev : ℤ}
    (c : CompactCursor p a j m src count left prev) (cap : count < p.slots a) :
    let u := evalBlock advanceOutputOps m
    Steps (p.window a) (block advanceOutputOps) m u 2 ∧ SameOutside ({36,37} : Finset ℕ) m u ∧
    CompactCursor p a j u src (count+1) left prev := by
  have hi := window_low p a
  have limit : p.vectors a+2+(2*a.n) ≤ (p.window a).hi := by
    simpa only [vectorBase,Nat.one_mul] using vector_le p a 1 (by omega)
  have wn := Write.addrWidth (p.window a) ((Nat.le_add_left (2*a.n) (p.vectors a+2)).trans limit)
  have wc := slots_width p a cap.le
  have wdst := Write.addrWidth (p.window a) (vector_le p a count cap.le)
  have w1 := literal_width p a (i := 1) (by decide)
  obtain ⟨h,hsrc,hprev,hcount,hdst,hleft⟩ := c
  have h1 := h.descriptor.one; have hw := h.vectorWords
  have out : (vectorBase p a count : ℤ)+((2*a.n : ℕ) : ℤ) = (vectorBase p a (count+1) : ℤ) := by
    rw [vector_next,Int.natCast_add]
  have f : SameOutside ({36,37} : Finset ℕ) m (evalBlock advanceOutputOps m) :=
    evalBlock_frame (by unfold advanceOutputOps; ram_eval)
  refine ⟨Steps.block _ (by unfold advanceOutputOps; ram_eval),f,
    ⟨h.keep (fun i hi => f i (by simp; omega)),
      (f _ (by decide)).trans hsrc, (f _ (by decide)).trans hprev,
      by ram_step [advanceOutputOps,hcount,h1,Int.natCast_add,Nat.cast_ofNat],
      by unfold advanceOutputOps; ram_eval, (f _ (by decide)).trans hleft⟩⟩

def emitWrites (p : Prices) (a : Input) (i : ℕ) :=
  ({16,17,18,19,20,36,37,256} : Finset ℕ) ∪ Finset.Ico (vectorBase p a i) (vectorBase p a (i+1))

theorem emit_scan {p : Prices} {a : Input} {i : ℕ} : emitWrites p a i ⊆ scanWrites p a i (i+1) :=
  Finset.union_subset_union (by decide) (by rfl)

private theorem vector_words_fit {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (lg : LogData p a j m) {v : Vec a.n} (h : v ∈ j.rows) :
    ∀ z ∈ wordsV v, bits z ≤ ((p.window a).env 0).width := fun z hz =>
  ((lg.good v h).2.2.1 z hz).trans ((Main.payload_fits_word a).trans (by simp only [Main.Window.env,Prices.window]; omega))

theorem emit_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    {src count left : ℕ} {prev : ℤ} {x : Record}
    (input : x ∈ records p a j) (c : CompactCursor p a j m src count left prev)
    (lg : LogData p a j m) (hId : m 33 = x.id) (room : count < p.slots a) :
    ∃ u, Steps (p.window a) emitRow m u (16*a.n+11) ∧
      SameOutside (emitWrites p a count) m u ∧
      CompactCursor p a j u src (count+1) left prev ∧
      Stored u (vectorBase p a count) (wordsV (vectorOf j x)) := by
  obtain ⟨pos,ix,key,mem⟩ := record_spec input
  let i := j.first+x.id.toNat
  have hx : i < j.rows.length := by dsimp [i]; unfold liveCount at ix; omega
  have vec : vectorOf j x = j.rows[i] := by simp [vectorOf,i,hx]
  let words := wordsV (vectorOf j x)
  have len : words.length = 2*a.n := vector_length _
  have high := log_low p a
  have rowLow : 264 < rowBase p a i := high.trans_le (by unfold rowBase rowsBase; omega)
  have row1 := row_before_index (p := p) (a := a) (hx.trans_le lg.room)
  have row2 : rowBase p a i + words.length ≤ p.indexA a := by rw [len]; unfold keyBase at row1; omega
  have hidx := (p.handle_addresses_lt a).2.1
  obtain ⟨sa,sb,ab,bv⟩ := buffers_bounds p a
  have dstLow : 264 < vectorBase p a count := by have := log_index p a; unfold rowsBase at this; unfold vectorBase; omega
  have dstHi : vectorBase p a count + words.length ≤ (p.window a).hi := by rw [len,← vector_next]; exact vector_le p a _ room
  obtain ⟨head,f,cur⟩ := copy_cursor_path c hId ix pos room.le lg.room
  let v := evalBlock copyCursorOps m
  have cv : CompactCursor p a j v src count left prev := c.keepRegs (fun k hk => f k (by simp; omega))
  have data : Stored v (rowBase p a i) words := fun k hk =>
    (f _ (by simp; omega)).trans ((show Stored m (rowBase p a i) words by dsimp [words]; rw [vec]; exact lg.vector i hx) k hk)
  obtain ⟨y,copy,kept,got⟩ := Copy.path (w := p.window a) (m := v) (src := rowBase p a i)
    (dst := vectorBase p a count) (xs := words)
    (by omega) (by omega) (row2.trans hidx.le) dstHi (Or.inr (by (unfold vectorBase; omega)))
    ⟨cur.source,cur.destination,len.symm ▸ cur.remaining⟩ data (vector_words_fit lg mem)
  have ycur : CompactCursor p a j y src count left prev :=
    cv.keepRegs (fun k hk => kept k (Copy.reg_outside (by simp [Copy.bankWrites]; omega) (by omega)))
  obtain ⟨end_,endF,fin⟩ := advance_path ycur room
  have copyF : SameOutside (emitWrites p a count) v y := kept.mono (by
    unfold Copy.writes emitWrites; rw [len,← vector_next]; exact Finset.union_subset_union (by decide) le_rfl)
  have steps : Steps (p.window a) emitRow m (evalBlock advanceOutputOps y) (5+(8*words.length+4+2)) :=
    head.seq (copy.seq end_)
  rw [show 5+(8*words.length+4+2) = 16*a.n+11 by rw [len]; omega] at steps
  exact ⟨_,steps,
    (f.mono ((by decide : ({16,17,18} : Finset ℕ) ⊆ _).trans Finset.subset_union_left)).trans
      (copyF.trans (endF.mono ((by decide : ({36,37} : Finset ℕ) ⊆ _).trans Finset.subset_union_left))),
    fin, fun k hk => (endF _ (by simp; omega)).trans (got k hk)⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
