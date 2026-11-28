import LinftySVP.Layered.Enumeration.Impl.Amplify.Code
import LinftySVP.Layered.Impl.Merge.Signed

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Leaf Main.Impl.Merge

set_option linter.unusedSimpArgs false

theorem handle_length (p : Prices) (a : Input) : (p.handle a).length = 6 := rfl

theorem regs_subset (w : Window) : Finset.range 258 ⊆ footprint w := Finset.subset_union_left

theorem packet_cell {w : Window} {i : ℕ} (lo : w.ptr ≤ i) (hi : i < w.hi) :
    i ∈ footprint w :=
  Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨lo, hi⟩)

theorem addr_word {w : Window} {i : ℕ} (h : i ≤ w.hi) :
    bits (i : ℤ) ≤ (w.env 0).width := Main.Impl.Merge.Rank.address_word w h

theorem value_word {w : Window} {i : ℕ} (h : i ≤ (w.env 0).width) :
    bits (i : ℤ) ≤ (w.env 0).width := (Nat.size_le.mpr Nat.lt_two_pow_self).trans h

private theorem room_global {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) : w.hi ≤ (p.window a).hi :=
  hi.trans (Image.windowBounds p a).1

private theorem head_path {W w : Window} {m : Memory} {len rewind : ℕ}
    (ptr : m 0 = w.ptr) (header : m w.ptr = len)
    (lo : rewind ≤ len) (hi : w.ptr+len+1 ≤ W.hi) :
    let ops := finishHead rewind
    let u := evalBlock ops m
    Steps W (block ops) m u 8 ∧ SameOutside (Finset.range 258) m u ∧
      Copy.Cursor u (w.ptr+len+1-rewind) (w.ptr+1) 6 ∧ u 13 = 1 := by
  have above := w.above
  have nr13 : w.ptr ≠ 13 := by omega
  have ar (i : ℕ) (h : i ≤ W.hi) := addr_word (w := W) h
  have ptrwidth : addressBits w.ptr ≤ (W.env 0).width := ar w.ptr (by omega)
  have move : (w.ptr : ℤ)+(len : ℤ)+1-rewind = (w.ptr+len+1-rewind : ℕ) := by omega
  have add : (w.ptr : ℤ)+(len : ℤ)+1 = (w.ptr+len+1 : ℕ) := by omega
  have dst : (w.ptr : ℤ)+1 = (w.ptr+1 : ℕ) := by omega
  have wp := ar w.ptr (by omega)
  have wl := ar len (by omega)
  have wr := ar rewind (by omega)
  have wl' : addressBits len ≤ (W.env 0).width := wl
  have wr' : addressBits rewind ≤ (W.env 0).width := wr
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := ar 1 (by omega)
  have w6 : bits (6 : ℤ) ≤ (W.env 0).width := ar 6 (by omega)
  have wa : bits ((w.ptr : ℤ)+(len : ℤ)) ≤ (W.env 0).width := by
    exact_mod_cast ar (w.ptr+len) (by omega)
  have wb : bits ((w.ptr : ℤ)+(len : ℤ)+1) ≤ (W.env 0).width := by rw [add]; exact ar _ hi
  have safe : safeBlock W (finishHead rewind) m := by
    simp [finishHead,parentEnd,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ptr,header,wp,wl,wr,w1,w6,wa,wb,ptrwidth,nr13,wl',wr'] <;> omega
  have write : writesIn (Finset.range 258) (finishHead rewind) m := by
    simp only [finishHead,parentEnd,List.cons_append,List.nil_append,writesIn,Named.Op.lower,bank,
      Op.writeAddress,Finset.mem_range]
    decide
  refine ⟨Steps.block _ safe,evalBlock_frame write,⟨?_,?_,?_⟩,?_⟩ <;>
    simp [finishHead,parentEnd,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      ptr,header,nr13] <;> omega

private theorem tail_path {W w : Window} {m : Memory}
    (pkBase : m 0 = w.ptr) (br : m 1 = 257) (one : m 13 = 1)
    (hi : w.hi ≤ W.hi) (room : w.ptr+7 ≤ w.hi) :
    let u := evalBlock finishTail m
    Steps W (block finishTail) m u 5 ∧
      SameOutside (footprint w) m u ∧
      u w.ptr = 6 ∧ u 257 = (w.ptr+7 : ℕ) := by
  have above := w.above
  have wp := addr_word (w := W) (show w.ptr ≤ W.hi by omega)
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := addr_word (w := W) (show 1 ≤ W.hi by omega)
  have w6 : bits (6 : ℤ) ≤ (W.env 0).width := addr_word (w := W) (show 6 ≤ W.hi by omega)
  have wb : bits (257 : ℤ) ≤ (W.env 0).width := addr_word (w := W) (show 257 ≤ W.hi by omega)
  have a6 : (w.ptr : ℤ)+6 = (w.ptr+6 : ℕ) := by omega
  have a7 : (w.ptr : ℤ)+6+1 = (w.ptr+7 : ℕ) := by omega
  have w6' := addr_word (w := W) (show w.ptr+6 ≤ W.hi by omega)
  have w7' := addr_word (w := W) (show w.ptr+7 ≤ W.hi by omega)
  have wd6 : bits ((w.ptr : ℤ)+6) ≤ (W.env 0).width := by rw [a6]; exact w6'
  have wd7 : bits ((w.ptr : ℤ)+6+1) ≤ (W.env 0).width := by rw [a7]; exact w7'
  have nr0 : 0 ≠ w.ptr := by omega
  have nr1 : 1 ≠ w.ptr := by omega
  have nr13 : 13 ≠ w.ptr := by omega
  have nr24 : w.ptr ≠ 24 := by omega
  have nr257 : w.ptr ≠ 257 := by omega
  have wp' : addressBits w.ptr ≤ (W.env 0).width := wp
  have safe : safeBlock W finishTail m := by
    simp [finishTail,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,pkBase,br,one,nr0,nr1,nr13,nr24,nr257,wp,wp',w1,w6,wb,w6',w7',wd6,wd7] <;> omega
  have write : writesIn (footprint w) finishTail m := by
    simp [finishTail,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,pkBase,br,
      Finsupp.update_apply,footprint,Finset.mem_Ico] <;> omega
  refine ⟨Steps.block _ safe, evalBlock_frame write, ?_, ?_⟩ <;>
    simp [finishTail,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,pkBase,
      br,one,nr0,nr1,nr13,nr24,nr257] <;> omega

/-- Publication works from either an input suffix or a saved descriptor.
The machine top stays at the caller's local high endpoint. -/
theorem returnHandle_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    {parent : List ℤ} {rewind : ℕ} (hi : w.hi ≤ (rootWindow a).hi)
    (base : m 0 = w.ptr) (br : m 1 = 257) (top : m 2 = w.hi) (head : m w.ptr = parent.length)
    (le : rewind ≤ parent.length) (hRewind : rewind ≤ 6) (room : w.ptr+7 ≤ w.hi)
    (srcRoom : w.ptr+parent.length+1-rewind+6 ≤ w.hi)
    (stored : Copy.Stored m (w.ptr+parent.length+1-rewind) (p.handle a)) :
    ∃ u, Steps (p.window a) (returnHandle rewind) m u 65 ∧
      SameOutside (footprint w) m u ∧ PacketData w (p.handle a) u := by
  let W := p.window a
  have high : w.hi ≤ W.hi := room_global hi
  have above := w.above
  obtain ⟨begin,fr,cur,one⟩ := head_path (W := W) base head le (by omega)
  let t := evalBlock (finishHead rewind) m
  have fr' : SameOutside (footprint w) m t := fr.mono (regs_subset w)
  have stored' : Copy.Stored t (w.ptr+parent.length+1-rewind) (p.handle a) := by
    intro i h
    rw [fr _ (by simp; omega),stored i h]
  obtain ⟨v,copy,cf,wrote⟩ := Copy.path (w := W) (xs := p.handle a) (by omega) (by omega)
    (by rw [handle_length]; omega) (by rw [handle_length]; omega) (Or.inl (by omega)) cur
    stored' (fun _ hz => p.handle_bits_zero a hz)
  have cf' : SameOutside (footprint w) t v := cf.mono <|
    Copy.writes_subset (by omega) (by rw [handle_length]; exact room)
  let b (i : ℕ) (hr : i ∉ Copy.bankWrites) (hb : i ≤ w.ptr) :=
    cf i (Copy.reg_outside hr (by omega))
  have keep0 : v 0 = w.ptr := (b 0 (by decide) (by omega)).trans (by
    simp [t,finishHead,parentEnd,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base])
  have keep1 : v 1 = 257 := (b 1 (by decide) (by omega)).trans (by
    simp [t,finishHead,parentEnd,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,br])
  have keep2 : v 2 = w.hi := (b 2 (by decide) (by omega)).trans (by
    simp [t,finishHead,parentEnd,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,top])
  have keep13 : v 13 = 1 := (b 13 (by decide) (by omega)).trans one
  obtain ⟨tail,tf,newHead,newBreak⟩ := tail_path keep0 keep1 keep13 high room
  let u := evalBlock finishTail v
  have nr1 : 1 ≠ w.ptr := by omega
  have keepTail (i : ℕ) (h : i = 0 ∨ i = 1 ∨ i = 2 ∨ w.ptr < i) : u i = v i := by
    have diff : i ≠ w.ptr := by omega
    by_cases small : i ≤ 2
    · rcases h with rfl | rfl | rfl | impossible
      all_goals simp [u,finishTail,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        keep0,keep1,diff,(by omega),nr1,(by omega)] <;> omega
    · have h21 : i ≠ 21 := by omega
      have h24 : i ≠ 24 := by omega
      have h257 : i ≠ 257 := by omega
      simp [u,finishTail,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        keep0,keep1,diff,(by omega),nr1,(by omega),h21,h24,h257]
  have path : Steps W (returnHandle rewind) m u 65 := by
    rw [handle_length] at copy
    exact begin.seq (copy.seq tail)
  refine ⟨u,path,fr'.trans (cf'.trans tf),⟨(keepTail 0 (by simp)).trans keep0,
    (keepTail 1 (by simp)).trans keep1,(keepTail 2 (by simp)).trans keep2,?_,?_,newHead,?_⟩⟩
  · simpa only [handle_length,show w.ptr+6+1 = w.ptr+7 by omega] using newBreak
  · simpa only [handle_length,show w.ptr+6+1 = w.ptr+7 by omega] using room
  · intro i hi
    rw [keepTail _ (Or.inr (Or.inr (Or.inr (by omega))))]
    exact wrote i hi

end LinftySVP.Layered.Enumeration.Impl.Amplify
