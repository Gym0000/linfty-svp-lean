import LinftySVP.Layered.Enumeration.Impl.Amplify.UpdateHead

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf
open Main.Impl.Calls (owned_keep)

def UpdateStage (p : Prices) (a : Input) (w : Window) (F : HProp)
    (left : ℕ) (j : Journal a.n) (m : Memory) : Prop :=
  let c := roundChild p a w
  holds (staged w c ((localPre c a 2 (updatePayload p a) ∗ journalRep p a j) ∗
    Image.callFrame w c (payload p a) [(left : ℤ)]) ∗ F) m

theorem updateRoom {p : Prices} {a : Input} {w : Window}
    (h : sized w a (treeDepth a.n+26) (payload p a)) :
    sized (roundChild p a w) a 2 (updatePayload p a) := by
  have child := round_fits h
  have extra : 7 ≤ (payload p a).length := by
    have l := Main.Impl.Amplify.len_ge a
    change 1+2*(a.n*a.n)+2*a.n ≤ (seeded a).length at l
    simp only [payload,List.length_append,handle_length]
    omega
  have p := child.1
  have b := Nat.mul_le_mul_right (page a.n a.S) (show 2 ≤ treeDepth a.n+20 by omega)
  refine ⟨?_,child.2⟩
  change (roundChild _ a w).ptr+7+1+2*page a.n a.S ≤ w.hi
  change (roundChild _ a w).ptr+(payload _ a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi at p
  omega

theorem prepare_update {p : Prices} {a : Input} {w : Window} {F : HProp}
    {left : ℕ} {j : Journal a.n} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi)
    (size : sized (roundChild p a w) a 2 (updatePayload p a))
    (h : JournalEntry p a w F left j m) :
    ∃ u, Steps (p.window a) prepareUpdate m u 72 ∧ UpdateStage p a w F left j u := by
  let W := p.window a
  let xs := payload p a
  let c := roundChild p a w
  let d := w.ptr+xs.length+1
  let src := d-6
  let J := journalRep p a j
  let saved : List ℤ := [(left : ℤ)]
  have ret := h.returned
  have wlo := w.above
  have clo := c.above
  have geom : c.ptr = d+2 := rfl
  have global : w.hi ≤ W.hi := hi.trans (Image.windowBounds p a).1
  have room : c.ptr+8 ≤ w.hi := size.1.trans' (Nat.le_add_right ..)
  have len : xs.length = (seeded a).length+6 := by simp [xs,payload,handle_length]
  have ptr : src = w.ptr+1+(seeded a).length := by dsimp only [src,d]; omega
  have hd : m w.ptr = xs.length := Main.Impl.Terminal.Packet.head ret.parentData
  obtain ⟨safe,fh,args,cur,mode,link⟩ := update_head hi ret.base ret.brkReg ret.top hd room
  let t := evalBlock prepareUpdateHead m
  have writeScope : updateWrites c.ptr ⊆ footprint w := by
    intro i hi
    rcases Finset.mem_union.mp hi with hr | hu
    · exact regs_subset _ hr
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact packet_cell (by dsimp [d] at geom; omega) (by omega)
  have kept (i : ℕ) (low : 257 < i) (bound : i < c.ptr-1) : t i = m i :=
    fh i (by
      change i ∉ updateWrites c.ptr
      simp only [updateWrites,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]; omega)
  have suffix := Main.Impl.Terminal.Packet.right (xs := seeded a) (stored_tail ret.parentData)
  have data : Copy.Stored t src (p.handle a) := by
    intro i hi
    have il : i < 6 := hi
    exact (kept (src+i) (by omega) (by dsimp [src]; omega)).trans (ptr.symm ▸ suffix i hi)
  have roomS : src+(p.handle a).length ≤ W.hi := by rw [handle_length]; dsimp [src]; omega
  have roomD : c.ptr+2+(p.handle a).length ≤ W.hi := by rw [handle_length]; omega
  have dis : src+(p.handle a).length ≤ c.ptr+2 := by rw [handle_length]; dsimp [src]; omega
  obtain ⟨t',cpy,fc,arr⟩ := Copy.path (w := W) (by omega : 257 < src)
    (by omega : 257 < c.ptr+2) roomS roomD (Or.inr dis) cur data (fun _ hz => p.handle_bits_zero a hz)
  have cKeep (i : ℕ) (notreg : i ∉ Copy.bankWrites) (lt : i < c.ptr+2) : t' i = t i :=
    fc i (Copy.reg_outside notreg lt)
  have low (i : ℕ) (h : i ≤ 13 ∨ i = 21) : i < c.ptr+2 := by omega
  have args' : HeaderArgs w c (updatePayload p a) t' :=
    ⟨(cKeep 0 (by decide) (low _ (by decide))).trans args.base,
      (cKeep 1 (by decide) (low _ (by decide))).trans args.brk,
      (cKeep 2 (by decide) (low _ (by decide))).trans args.top,
      (cKeep 7 (by decide) (low _ (by decide))).trans args.ptr,
      (cKeep 8 (by decide) (low _ (by decide))).trans args.zero,
      (cKeep 13 (by decide) (low _ (by decide))).trans args.one,
      (cKeep 21 (by decide) (low _ (by decide))).trans args.length⟩
  have arr' : Copy.Stored t' (c.ptr+1) (updatePayload p a) := by
    change Copy.Stored t' (c.ptr+1) (2 :: p.handle a)
    apply stored_cons
    · exact (cKeep _ (by simp [Copy.bankWrites]; omega) (by omega)).trans mode
    · simpa only [List.nil_append,show c.ptr+1+1 = c.ptr+2 by omega] using arr
  obtain ⟨tail,ft,b,cp,z,pk⟩ := fill_header (w := w) (c := c) (xs := updatePayload p a)
    (by dsimp [d] at geom; omega) rfl global room args' arr'
  let u := evalBlock childHeader t'
  have frame : SameOutside (footprint w) m u := (fh.mono writeScope).trans <|
    (fc.mono (Copy.writes_subset (by dsimp [d] at geom; omega) room)).trans
      (ft.mono (header_writes (xs := updatePayload p a) (by dsimp [d] at geom; omega) rfl room))
  have owned := owned_keep ret.owned frame
  rw [← sep_assoc] at owned
  have before (i : ℕ) (lo : 257 < i) (hi : i < c.ptr) : u i = t i := by
    apply (ft i (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans
    exact cKeep i (by simp [Copy.bankWrites]; omega) (by omega)
  have parent : Copy.Stored u w.ptr ((xs.length : ℤ)::xs) := by
    intro i hi
    have il : i < xs.length+1 := hi
    have low' : 257 < w.ptr+i := by omega
    have hb : w.ptr+i < c.ptr-1 := by dsimp [d] at geom; omega
    exact (before _ low' (by omega)).trans ((kept _ low' hb).trans (ret.parentData i hi))
  have spill : Copy.Stored u d saved := by
    intro i hi
    have iz : i = 0 := by simpa [saved] using hi
    subst i
    have dl : 257 < d+0 := by dsimp [d]; omega
    exact (before _ dl (by omega)).trans ((kept _ dl (by omega)).trans (ret.spillData 0 hi))
  have back : u (c.ptr-1) = w.ptr := (before (c.ptr-1) (by dsimp [d] at geom; omega) (by omega)).trans link
  have cpy' : Steps W Copy.code t t' 52 := by simpa only [handle_length] using cpy
  exact ⟨u,(Steps.block _ safe).seq (cpy'.seq tail),stage_owned owned b cp z parent spill back pk size⟩

end LinftySVP.Layered.Enumeration.Impl.Amplify
