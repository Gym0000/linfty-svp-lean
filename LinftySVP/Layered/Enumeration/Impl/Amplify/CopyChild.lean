import LinftySVP.Layered.Enumeration.Impl.Amplify.Pack

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit
open Main.Impl.Leaf

theorem copy_child {W w c : Window} {xs : List ℤ} {m : Memory} {src : ℕ}
    (hi : w.hi ≤ W.hi) (top : c.hi = w.hi) (lo : w.ptr ≤ c.ptr)
    (fit : c.ptr+xs.length+1 ≤ c.hi) (above : 257 < src) (room : src+xs.length ≤ W.hi)
    (safe : src+xs.length ≤ c.ptr+1)
    (cursor : Copy.Cursor m src (c.ptr+1) xs.length) (args : HeaderArgs w c xs m)
    (data : Copy.Stored m src xs) (width : ∀ z ∈ xs, bits z ≤ (W.env 0).width) :
    ∃ u, Steps W (.seq Copy.code (block childHeader)) m u (8*xs.length+8) ∧
      SameOutside (footprint w) m u ∧ u 0 = w.ptr ∧ u 7 = c.ptr ∧ u 8 = 0 ∧
      PacketData c xs (u.update 0 c.ptr) ∧
      (∀ i, 257 < i → i < c.ptr → u i = m i) := by
  have localRoom : c.ptr+1+xs.length ≤ w.hi := by omega
  obtain ⟨t,copy,fc,payload⟩ := Copy.path above (by omega) room (localRoom.trans hi) (Or.inr safe)
    cursor data width
  have use (i : ℕ) (hr : i ∉ Copy.bankWrites) (hl : i ≤ 13 ∨ i = 21) : t i = m i :=
    fc i (Copy.reg_outside hr (by omega))
  have inArgs : HeaderArgs w c xs t :=
    ⟨(use 0 (by decide) (by decide)).trans args.base,(use 1 (by decide) (by decide)).trans args.brk,
      (use 2 (by decide) (by decide)).trans args.top,(use 7 (by decide) (by decide)).trans args.ptr,
      (use 8 (by decide) (by decide)).trans args.zero,(use 13 (by decide) (by decide)).trans args.one,
      (use 21 (by decide) (by decide)).trans args.length⟩
  obtain ⟨finish,ff,base,ptr,z,pk⟩ := fill_header lo top hi fit inArgs payload
  have fr := (fc.mono (Copy.writes_subset (by omega) localRoom)).trans (ff.mono (header_writes lo top fit))
  refine ⟨_,copy.seq finish,fr,base,ptr,z,pk,?_⟩
  intro i il ih
  exact (ff i (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans
    (fc i (by simp [Copy.writes,Copy.bankWrites,Finset.mem_Ico]; omega))

theorem packet_width (p : Prices) (a : Input) :
    ∀ z ∈ seeded a ++ p.handle a, bits z ≤ ((p.window a).env 0).width := by
  intro z h
  rcases List.mem_append.mp h with h | h
  · have hfit := (Image.windowBounds p a).2
    exact (seeded_bits a h).trans (payload_fits_word a |>.trans (hfit.trans
      (show (p.window a).width ≤ (p.window a).width + addressBits (max (p.window a).hi 0) + 2 by omega)))
  · exact p.handle_bits_zero a h

end LinftySVP.Layered.Enumeration.Impl.Amplify
