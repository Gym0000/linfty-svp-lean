import LinftySVP.Layered.Impl.ReduceBasis.SlideDenominatorFeeV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost LLLBits
open private LLLBits.prepared LLLBits.startPath from LinftySVP.Layered.Impl.ReduceBasis.LLLBitLength

theorem bitsPaid {K} (l : Layout K) (h : Headers) (a : Grid K) (src dst : Port) (z : ℤ)
    (hz : h src=some z) :
    Within (LLLBits.code src dst) (l.store h a) (l.store (Function.update h dst (some (bits z : ℤ))) a) (13+5*(bits z)) := by
  let s := l.store h a
  let n := z.natAbs
  have pub := l.publicStore h a
  let loop : Path bitCount (LLLBits.prepared s n) (Put s 72 (bits z)) := by
    refine ⟨⟨5*n.size+3,257,max 2 (max n.size n.size.size)⟩,∅,?_⟩
    intro w m fit rep
    obtain ⟨cap,wide⟩ := fit
    change max 2 (max n.size n.size.size)≤_ at wide
    obtain ⟨u,st,fr,_,val⟩ := bitCount_run (w := w) n 0 (rep _ _ (by simp [LLLBits.prepared,Put]))
      (rep _ _ (by simp [LLLBits.prepared,Put])) (rep _ _ (by simp [LLLBits.prepared,Put])) (rep _ _ (by simp [LLLBits.prepared,Put]))
      cap (by change 2≤_; omega) (by change n.size≤_; omega) (by change (0+n.size).size≤_; simp; omega)
    have ff := fr.mono (show bitWrites⊆temps by decide)
    have hs : Represents s m := by
      intro i x h
      by_cases hot : i∈temps
      · have clean : s i=none := pub i hot
        rw [clean] at h; contradiction
      · have notEq (j : ℕ) (jhot : j∈temps) : i≠j := fun e => hot (e ▸ jhot)
        exact rep _ _ (by simp [LLLBits.prepared,Put,notEq 70 (by decide),notEq 71 (by decide),notEq 72 (by decide),
          notEq 73 (by decide),notEq 74 (by decide),h])
    refine ⟨u,_,st,le_rfl,by simpa using ff,?_⟩
    intro i x h; by_cases eq : i=72
    · subst i; simp [Put] at h; rw [← h]; change u 72=(n.size : ℤ); simpa using val
    · exact (represents_frame pub hs ff) i x (by simpa [Put,eq] using h)
  have sub := Included.add (s := s) (i := 72) (bits z : ℤ) (pub 72 (by decide))
  let ret := returnWord l h a sub 72 dst (bits z) (by simp [Put]) (by decide)
  have init := Within.ofStraight (LLLBits.startPath l h a src z hz)
    (show SlideStraightCost.price (LLLBits.start src)=some 8 from rfl)
  have last := Within.ofStraight (Nonempty.intro ret) (show SlideStraightCost.price (block (moveTo 72 dst))=some 2 from rfl)
  have body : Within bitCount (LLLBits.prepared s n) (Put s 72 (bits z)) (5*n.size+3) := ⟨loop,le_rfl⟩
  rw [show 13+5*(bits z) = 8+(5*n.size+3+2) by change 13+5*n.size=8+(5*n.size+3+2); omega]
  exact init.seq (body.seq last)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
