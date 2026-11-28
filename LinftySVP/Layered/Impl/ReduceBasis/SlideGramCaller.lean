import LinftySVP.Layered.Impl.ReduceBasis.SlideGramPlanes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def volumeArea (fp p m d : ℕ) := SlideDescriptors.bank ∪ {fp+18,fp+19,fp+48} ∪ Finset.Ico p (Gram.limit p m d)
def squaresArea (fp p dst m d : ℕ) := SlideDescriptors.bank ∪ {fp+42,fp+48} ∪ Finset.Ico p (Gram.limit p m d) ∪ Finset.Ico dst (dst+2*d)

macro "gram_caller_bounds" : tactic => `(tactic|
  (simp only [volumeArea,squaresArea,Gram.owned,copyWrites,fieldWrites,SlideFrameCopy.external,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "gram_caller_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; gram_caller_bounds)
    | (apply park_plane; intro _ _ _; gram_caller_bounds)))
macro "gram_caller_step " t:term : tactic => `(tactic|
  (apply $t; (· gram_caller_reads); (· intro _ _; gram_caller_bounds)))

theorem extent (p m d : ℕ) : p+2*(m*d) ≤ Gram.baseS p m d ∧ Gram.baseS p m d+2*d ≤ Gram.limit p m d := by
  simp [Gram.baseS,Gram.baseG,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV]; omega

theorem volumeFrame {m d} (B : Mat m d) (k fp p bp : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p bp (2*(m*d))) :
    let b := (prefixVolume (denominator B) B (d-k)).num.natAbs.size
    Rule (SlideMatrices.volume 0 1 2 5 18 19) (volumeArea fp p m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 5 k,field fp 11 p,basis bp B]
      [field fp 18 (b+1),field fp 19 b] := by
  intro b
  have bh := src.high
  have be := src.ending
  have bf := src.separated
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  obtain ⟨ns,nt⟩ := extent p m d
  apply beginRule
  gram_caller_step advance (copyPlane B fp 0 1 2 11 bp p hf bh (by omega) (by omega) (by decide) (by decide) (Or.inr be))
  gram_caller_step advance (basicRegs fp 0 1 11 m d p hf)
  gram_caller_step advance (loadField fp 5 k 230 hf)
  gram_caller_step advance (volume B p k (by omega))
  gram_caller_step advance (store fp 18 (b+1) 190 (by decide))
  gram_caller_step advance (store fp 19 b 206 (by decide))
  exact finishRule (by gram_caller_reads)

private theorem preparedSquares {m d} (B : Mat m d) (fp p : ℕ) (hf : 257<fp) (hp : 257<p) :
    Rule (seqs [SlideWorkspace.layout 0 1 11,Gram.code]) (Gram.owned p m d)
      (params fp 0 1 11 m d p++[basis p B]) [reg 166 (Gram.baseS p m d),basis (Gram.baseS p m d) (squareRow B)] := by
  let needs := params fp 0 1 11 m d p++[basis p B]
  have hdr := (SlideDescriptors.layout fp 0 1 11 m d p hf).weaken
    (P' := SlideMemory.Known needs) (fun u h => params_ok.mp ((known_append _ _ u).mp h).1) (fun _ => id)
  apply Fragment.seq (SlideCount.retain hdr (show SlideDescriptors.bank⊆Gram.owned p m d by
    intro i hi; gram_caller_bounds) ?_)
  · apply Fragment.seq (squares B p hp)
    exact SlideSwitch.skip _ _
  · intro u v h fr got
    refine ⟨got,?_⟩
    intro i
    apply (fr _ ?_).trans (((known_append _ _ u).mp h).2.1 i)
    simp [SlideDescriptors.bank,SlideMemory.basis]; omega

private theorem copySquares {m d} (B : Mat m d) (fp p dst os : ℕ)
    (hf : 257<fp) (hp : 257<p) (hd : 257<dst) (endDst : dst+2*d ≤ p) :
    Rule (SlideCopy.fromSlots 48 42 os) (SlideFrameCopy.external dst (2*d))
      [reg 3 fp,field fp 48 (d+d),field fp 42 (Gram.baseS p m d),field fp os dst,
        basis (Gram.baseS p m d) (squareRow B)] [basis dst (squareRow B)] := by
  have bounds := extent p m d
  have src : 257<Gram.baseS p m d := by omega
  let n := 2*(1*d)
  have len : d+d=n := by simp [n,two_mul]
  have eq : 2*d=n := by simp [n]
  rw [eq,len]
  apply Fragment.weaken (SlideFrameCopy.fromSlots (SlideWire.word (squareRow B)) fp (Gram.baseS p m d)
    dst 48 42 os hf src hd (Or.inl (by omega))) _ (fun _ val => ⟨val,trivial⟩)
  intro u h
  simp only [known_cons,known_nil,and_true,reg,field,scalar_holds] at h
  exact h

/-- A real GS run on the supplied candidate, followed by a read of its square
plane address and the full copy to the persistent pair vector. -/
theorem squaresFrame {m d} (B : Mat m d) (fp p bp dst bs os : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p bp (2*(m*d))) (out : Buffer fp p dst (2*d)) (bsOk : bs<40) (osOk : os<40) :
    Rule (SlideMatrices.squares 0 1 bs os) (squaresArea fp p dst m d)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs bp,field fp os dst,field fp 11 p,basis bp B]
      [basis dst (squareRow B)] := by
  obtain ⟨⟨bh,bf⟩,be⟩ := src
  obtain ⟨⟨dh,df⟩,de⟩ := out
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  change dst+2*d ≤ fp ∨ fp+96 ≤ dst at df
  obtain ⟨ns,nt⟩ := extent p m d
  apply beginRule
  gram_caller_step advance (copyPlane B fp 0 1 bs 11 bp p hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be))
  gram_caller_step advanceList (preparedSquares B fp p hf (by omega))
  gram_caller_step advance (store fp 42 (Gram.baseS p m d) 166 (by decide))
  gram_caller_step advance (addField fp 48 1 1 d d hf)
  gram_caller_step advance (copySquares B fp p dst os hf (by omega) dh de)
  exact finishRule (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideGram
