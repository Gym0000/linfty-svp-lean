import LinftySVP.Layered.Impl.ReduceBasis.TopFillHistory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known reg field basis)
open private matching asCaller from LinftySVP.Layered.Impl.ReduceBasis.TopChildRules

theorem fillChildValuesNat {m d} (B : Mat m d) (cp : ℕ) :
    (fun i => ((childValues cp (shortArgs B) .shortVia i).toNat:ℤ))=childValues cp (shortArgs B) .shortVia := by
  funext i
  unfold childValues
  split <;> simp

theorem fillChildValueBounds (w : Window) {m d} (B : Mat m d) (cp : ℕ) (hd : 64≤d)
    (cap : (childAddrs cp m d (SlidePort.Entry.shortVia.slots (shortArgs B))).scratch+
      ((m+m+1)*d)+m+d+SlidePort.Entry.shortVia.slots (shortArgs B)+1≤w.hi) :
    ∀ f∈frameFields, (childValues cp (shortArgs B) .shortVia f.2).toNat<w.hi := by
  let N := SlidePort.Entry.shortVia.slots (shortArgs B)
  have rank : SlidePort.Entry.shortVia.maxRank (shortArgs B)=d := max_eq_left (C5.block_range hd).2.2
  have kd := (C5.block_range hd).2.2
  have slots : SlidePort.scratchBase cp (shortArgs B) .shortVia=(childAddrs cp m d N).scratch :=
    (congrArg ChildAddrs.scratch (canonicalAddrs cp (shortArgs B) .shortVia rank)).symm
  intro f hf
  simp only [frameFields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [childValues,SlideCalls.rows,suffixRank,childBasis,childChange,
    childCoeff,blockLen,SlideCalls.zeroSlot,childOut,childScratch,childDesc,childData,Int.toNat_natCast,
    SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,
    SlidePort.basisBase,SlideCalls.frameWords,squareRoom d,slots]
  all_goals dsimp only [childAddrs,N,shortArgs] at cap slots ⊢; omega

theorem fillShortSlicesP (w : Window) {m d} (B : Mat m d) (fp cp top : ℕ) (b : Budget)
    (code : Text) (hd : 64≤d) (hf : 257<fp) (sep : fp+96≤cp)
    (cap : (childAddrs cp m d (SlidePort.Entry.shortVia.slots (shortArgs B))).scratch+
      ((m+m+1)*d)+m+d+SlidePort.Entry.shortVia.slots (shortArgs B)+1≤w.hi)
    (fits : b.fits w) (child : SlideOracleV2.ShortPath code cp (shortArgs B) (selectCoeff B) top b) :
    PRule w (childCall (MV.ChildText.short code)) (Marshal.callArea cp top)
      (childInputs fp cp (shortArgs B) .shortVia)
      [reg 3 fp,SlideMemory.coeff (SlidePort.outputBase cp m d) (selectCoeff B).out]
      (96+((selectCoeff B).work+1)) := by
  let v := fun i => (childValues cp (shortArgs B) .shortVia i).toNat
  have cast : (fun i => (v i:ℤ))=childValues cp (shortArgs B) .shortVia := fillChildValuesNat B cp
  have endC : cp+96≤w.hi := by dsimp only [childAddrs] at cap; omega
  have same : Marshal.Matches cp (shortArgs B) .shortVia (fun i => (v i:ℤ)) := by
    rw [cast]; exact matching cp (shortArgs B) .shortVia ⟨rfl,rfl,rfl,rfl⟩
  apply (fillShortChildCallP w (shortArgs B) fp cp top b v code (selectCoeff B) hf sep endC
    (fillChildValueBounds w B cp hd cap) same fits child).weaken
  · intro u h
    rw [cast]
    exact asCaller fp cp (shortArgs B) .shortVia u h (by simp)
  · intro u z _ _ h
    exact ⟨(SlideMemory.scalar_holds ..).mpr h.1,h.2,trivial⟩
  · exact fun _ h => h
  · exact le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
