import LinftySVP.Layered.Enumeration.Impl.Collect.Delivery

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical

theorem incumbentSetup {W : Window} {m : Memory} {a : Input} {atX atBest : ℕ}
    (pos : 257 < atBest) (high : atX ≤ W.hi) (offset : atX = atBest+2*a.n)
    (prop : m 116 = atX) (n : m 114 = (2*a.n : ℕ)) (zero : m 5 = 0) :
    Path W ({117,125}:Finset ℕ) (block updateSetup) m 2
      (fun u => u 117 = atBest ∧ u 125 = atBest) := by
  apply Path.block (paid := by decide)
  · collect_eval [updateSetup,prop,n,zero,addressWord W (by omega),Nat.zero_le _,(by omega)]
  · collect_eval [updateSetup,prop,n,zero]
  · collect_eval [updateSetup,prop,n,zero,(by omega)]

def AcceptTailSteps : Prop :=
  ∀ (s : Image), ResourceBounds s.prices s.base →
    ∀ (a : Input) (w : Window) (j : Journal a.n) (b : Candidate a.B) (x : Vec a.n) (m : Memory),
      let p := s.prices
      let parent := updatePayload p a b x
      let best := w.ptr+2+(wordsB a.B).length
      available p s.base.image.reduction a w (.update j b x) →
      sized w a 5 parent → holds (journalRep p a j) m →
      CoordinateResult p a w b x m → ParentRegisters p a w parent m →
      m 117 = best → m 125 = best →
      Path (p.window a) (candidateCells p a w)
        (.seq (.ifPos 3 acceptCandidate .skip) publishBest) m (acceptFee a-20)
        (fun u => PacketData w (updateReply p a b x) u ∧
          Stored u (p.logBase a) (Small.journalWords a (j.push a.B x)))

private theorem coordinate_kept {p : Prices} {a : Input} {w : Window} {b : Candidate a.B}
    {x : Vec a.n} {m u : Memory} {D : Finset ℕ}
    (r : CoordinateResult p a w b x m) (same : SameOutside D m u)
    (left : ∀ i ∈ D, i < 257 ∧ i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 118) :
    CoordinateResult p a w b x u := by
  have above := w.above
  have outside (i : ℕ) (small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 118 ∨ 257 ≤ i) :
      i ∉ D := fun h => by have e := left i h; omega
  exact ⟨packet_stable r.parent same (fun _ h => outside _ (by omega)),
    (same _ (outside 3 (by omega))).trans r.flag,
    (same _ (outside 118 (by omega))).trans r.coordinates,
    fun accepted => stored_stable (r.words accepted) same (fun _ _ => outside _ (by unfold payloadEnd; omega))⟩

theorem acceptCoreOfTail (tail : AcceptTailSteps) : AcceptCore := by
  intro s R a w j b x m ok fit old data
  let p := s.prices
  let parent := updatePayload p a b x
  let atBest := w.ptr+2+(wordsB a.B).length
  let atX := atBest+2*a.n
  have wp := w.above
  have fit0 : w.ptr+parent.length+1 ≤ w.hi := data.parent.room
  have high := globalHi p a ok.1
  have plen : parent.length = 8+2*(a.n*a.n)+4*a.n := updatePayload_length ..
  have bLen := basisLength a.B
  have split : parent = (updateBefore a b ++ wordsV x) ++ p.handle a := updatePayload_eq ..
  have pk' : PacketData w ((updateBefore a b ++ wordsV x) ++ p.handle a) m := split ▸ (data.parent : PacketData w parent m)
  obtain ⟨t,k,layout,paid,ft,packet,regs⟩ := parentLayout_path (updateBefore a b) x ok.1 pk'
  rw [← split] at packet regs
  have loc : payloadEnd w parent-6-2*a.n = atX := by unfold payloadEnd atX atBest; omega
  obtain ⟨u,e,setup,paid',fu,oldAt,chosen⟩ := incumbentSetup (W := p.window a)
    (by dsimp [atBest]; omega) (by dsimp [atX,atBest]; omega) rfl
    (regs.vectorAt.trans (congrArg Int.ofNat loc)) regs.vecLen regs.zero
  have ud := coordinate_kept (coordinate_kept data ft (by intro i hi; simp [parentRegisters] at hi; omega))
    fu (by intro i hi; simp at hi; omega)
  have ur : ParentRegisters p a w parent u := regs.keep fun i hi => fu i (by simp; omega)
  have lo : 257 < p.logBase a := by unfold Prices.logBase cap; omega
  have rebase : SameOutside (Finset.range 258) m u := (ft.mono (by decide)).trans (fu.mono (by decide))
  have jrep : holds (journalRep p a j) u := by
    obtain ⟨d,rep⟩ := old
    refine ⟨d,?_⟩
    convert rep using 1
    funext i
    by_cases hi : i ∈ d
    · have il := Finset.mem_Ico.mp ((Small.journal_domain rep i).mp (by simp [Heap.slice,hi]))
      simp [Heap.slice,hi,rebase i (by simp; dsimp [p] at lo; omega)]
    · simp [Heap.slice,hi]
  obtain ⟨v,f,run,paid'',fv,out⟩ := tail s R a w j b x u ok fit jrep ud ur oldAt chosen
  exact ⟨v,k+(e+f),layout.seq (setup.seq run),by unfold acceptFee at *; omega,
    (rebase.mono ((bankSubset w).trans Finset.subset_union_left)).trans fv,out⟩

/-- Exact remaining write paths after processing the candidate and call headers. -/
structure RemainingWrites : Prop where
  seedRecord : SeedJournalSteps
  prepareCopy : PrepareCopySteps
  acceptTail : AcceptTailSteps

def collectExportOfWrites (remaining : RemainingWrites) : CollectExport :=
  collectExportOfTransactions
    ⟨remaining.seedRecord,remaining.prepareCopy,acceptCoreOfTail remaining.acceptTail⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
