import LinftySVP.Layered.Enumeration.Impl.Dispatch.SmallCall
import LinftySVP.Layered.Enumeration.Impl.Dispatch.LayoutValues
import LinftySVP.Layered.Impl.Prime.Join

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Merge Main.Impl.Basic

set_option maxRecDepth 4096

def seedPacketText : Text :=
  .seq (block (layoutValues ++ saveHandle ++ stageSeed))
    (.seq Main.Impl.Leaf.Copy.code (block Amplify.childHeader))

/-- The remaining two physical preparation proofs. The seed-path field starts
after the matrix scan and the three powers. It includes the installed layout
arithmetic, the actual memory stores for the spill and child, and the frame. -/
structure Preparation : Prop where
  seedPacket : ∀ (p : Prices) (a : Input) (F : HProp) (m : Memory),
    holds ((ready a (rootWindow a) ∗ virgin p a) ∗ F) m →
    PowerResult p a m →
    ∃ u k, Steps (p.window a) seedPacketText m u k ∧
      k ≤ 8*(seeded a).length+200 ∧ SeedStage p a F u
  smallPacket : ∀ (p : Prices) (a : Input), a.n < 2 → ∀ (F : HProp) (m : Memory),
    SeededState p a (rootWindow a) F m →
    ∃ u k, Steps (p.window a) prepareSmall m u k ∧ k ≤ solverGlue a - 65 ∧ SmallStage p a F u

private def seedPrefixText (L : Layout) : Text :=
  .seq (block seedHead) (.seq Machine.inputSizeCode (.seq (block (setupPowers L))
    (.seq (Machine.power 49 46 47) (.seq (Machine.power 52 46 50) (Machine.power 53 15 40)))))

private theorem seed_prefix (p : Prices) (a : Input) {m : Memory}
    (pk : PacketData (rootWindow a) (seeded a) m) :
    ∃ u k, Steps (p.window a) (seedPrefixText p.layout) m u k ∧
      k ≤ 34*a.S+5*a.n+5*(p.coordinate.degree+p.slotPoly.degree)+51 ∧
      SameOutside layoutScratch m u ∧ PowerResult p a u := by
  obtain ⟨t,k,scan,paid,fs,h⟩ := seed_scan p a pk
  obtain ⟨setup,ft,args⟩ := powers_setup p a h
  obtain ⟨u,run,fu,res⟩ := powers_path p a args
  refine ⟨u,_,Main.Impl.Prime.Prepare.associate (scan.seq (setup.seq run)),?_,fs.trans (ft.trans fu),res⟩
  omega

private theorem seed_prepared (prep : Preparation) (p : Prices) (a : Input) (F : HProp) (m : Memory)
    (h : holds ((ready a (rootWindow a) ∗ virgin p a) ∗ F) m) :
    ∃ u k, Steps (p.window a) (prepareSeed p.layout) m u k ∧
      k ≤ seedGlue p.layout a - 5 ∧ SeedStage p a F u := by
  let w := rootWindow a
  have hp : holds (packet w (seeded a)) m :=
    holds_mono (fun _ (h : ready a w _) => h.2) (holds_left (holds_left h))
  let pk := packetData hp
  obtain ⟨t,k,run,paid,fr,args⟩ := seed_prefix p a pk
  have g (i : ℕ) (h : i ≤ 2 ∨ 257 ≤ i) : t i = m i :=
    fr i (by simp only [layoutScratch,Finset.mem_Ico]; omega)
  have pk' : PacketData w (seeded a) t :=
    ⟨(g 0 (Or.inl (by decide))).trans pk.base,(g 1 (Or.inl (by decide))).trans pk.brkReg,
      (g 2 (Or.inl (by decide))).trans pk.top,(g 257 (Or.inr le_rfl)).trans pk.brk,
      pk.room,(g w.ptr (Or.inr w.above.le)).trans pk.head,
      fun i hi => (g _ (Or.inr (by have hw := w.above; omega))).trans (pk.word i hi)⟩
  have sub : layoutScratch ⊆ footprint w := (by decide : layoutScratch ⊆ Finset.range 258).trans
    (Amplify.regs_subset w)
  have hh := h
  rw [sep_assoc] at hh
  have h' := Amplify.local_of_steps hh (fr.mono sub) pk'
  rw [← sep_assoc] at h'
  obtain ⟨u,j,tail,bill,post⟩ := prep.seedPacket p a F t h' args
  refine ⟨u,k+j,?_,?_,post⟩
  · apply Main.Impl.Prime.Prepare.place_equiv (run.seq tail)
    intro pc
    simp [seedPrefixText,seedPacketText,prepareSeed,Named.Stmt.lower,fragment_seq,Stmt.size,
      Nat.add_assoc,List.append_assoc]
  · change k+j ≤ 34*a.S+5*a.n+5*(p.coordinate.degree+p.slotPoly.degree)+8*(seeded a).length+256-5
    omega

def dispatchExportOfPreparation (prep : Preparation) : DispatchExport :=
  let stages : PrepareRemaining := ⟨seed_prepared prep,prep.smallPacket⟩
  dispatchExportOfRemaining
    { seed := fun s own _ call => seed_call stages s own call
      small := fun s own _ call => small_call stages s own call
      large := large_call }

end LinftySVP.Layered.Enumeration.Impl.Dispatch
