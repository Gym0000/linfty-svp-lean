import LinftySVP.Layered.Impl.Terminal.PreparedCost

/-! A charged prefix inside the unchanged terminalReport text. Both phase
branches are fetched from the placed program; its next instruction belongs
to labelRecords at the returned program counter. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Kit Model
open private gate gateRegs from LinftySVP.Layered.Impl.Terminal.DirectoryOpening

private def groupArm : Text := Machine.seqs [block (Machine.loadSlot 122 Machine.Slot.light), .ifPos 122 .skip Machine.buildBuckets]

private theorem live_inputs {a : Input} {w : Window} {r : Reduction} {d : GridData a.n} {z xs ys b m}
    (paid : Termination.AfterFirst a w d z xs ys b m) (dom : (Request.terminal (a := a) d z xs ys b).domain r)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload) :
    let s := Frame.spill (.terminal (a := a) d z xs ys b) w
    let u := evalBlock Report.testOps m
    Steps w (block Report.testOps) m u 11 ∧ SameOutside gateRegs m u ∧ u 120=0 ∧ u 121= -1 ∧
      Page a w d z xs ys b u ∧ Bootstrap.Restored s u := by
  intro s u
  have pg := page_after_first paid r dom
  obtain ⟨before,ready,ret,_,_⟩ := paid
  let p := Request.terminal (a := a) d z xs ys b
  have caps := p.listsFit_of_domain r dom
  have ws := Machine.workspace_room a caps.1 caps.2
  have fixed : 44+1 ≤ page a.n a.S := by unfold Machine.used Machine.fixedSlots at ws; omega
  have wr : s+8*page a.n a.S ≤ w.hi := size.1
  have ptr : (childWindow p w (Site.spill p)).ptr=s+page a.n a.S := by simp [s,p,Frame.spill,childWindow,Window.atOffset,Site.spill]
  have phase : m (s+4)=0 := (ret.saved _ (by change s ≤ s+4; omega)
    (by change s+4 < (childWindow p w (Site.spill p)).ptr-1; rw [ptr]; omega) (by change s+4 ≠ s+3; omega)).trans
      (ready.arena ⟨(4,240),0⟩ (by simp [Layout.areaBindings]))
  obtain ⟨path,f,rest,zero,minus⟩ := gate ret.parent (Packet.head ret.input) phase (by change s+4 < _; omega)
  have above := w.above
  have low : 257 < s := by dsimp [s,Frame.spill]; omega
  have keep (i : ℕ) (hi : 256 < i) : u i=m i := f i (by simp [gateRegs]; omega)
  exact ⟨path,f,zero,minus,⟨(f 0 (by decide)).trans pg.base,fun i hi => (keep _ (by omega)).trans (pg.packet i hi),
    fun e he => (keep _ (by change 256 < s+_; omega)).trans (pg.wire e he),
    fun e he => (keep _ (by change 256 < s+_; omega)).trans (pg.arena e he)⟩,rest⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory
