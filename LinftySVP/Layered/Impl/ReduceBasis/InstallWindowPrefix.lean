import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowSupport
import LinftySVP.Layered.Proofs.C5.WidthsExplicitLLL

/-! The real allocation, argument loads and compact completion in the
explicit install window, with arbitrary uninitialized scratch. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Known reg field)
open SlideInstall (allocations bufferStart initialFields)
open SlideFrame (Action Bin number)
open private SlideInstall.prep from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallPaid

theorem page_room_strict (n S : ℕ) : 96+54*(n+2)^2 < page n S := by
  let x := n+S+2
  have hx : 2≤x := by dsimp [x]; omega
  have sq := Nat.pow_le_pow_left (show n+2≤x by dsimp [x]; omega) 2
  have x2 : 4≤x^2 := by nlinarith
  have many := Nat.pow_le_pow_left hx 7
  have scaled := Nat.mul_le_mul_right (x^2) many
  have eq : x^7*x^2=x^9 := by ring
  have pow := Nat.pow_le_pow_right (show 0<x by omega) (by decide : 9≤2048)
  have enough : 96+54*(n+2)^2 < x^2048 := by norm_num at many scaled; omega
  exact (enough.trans_le (Nat.le_add_left ..)).trans_le (Nat.le_mul_of_pos_left _ (by positivity : 0<3^n))

theorem top_lt_page {m d} (a : Input) (fp : ℕ) (args : SlidePort.Args m d)
    (hm : m≤a.n) (hd : d≤a.n) : SlideInstall.top args fp < fp+page a.n a.S := by
  have cap := SlideInstall.canonical_end args fp hm hd
  have room := page_room_strict a.n a.S
  omega

theorem std_fit {m d} {a : Input} {fp : ℕ} {B : Mat m d} {z : Coeff d} {w : Window}
    (fit : (Top.installBudget4 a fp B z).fits w) : stdWidth a ≤ (w.env 0).width := by
  have h := fit.2
  change stdWidth a+addressBits (fp+page a.n a.S)+2 ≤ _ at h
  omega

theorem completion_width {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) :
    Completion.requiredWidth (a.n-j.val) (Completion.magnitude (selectCoeff (Top.roundBlock A j)).out) ≤ stdWidth a := by
  have hx := Widths.two a
  have hm := Widths.dimension a
  have hd := (Nat.sub_le a.n j.val).trans hm
  have wz := Widths.select_power hx _ (Widths.projected_rank reach j) (by omega) hm hd (Widths.projected_power reach j)
  have wm := Completion.magnitude_size_of_words (selectCoeff (Top.roundBlock A j)).out
    (Nat.one_le_pow _ _ (by omega : 1≤Widths.scale a)) (fun i => (Widths.coeff_word _ i).trans wz)
  have bound (x r s : ℕ) (hx : 2≤x) (hr : r≤x) (hs : s≤x^502) :
      2*s+(1+r*(s+1))+2≤x^512 := by c5_matrix_bound hx
  exact Widths.std (bound _ _ _ hx hd wm) (by decide)

theorem allocation_fit {fp top m d zp sp : ℕ}
    (frame : fp+96<top) (hm : m<top) (hd : d<top) (hs : 0<sp)
    (room : bufferStart sp m d<top) :
    ActionFits fp top (SlideFrame.actions allocations) (initialFields m d zp sp) := by
  simp [ActionFits,allocations,SlideFrame.actions,SlideFrame.beginAction,SlideFrame.matrix,
    SlideFrame.compactSquare,SlideFrame.allocate,Action.eval,initialFields,Put,number,Bin.natValue]
  dsimp only [bufferStart] at room
  omega

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· glue_writes)))
theorem loadsP (w : Window) (fp d zp sp : ℕ) (hp : 257<fp) (frame : fp+96<w.hi)
    (hd : d<w.hi) (hz : zp<w.hi) (hs : sp<w.hi) :
    Top.PRule w (seqs [SlideWorkspace.get 1 50,SlideWorkspace.get 4 51,SlideWorkspace.get 19 52])
      {155,50,51,52} [reg 3 fp,field fp 1 d,field fp 4 zp,field fp 19 sp]
      [reg 50 d,reg 51 zp,reg 52 sp] 9 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+0))) ?_ (by omega)
  adv (Top.loadP w fp 1 d 50 hp (by omega) hd)
  adv (Top.loadP w fp 4 zp 51 hp (by omega) hz)
  adv (Top.loadP w fp 19 sp 52 hp (by omega) hs)
  exact Top.finishP (by glue_reads)

theorem setup {m d} (w : Window) (args : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp)
    (frame : fp+96<w.hi) (hm : m<w.hi) (hd : d<w.hi)
    (room : bufferStart (SlidePort.scratchBase fp args .install) m d<w.hi) :
    Runs w (seqs SlideInstall.setupTexts)
      (Represents (ArrayAudit.facts (SlidePort.seed fp args .install)))
      (fun u => u 50=(d : ℤ) ∧ u 51=(SlidePort.coeffBase fp m d : ℤ) ∧
        u 52=(SlidePort.scratchBase fp args .install : ℤ) ∧ SlideInstall.Data args.coeff (SlidePort.coeffBase fp m d) u) := by
  apply recover (SlideInstall.prep args fp hp)
  let zp := SlidePort.coeffBase fp m d
  let sp := SlidePort.scratchBase fp args .install
  let h := initialFields m d zp sp
  have seedRoom := SlideInstall.seedRoom args fp
  have spHi : sp<w.hi := by dsimp only [bufferStart] at room; omega
  have ready := SlideInstall.allocationReady (h := h) m d sp rfl rfl rfl
  have first := action w fp hp (SlideFrame.actions allocations) h ready (allocation_fit frame hm hd (by (dsimp only [sp] at *; omega)) room)
  have addr := SlideInstall.addresses (h := h) m d sp rfl rfl rfl
  have last := (ofPFrag (loadsP w fp d zp sp hp frame hd (by (dsimp only [zp,sp] at *; omega)) spHi)).weaken
    (P' := SlideFrame.At fp ((SlideFrame.actions allocations).eval h)) (by
      intro u hu
      simpa only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
        using And.intro hu.pointer (And.intro (hu.values _ _ addr.2.1)
          (And.intro (hu.values 4 _ (addr.2.2.1.trans (show h 4=some (zp : ℤ) from rfl)))
            (hu.values _ _ addr.2.2.2.2.1)))) (fun _ h => h)
  have joined := Runs.before (allocations.map Action.text) _ first last
  exact fun u hu => joined.safety u (SlideInstall.fromSeed args fp hp u hu).1

theorem prefixRun {m d} (w : Window) (args : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp)
    (frame : fp+96<w.hi) (hm : m<w.hi) (hd : d<w.hi)
    (room : bufferStart (SlidePort.scratchBase fp args .install) m d<w.hi)
    (wide : Completion.requiredWidth d (Completion.magnitude args.coeff) ≤ (w.env 0).width) :
    Runs w SlideInstall.prefixCode (Represents (ArrayAudit.facts (SlidePort.seed fp args .install)))
      (fun v => SlideFrame.At fp ((SlideFrame.actions allocations).eval (SlidePort.fields fp args .install)) v ∧
        SlideInstall.Data (SlideWire.word args.basis) (SlidePort.basisBase fp) v ∧
        SlideInstall.Data args.coeff (SlidePort.coeffBase fp m d) v ∧
        Columns.Stored v (SlidePort.scratchBase fp args .install) (C5.completion args.coeff)) := by
  apply recover (SlideMemory.uniformPaid (SlideInstall.prefixFull args fp hp))
  have sr := SlideInstall.seedRoom args fp
  let l : Completion.Layout w d := ⟨SlidePort.coeffBase fp m d,SlidePort.scratchBase fp args .install,
    by omega,by omega,by dsimp only [bufferStart] at room; omega⟩
  have last : Runs w (.seq Completion.code .skip)
      (fun u => u 50=(d : ℤ) ∧ u 51=(l.vec : ℤ) ∧ u 52=(l.mat : ℤ) ∧ SlideInstall.Data args.coeff l.vec u)
      (fun _ => True) := by
    intro u hu
    obtain ⟨v,k,st,_,_,_,_⟩ := Completion.run l args.coeff ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2⟩ wide
    exact ⟨v,k+0,st.seq (Steps.skip w v),trivial⟩
  exact (Runs.before SlideInstall.setupTexts _ (setup w args fp hp frame hm hd room) last).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
