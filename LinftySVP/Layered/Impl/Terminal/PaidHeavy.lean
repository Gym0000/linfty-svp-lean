import LinftySVP.Layered.Impl.Terminal.HeavyBuildRun
import LinftySVP.Layered.Impl.Terminal.PaidLight

/-! The paid phase-one arm of the installed terminal report builds the
parked table and skips the physical C2 invoke. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Heavy.Builder

theorem paid_heavy (image : Image) (own : Installed image) {w : Window} {N n st len : ℕ} {ids : List (Fin N)}
    {a : Stable.Arena w N (2^n) st ids.length} (p : Heavy.Builder.Page a) (key : Fin N → Fin (2^n))
    (nd : ids.Nodup) (depth : p.depth=n) {m : Memory} (base : m 0=w.ptr) (head : m w.ptr=(len : ℤ))
    (at_ : p.spill=w.ptr+len+1) (phase : m (p.spill+4)=1) (heavy : m (p.spill+26)=0) (active : m 3=1)
    (slots : ∀ e ∈ p.bindings, m (p.spill+e.1)=(e.2 : ℤ)) (rows : Stable.InputRows ids a key m) :
    ∃ u k, Steps w (livePart image) m u k ∧ k ≤ stageSteps n ids.length+27 ∧
      SameOutside (lightRegs ∪ buildWrites p) m u ∧ u 25=0 ∧ u 3=0 ∧ Built p key u := by
  have low := p.low
  have area := p.room.1
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  obtain ⟨test,f,R,mode,off⟩ := group_gate base head (at_ ▸ phase) (by omega)
  let t := evalBlock Report.testOps m
  have reg : Bootstrap.Restored p.spill t := at_.symm ▸ R
  obtain ⟨read,g,choice⟩ := DirectoryBank.load 122 reg.spill ((f _ (by simp [phaseRegs]; omega)).trans heavy) low (by omega) zero
  let v := evalBlock (Machine.loadSlot 122 26) t
  have bankFrame := f.union_trans g
  have high (i : ℕ) (hi : 256 < i) : v i=m i := bankFrame i (by simp [phaseRegs]; omega)
  have keep (i : ℕ) (outside : i≠245 ∧ i≠122) := g i (by simp [outside.1,outside.2])
  have fields : Heavy.Builder.Fields p v :=
    ⟨⟨(keep 240 (by decide)).trans reg.zero,(keep 241 (by decide)).trans reg.one,(keep 242 (by decide)).trans reg.two,
      (keep 243 (by decide)).trans reg.three,(keep 244 (by decide)).trans reg.spill⟩,
      fun e he => (high _ (by omega)).trans (slots e he)⟩
  obtain ⟨u,k,build,price,fr,roots⟩ := build_buckets p key depth nd fields (rows_keep (p := p) rows (fun i hi _ => high i (by omega)))
  have select := Steps.ifFalse (r := (122 : Fin 256)) (a := .skip) (by change ¬0 < v 122; change v 122=0 at choice; omega)
    top (by change bits (v 122) ≤ _; change v 122=0 at choice; rw [choice]; exact zero) build
  let after := u.update ctl 1
  have group := Steps.ifTrue (r := (120 : Fin 256)) (b := Machine.makeDirectory)
    (by change 0 < t 120; change t 120=1 at mode; omega) top (show bits (t 120) ≤ _ from mode ▸ one)
    (read.seq (select.seq (Steps.skip w after)))
  let done_ := evalBlock noteFlags after
  have valid : safeBlock w noteFlags after := by
    simp [noteFlags,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero]; omega
  have do_ := Steps.ifFalse (r := (121 : Fin 256)) (a := Machine.reportPair)
    (by change ¬0 < t 121; change t 121=0 at off; omega) top (show bits (t 121) ≤ _ from off ▸ zero)
    (group.seq ((Steps.block _ valid).seq (Steps.skip w done_)))
  let z := done_.update ctl 1
  have report := test.seq (do_.seq (Steps.skip w z))
  have doneRegs : z 25=0 ∧ z 3=0 := by simp [z,done_,noteFlags,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 by rfl]
  have pending := Steps.ifFalse (r := (3 : Fin 256)) (a := image.invoke .reportUpdate (image.part .candidate))
    (by change ¬0 < z 3; omega) top (show bits (z 3) ≤ _ from doneRegs.2 ▸ zero) (Steps.skip w z)
  have full := Steps.ifTrue (r := (3 : Fin 256)) (b := .skip) (by change 0 < m 3; omega) top
    (show bits (m 3) ≤ _ from active ▸ one) (report.seq pending)
  have near : SameOutside lightRegs u (z.update ctl 1) :=
    (((SameOutside.refl lightRegs u).update (a := ctl) (by decide) 1).trans
       ((block_frame (D := {3,25}) noteFlags after (by decide)).mono (by decide))).update (a := ctl) (by decide) 1 |>.update (by decide) 1
  have keepTable : Heavy.TableSame (arena p) u (z.update ctl 1) := by
    intro i hi _
    change p.counts ≤ i at hi
    have geom := (table_room p depth).1.high
    change 257 < p.counts at geom
    exact near i (by simp [lightRegs,phaseRegs,show ctl=256 by rfl]; omega)
  rw [show livePart image=Image.whenLive (.seq terminalReport (Image.whenLive (image.invoke .reportUpdate (image.part .candidate)))) from by simp [livePart,own.report]]
  have initial : SameOutside lightRegs m v := bankFrame.mono (by decide)
  have flagCost : noteFlags.length=2 := rfl
  exact ⟨_,_,full,by omega,(initial.union_trans fr).trans (near.mono Finset.subset_union_left),
    by simpa [Finsupp.update_apply,show ctl=256 by rfl] using doneRegs.1,
    by simpa [Finsupp.update_apply,show ctl=256 by rfl] using doneRegs.2,
    fun a ha => roots a (fun i lo hi => (ha i lo hi).trans (keepTable i lo hi))⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
