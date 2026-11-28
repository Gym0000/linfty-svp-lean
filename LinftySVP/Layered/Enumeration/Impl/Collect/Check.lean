import LinftySVP.Layered.Enumeration.Impl.Collect.Nonzero
import LinftySVP.Layered.Enumeration.Impl.Collect.Reply

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open scoped Classical
open private Candidate.memberBudget Candidate.IntegerPreimage.KernelRegs.one
  from LinftySVP.Layered.Impl.Candidate

def coordinateCost (a : Input) : ℕ := Candidate.memberBudget a + 100*(a.n+1)

theorem coordinateCost_paid (p : Prices) (a : Input) (cover : Covers p needCheck) :
    coordinateCost a ≤ p.callback.atInput a := by
  have n : a.n+1 ≤ a.X := by unfold Input.X; omega
  have h : 100*(a.n+1) ≤ 100*a.X^64 := Nat.mul_le_mul_left _ (n.trans (Nat.le_self_pow (by decide) _))
  refine (Nat.add_le_add_left h _).trans (le_trans ?_ (cover a))
  change (10^50)*a.X^64+100*a.X^64 ≤ (10^51+1)*a.X^64
  rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)

private theorem control_owned (w : Window) : ctl ∈ footprint w := bankSubset w (by decide)

private theorem update_ctrl_packet {w : Window} {m : Memory} {xs : List ℤ}
    (pkt : PacketData w xs m) : PacketData w xs (m.update ctl 1) :=
  packet_stable pkt (SameOutside.update_singleton _ _ _) fun i h => by
    have := w.above; simp only [control_eq,Finset.mem_singleton]; omega

theorem check_path {s : Image} {a : Input} {w : Window} {x : Vec a.n} {m : Memory}
    (resource : ResourceBounds s.prices s.base)
    (hi : w.hi ≤ (rootWindow a).hi) (width : WordBound a (wordsV x))
    (fit : sized w a 2 (coordinatePayload a x))
    (data : PacketData w (coordinatePayload a x) m) :
    Path (s.prices.window a) (footprint w) coordinates m (coordinateCost a)
      (PacketData w (coordinateReply a x)) := by
  let p := s.prices; let W := p.window a
  have above := w.above; have high : w.hi ≤ W.hi := globalHi p a hi
  have room : w.ptr+2 ≤ w.hi := by have h := data.room; rw [coordinatePayload_length] at h; omega
  have ctlHi : ctl < W.hi := by rw [control_eq]; omega
  obtain ⟨t,k,setup,hk,ft,pkt,regs⟩ := coordinateInput_path (p := p) hi data
  obtain ⟨u,j,scan,hj,fu,nzFlag,nzWord⟩ := nonzeroScan_path (p := p) hi pkt regs width
  have frame := (ft.mono (bankSubset w)).trans (fu.mono ((by decide : nonzeroWrites ⊆ Finset.range 258).trans (bankSubset w)))
  have upk := packet_stable pkt fu (by intro i h; simp [nonzeroWrites]; omega)
  have ur := coordinateRegs_stable regs fu (by intro i h; simp [nonzeroWrites]; omega)
  by_cases xn : x ≠ 0
  · obtain ⟨v,l,solve,hl,fv,vpk,readback,two⟩ := preimage_path (p := p) hi fit upk ur width
    by_cases xl : x ∈ lattice a.B
    · have flag : v 41 = 1 := by simpa only [if_pos xl] using readback.2
      obtain ⟨z,e,result,he,fz,post⟩ := recover_path high fit vpk readback two xl (resource.coord_bits a x xl width)
      have write := Steps.ifTrue (r := 41) (b := block rejectOps) (by simp [flag]) ctlHi (flag ▸ addressWord W (n := 1) (by omega)) result
      exact ⟨z,k+(j+(1+(l+(1+e)))),setup.seq (scan.seq (Steps.ifTrue (r := 56) (b := block rejectOps) (nzFlag.mpr xn) ctlHi nzWord (solve.seq write))),
        by unfold coordinateCost; omega, frame.trans (fv.trans fz),
        by simpa only [coordinateReply,if_pos (⟨xl,xn⟩ : x ∈ lattice a.B ∧ x ≠ 0)] using post⟩
    · have flag : v 41 = 0 := by simpa only [if_neg xl] using readback.2
      obtain ⟨z,e,result,he,fz,post⟩ := reject_path high vpk (Candidate.IntegerPreimage.KernelRegs.one readback.1.regs) room
      have write := Steps.ifFalse (r := 41) (a := quotientReply) (by simp [flag]) ctlHi (flag ▸ (Nat.zero_le _ : bits 0 ≤ (W.env 0).width)) result
      exact ⟨_,k+(j+(1+(l+(1+e+2)))),setup.seq (scan.seq (Steps.ifTrue (r := 56) (b := block rejectOps) (nzFlag.mpr xn) ctlHi nzWord (solve.seq write))),
        by unfold coordinateCost; omega, (frame.trans (fv.trans fz)).update (control_owned w) 1,
        by simpa [coordinateReply,xl] using update_ctrl_packet post⟩
  · obtain ⟨z,e,result,he,fz,post⟩ := reject_path high upk ur.one room
    exact ⟨_,k+(j+(1+e+2)),setup.seq (scan.seq (Steps.ifFalse (r := 56) (a := .seq preimage (.ifPos 41 quotientReply (block rejectOps)))
        (fun hp => xn (nzFlag.mp hp)) ctlHi nzWord result)),
      by unfold coordinateCost; omega, (frame.trans fz).update (control_owned w) 1,
      by simpa [coordinateReply,xn] using update_ctrl_packet post⟩

private def checkRealization (s : Image) (resource : ResourceBounds s.prices s.base)
    (cover : Covers s.prices needCheck) (a : Input) (w : Window) (x : Vec a.n)
    (ok : available s.prices s.base.image.reduction a w (.coordinates x)) :
    Realization coordinates (port s.prices s.base.image.reduction a w (.coordinates x))
      (s.prices.window a) (fun _ => coordinateReply a x) (fun _ => s.prices.callback.atInput a) where
  ceiling := coordinateCost a
  paths m entry := by
    obtain ⟨_,h⟩ := entry
    change holds (localPre w a 2 (coordinatePayload a x)) m at h
    obtain ⟨f,fit,pk⟩ := h
    obtain ⟨u,k,run,paid,frame,out⟩ := check_path resource ok.1 ok.2.2 fit (packetData ⟨f,pk⟩)
    refine ⟨u,k,run,paid,?_⟩
    intro _ F hf
    change holds (localPre w a 2 (coordinatePayload a x) ∗ F) m at hf
    exact ⟨replaceSlice hf (fun _ h => packet_domain h.2) frame
        ⟨resource.checkedKeys a x ok.2.2,out.packet⟩,
      paid.trans (coordinateCost_paid s.prices a cover)⟩

def checkLocalRow (s : Image) (cover : Covers s.prices needCheck)
    (resource : ResourceBounds s.prices s.base) : s.LocalRow .checkCoordinates coordinates where
  certificate a w q ok := by
    cases q with
    | coordinates x => exact (checkRealization s resource cover a w x ok).certificate
  refines a w q ok L _ := by
    cases q with
    | coordinates x =>
      apply (checkRealization s resource cover a w x ok).contract L (fun _ => rfl)
      intro y m h
      exact packet_unique w y m (holds_mono (fun _ hp => hp.2) h)

def checkRow (s : Image) (installed : collectCode.Installed s)
    (cover : Covers s.prices needCheck) (resource : ResourceBounds s.prices s.base) :
    s.Row .checkCoordinates :=
  s.install installed.1 (checkLocalRow s cover resource)

end LinftySVP.Layered.Enumeration.Impl.Collect
