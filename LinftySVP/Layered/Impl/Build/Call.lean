import LinftySVP.Layered.Impl.Build.CallHeap
import LinftySVP.Layered.Impl.Build.Cost

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Compose
open Algorithm Structured Model Kit

private theorem spill_pos {a : Input} {i : Id} (p : Request a i) : 0 < Site.spill p := by
  cases p <;> simp [Site.spill]

private theorem call_count {α β : Type} (model : Comp α) (enc : α → β) :
    (costed enterOps ()).bind (fun _ => (mapC enc model).bind fun y => costed leaveOps y) =
    Comp.pay 13 (mapC enc model) := by
  simp only [costed,Comp.pay_pure_bind,bind_pay,Comp.bind_pure,Comp.pay_pay]
  rfl

/-- The frozen call contract of a wire port, used at one staged memory. The
thirteen adapter instructions are charged with the child model. -/
theorem callSim (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (site : Site)
    (call : s.CallAt r sm site) {a : Input} (w : Window) (p : Request a site.parent)
    (q : Request a site.child) (hp : s.available r p w) (hs : sized w a p.levels p.payload)
    (mode : site.mode q) (dom : q.domain r) (wd : q.widthOK)
    (small : site.child = .exactSmall → a.n < s.cutoff.value)
    {α : Type} (enc : α → List ℤ) (model : Comp α)
    (hq : ∀ c : Window, protocol r sm a c q = wireAt q c enc model)
    (L : ℕ) (hL : s.limit ≤ L) (F : HProp) (t : State) (live : t.halted = false)
    (own : holds (Owns (footprint w) ∗ F) t.mem)
    (st : StagedAt w (childWindow p w (Site.spill p)) p.payload q.payload t.mem) :
    Sim Main.ctl (w.unit L) L (w.env L) (lowered (s.call site (s.text site.child))) t
      (Comp.pay 13 (model.bind fun x => Comp.pure (enc x)))
      (fun y u => holds (Owns (footprint w) ∗ F) u ∧
        ReturnedAt w (childWindow p w (Site.spill p)) y t.mem u) := by
  let c := childWindow p w (Site.spill p)
  have pagePos : 0 < page a.n a.S := by unfold page pageFactor; positivity
  have gap : 0 < Site.spill p * page a.n a.S := Nat.mul_pos (spill_pos p) pagePos
  have sameTop : c.hi = w.hi := by simp only [c,childWindow,Window.atOffset]
  have addr : c.ptr = w.ptr+p.payload.length+1+Site.spill p*page a.n a.S := rfl
  let saved := savedWords w c p.payload.length t.mem
  have fits : saved.length+1 ≤ Site.spill p * page a.n a.S := by
    simp only [saved,savedWords,readArray,List.length_ofFn,addr]; omega
  obtain ⟨fit,contract⟩ := call a w p q hp hs mode dom wd small saved fits L hL
  change sized c a q.levels q.payload at fit
  rw [hq] at contract
  obtain ⟨comp⟩ := contract ()
  have stagedInput := stage_intro p q w c F t.mem (by omega) sameTop fit own st
  have run := Sim.ofRefines comp.refines () t F stagedInput live
  change Sim _ _ _ _ _ _ ((costed enterOps ()).bind (fun _ =>
    (mapC enc model).bind fun y => costed leaveOps y)) _ at run
  rw [call_count] at run
  exact run.mono (fun y u _ hu => resume_elim site p w c F t.mem u y (by omega) sameTop st hu)

end LinftySVP.Layered.Main.Impl.Compose
