import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskFrame
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageExecution

/-! All physical stores and parent-to-child transfers of the inner slide invoke. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideShort

theorem innerPointerP (w : Window) (r : R) (cp n : ℕ) (hc : 257<cp) (hi : cp+n<w.hi) :
    Top.PRule w (installPointer r n) {152,r.val} [reg 151 cp] [reg r.val (cp+n)] 2 := by
  apply Top.fillBlockP _ _ (PhysicalRule.uniform (pointer r cp n))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  simp [safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,operands,Finsupp.update_apply,h]
  window_close

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· invoke_save_reads); (· intro i h; invoke_save_bounds)))
theorem saveChildP (w : Window) (cp : ℕ) (hc : 257<cp) (room : cp+86<w.hi) :
    Top.PRule w SlideCalls.saveInChild (savedArea cp) (reg 151 cp::low.regs) (low.fields cp 81) 18 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ le_rfl
  adv₂ (Top.toChildP w cp 81 4 (by decide) 0 (by omega) (by omega) (by omega) (by omega))
  adv₂ (Top.toChildP w cp 82 5 (by decide) 0 (by omega) (by omega) (by omega) (by omega))
  adv₂ (Top.toChildP w cp 83 6 (by decide) 0 (by omega) (by omega) (by omega) (by omega))
  adv₂ (Top.toChildP w cp 84 7 (by decide) 0 (by omega) (by omega) (by omega) (by omega))
  adv₂ (Top.toChildP w cp 85 8 (by decide) 0 (by omega) (by omega) (by omega) (by omega))
  adv₂ (Top.toChildP w cp 86 9 (by decide) 0 (by omega) (by omega) (by omega) (by omega))
  exact Top.finishP (by invoke_save_reads)

theorem passWiresP (w : Window) (fp cp : ℕ) (xs : List Wire) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (room : cp+96 < w.hi) (valid : ∀ x∈xs, x.src<96 ∧ x.dst<96 ∧ x.value<w.hi)
    (unique : (xs.map Wire.dst).Nodup) :
    Top.PRule w (seqs (xs.map Wire.text)) (destinations cp xs)
      ([reg 3 fp,reg 151 cp]++xs.map (Wire.input · fp)) (xs.map (Wire.output · cp)) (6*xs.length) := by
  induction xs with
  | nil => exact fun u _ => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,trivial⟩
  | cons x xs ih =>
    let D := destinations cp (x::xs)
    let E := destinations cp xs
    let pre := [reg 3 fp,reg 151 cp]++(x::xs).map (Wire.input · fp)
    let remaining := [reg 3 fp,reg 151 cp]++xs.map (Wire.input · fp)
    have vx := valid x (by simp)
    have tail := ih (fun y h => valid y (by simp [h])) (List.nodup_cons.mp unique).2
    have rest : E⊆D := by intro i hi; simp [E,D,destinations] at *; tauto
    have keep : Safe {155,152,cp+x.dst} remaining := by
      intro a ha
      simp only [remaining,List.cons_append,List.nil_append,List.mem_cons,List.mem_map] at ha
      rcases ha with rfl|rfl|⟨y,hy,rfl⟩
      all_goals apply (park_scalar ..).mpr
      · simp; omega
      · simp; omega
      · have := (valid y (by simp [hy])).1; simp; omega
    have first : Top.PFrag w x.text D (SlideMemory.Known pre) (SlideMemory.Known remaining) 6 :=
      (Top.passFieldP w fp cp x.src x.dst x.value hf (by omega) (by omega) (by omega) (by omega) vx.2.2).weaken
        (fun _ h => ⟨h.1,h.2.1,h.2.2.1,trivial⟩)
        (fun _ _ h fr _ => transport keep fr ⟨h.1,h.2.1,h.2.2.2⟩) (by (intro i hi; simp [D,destinations] at hi ⊢; tauto)) le_rfl
    apply (Top.fillResultP (first.seq (tail.weaken (fun _ h => h) (fun _ _ _ _ h => h) rest le_rfl)) (PhysicalRule.uniform
      (passMany fp cp (x::xs) hf sep (fun y h => (valid y h).1) unique))).fee
    simp [Nat.mul_add,Nat.add_comm]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· short_enter_reads l); (· intro i h; short_enter_bounds l)))
theorem enterSlideP {m d k qs} (w : Window) (l : SlideShort.Layout m d k qs) (B : Mat m d)
    (room : l.work+96 < w.hi) (hm : m < w.hi) (hd : d < w.hi) (hk : k < w.hi) :
    Top.PRule w (seqs enterTexts) (enterArea l) (openingOut l B) (childInputs l B++SlideShort.parked l) 79 := by
  have marshal := passWiresP w l.fp l.work (wires l) l.high (by short_layout l) room (by
    intro y hy
    simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> refine ⟨by decide,by decide,?_⟩ <;> short_layout l) (by change ([0,1,2,5,10,14,15,16]:List ℕ).Nodup; decide)
  change Top.PRule w _ _ ([reg 3 l.fp,reg 151 l.work]++[field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,
    field l.fp 5 k,field l.fp 18 l.up,field l.fp 14 l.desc,field l.fp 15 l.data,field l.fp 16 0])
    [field l.work 0 m,field l.work 1 d,field l.work 2 l.bp,field l.work 5 k,field l.work 10 l.up,
     field l.work 14 l.desc,field l.work 15 l.data,field l.work 16 0] 48 at marshal
  have wh : 257 < l.work := by short_layout l
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(18+(48+(2+(3+(2+0))))))) ?_ le_rfl
  adv (Top.loadP w l.fp 11 l.work 151 l.high (by short_layout l) (by omega))
  adv (Top.toChildP w l.work 80 3 (by decide) l.fp (by omega) (by omega) (by omega) (by short_layout l))
  adv (saveChildP w l.work wh (by omega))
  adv marshal
  adv (innerPointerP w 152 l.work 96 wh room)
  adv (Top.toChildP w l.work 11 152 (by decide) (l.work+96) (by omega) (by omega) (by omega) room)
  have transfer := innerPointerP w 3 l.work 0 wh (by omega)
  rw [Nat.add_zero] at transfer
  adv transfer
  exact Top.finishP (by short_enter_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
