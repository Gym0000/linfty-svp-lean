import LinftySVP.Layered.Impl.ReduceBasis.SlideAskAllowance

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

theorem storeChild (cp slot n : ℕ) (r : R) (free : r.val≠155) :
    Rule (SlideCalls.toChild slot r) {155,cp+slot} [reg 151 cp,reg r.val n] [field cp slot n] := by
  have loc : ((cp : ℤ)+slot).toNat=cp+slot := by omega
  apply Fragment.uniformBlock (det := by simp [SlideCalls.toChild,Named.Op.lower])
  · intro u v a b
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at a b
    simp [SlideCalls.toChild,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,free,a.1,b.1,a.2,b.2]
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
    refine ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1,loc]),?_⟩
    simp [SlideCalls.toChild,SlideMemory.Known,field,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      h.1,h.2,free,loc]

def savedArea (cp : ℕ) := insert 155 (Finset.Ico (cp+81) (cp+87))

macro "invoke_save_bounds" : tactic => `(tactic|
  (simp only [savedArea,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "invoke_save_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> invoke_save_bounds))
macro "invoke_save_step " t:term : tactic => `(tactic|
  (apply $t; (· invoke_save_reads); (· intro _ _; invoke_save_bounds)))

theorem save (cp : ℕ) (x : Low) (hc : 257<cp) :
    Rule SlideCalls.saveInChild (savedArea cp) (reg 151 cp::x.regs) (x.fields cp 81) := by
  apply beginRule
  invoke_save_step advance (storeChild cp 81 x.r4 4 (by decide))
  invoke_save_step advance (storeChild cp 82 x.r5 5 (by decide))
  invoke_save_step advance (storeChild cp 83 x.r6 6 (by decide))
  invoke_save_step advance (storeChild cp 84 x.r7 7 (by decide))
  invoke_save_step advance (storeChild cp 85 x.r8 8 (by decide))
  invoke_save_step advance (storeChild cp 86 x.r9 9 (by decide))
  exact finishRule (by invoke_save_reads)

structure Wire where
  dst : ℕ
  src : ℕ
  value : ℕ

def destinations (cp : ℕ) (xs : List Wire) :=
  insert 152 (insert 155 ((xs.map (fun x => cp+x.dst)).toFinset))
def Wire.text (x : Wire) := SlideCalls.passField x.dst x.src
def Wire.input (x : Wire) (fp : ℕ) := field fp x.src x.value
def Wire.output (x : Wire) (cp : ℕ) := field cp x.dst x.value

theorem pass (fp cp : ℕ) (x : Wire) (hf : 257<fp) :
    Rule x.text {152,155,cp+x.dst} [reg 3 fp,reg 151 cp,x.input fp] [x.output cp] := by
  change Rule _ _ [reg 3 fp,reg 151 cp,field fp x.src x.value] [field cp x.dst x.value]
  apply beginRule
  apply advance (loadField fp x.src x.value 152 hf)
  · slide_read_sources
  · intro i h; simp at *; tauto
  apply SlideCount.retain (storeChild cp x.dst x.value 152 (by decide) |>.weaken
      (fun u (h : (Journal.write (.entry [reg 3 fp,reg 151 cp,field fp x.src x.value]) {155,152} [reg 152 x.value]).At u) =>
        Journal.read h (by slide_read_sources; all_goals apply (park_scalar ..).mpr; decide)) (fun _ => id))
    (by intro _ hi; simp at *; tauto) (fun _ _ _ _ h => h)

theorem passMany (fp cp : ℕ) (xs : List Wire) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (valid : ∀ x∈xs, x.src<96) (unique : (xs.map Wire.dst).Nodup) :
    Rule (seqs (xs.map Wire.text)) (destinations cp xs)
      ([reg 3 fp,reg 151 cp]++xs.map (Wire.input · fp)) (xs.map (Wire.output · cp)) := by
  induction xs with
  | nil => exact (SlideSwitch.skip _ _).weaken (fun _ _ => trivial) (fun _ h => h)
  | cons x xs ih =>
    let D := destinations cp (x::xs)
    let E := destinations cp xs
    let pre := [reg 3 fp,reg 151 cp]++(x::xs).map (Wire.input · fp)
    let remaining := [reg 3 fp,reg 151 cp]++xs.map (Wire.input · fp)
    have reach := ih (fun y hy => valid y (by simp [hy])) (List.nodup_cons.mp unique).2
    have rest : E⊆D := by intro i hi; simp [E,D,destinations] at *; tauto
    have first := (pass fp cp x hf).weaken (P' := SlideMemory.Known pre)
      (fun _ h => ⟨h.1,h.2.1,h.2.2.1,trivial⟩) (fun _ h => h.1)
    let mid (u : Memory) := SlideMemory.Known remaining u ∧ (x.output cp).Holds u
    have init : SlideSteps.Fragment x.text D (SlideMemory.Known pre) mid := by
      apply SlideCount.retain first (by simp [D,destinations])
      intro u v h fr out
      have kept : Safe {152,155,cp+x.dst} remaining := by
        intro a ha
        simp only [remaining,List.cons_append,List.nil_append,List.mem_cons,List.mem_map] at ha
        rcases ha with rfl|rfl|⟨y,hy,rfl⟩
        all_goals apply (park_scalar ..).mpr
        · simp; omega
        · simp; omega
        · have := valid y (by simp [hy]); simp; omega
      exact ⟨transport kept fr ⟨h.1,h.2.1,h.2.2.2⟩,out⟩
    apply init.seq
    apply SlideCount.retain (reach.weaken (P' := mid) (fun _ h => h.1) (fun _ => id)) rest
    intro u v h fr out
    refine ⟨?_,out⟩
    apply (scalar_holds ..).mpr
    apply (fr _ ?_).trans ((scalar_holds ..).mp h.2)
    simp only [E,destinations,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or]
    refine ⟨by omega,by omega,?_⟩
    rintro ⟨y,hy,eq⟩
    exact (List.nodup_cons.mp unique).1 (List.mem_map.mpr ⟨y,hy,Nat.add_left_cancel eq⟩)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
