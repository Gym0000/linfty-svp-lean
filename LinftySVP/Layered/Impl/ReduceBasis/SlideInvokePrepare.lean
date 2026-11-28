import LinftySVP.Layered.Impl.ReduceBasis.SlideShortEnter
import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokeReturn

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def prelude := [SlideWorkspace.get 11 151,SlideCalls.toChild 80 3,SlideCalls.saveInChild]
def switchTexts := [SlideShort.installPointer 152 96,SlideCalls.toChild 11 152,SlideShort.installPointer 3 0]
def transferTexts (xs : List Wire) := prelude++[seqs (xs.map Wire.text)]++switchTexts
def prepArea (cp : ℕ) := insert 3 SlideDescriptors.bank ∪ Finset.Ico cp (cp+87)
def initial (fp cp : ℕ) (x : Low) (xs : List Wire) :=
  [reg 3 fp,field fp 11 cp]++x.regs++xs.map (Wire.input · fp)
def savedWords (fp cp : ℕ) (x : Low) := field cp 80 fp::x.fields cp 81
def passed (cp : ℕ) (xs : List Wire) := [reg 3 cp,field cp 11 (cp+96)]++xs.map (Wire.output · cp)
def prepFee (xs : List Wire) := 31+6*xs.length

macro "invoke_prep_bounds" : tactic => `(tactic|
  (simp only [prepArea,savedArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico] at * <;> omega))
macro "invoke_prep_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> invoke_prep_bounds))

def preludeArea (cp : ℕ) := SlideDescriptors.bank ∪ Finset.Ico (cp+80) (cp+87)
def switchArea (cp : ℕ) : Finset ℕ := {3,152,155,cp+11}

theorem linkSaved (fp cp : ℕ) (x : Low) (hf : 257<fp) (sep : fp+96 ≤ cp) :
    PaidRule (seqs prelude) (preludeArea cp) ([reg 3 fp,field fp 11 cp]++x.regs)
      ([reg 3 fp,reg 151 cp]++savedWords fp cp x) 24 := by
  apply SlideStraightCost.paid (ok := rfl)
  apply beginRule
  apply advance (loadField fp 11 cp 151 hf)
  · slide_read_sources
  · intro i hi; simp [preludeArea,SlideDescriptors.bank] at *; omega
  apply advance (storeChild cp 80 fp 3 (by decide))
  · invoke_prep_reads
  · intro i hi; simp [preludeArea,SlideDescriptors.bank] at *; omega
  apply advance (save cp x (by omega))
  · invoke_prep_reads
  · intro i hi; simp [savedArea,preludeArea,SlideDescriptors.bank] at *; omega
  exact finishRule (by invoke_prep_reads)

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· invoke_prep_reads); (· intro i hi; simp [switchArea] at *; tauto)))
theorem switch (cp : ℕ) (hc : 257<cp) :
    PaidRule (seqs switchTexts) (switchArea cp) [reg 151 cp]
      [reg 3 cp,field cp 11 (cp+96)] 7 := by
  apply SlideStraightCost.paid (ok := rfl)
  apply beginRule
  apply advance (SlideShort.pointer 152 cp 96)
  · slide_read_sources
  · intro i hi; simp [switchArea] at *; tauto
  stp advance (storeChild cp 11 (cp+96) 152 (by decide))
  have transfer := SlideShort.pointer 3 cp 0
  rw [Nat.add_zero] at transfer
  stp advance transfer
  exact finishRule (by invoke_prep_reads)

theorem wires_price (xs : List Wire) : SlideStraightCost.price (seqs (xs.map Wire.text))=some (6*xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (do return (←some 6)+(←SlideStraightCost.price (seqs (xs.map Wire.text))))=some (6*(xs.length+1))
    rw [ih,Nat.mul_add]; simp [Nat.add_comm]

private theorem higher {cp i : ℕ} (xs : List Wire) (hit : i∈destinations cp xs) :
    i=152 ∨ i=155 ∨ ∃ x∈xs, cp+x.dst=i := by simpa [destinations] using hit

/-- Uniform paid marshalling for fixed actual field wiring, with the two
cursors included in xs. No wide unknown register is parked. -/
theorem prepare (fp cp : ℕ) (x : Low) (xs : List Wire) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (legal : ∀ a∈xs, a.src<96 ∧ a.dst<80 ∧ a.dst≠11) (unique : (xs.map Wire.dst).Nodup) :
    PaidRule (seqs (transferTexts xs)) (prepArea cp) (initial fp cp x xs) (passed cp xs++savedWords fp cp x)
      (prepFee xs) := by
  let old := xs.map (Wire.input · fp)
  let dest := xs.map (Wire.output · cp)
  let saved := savedWords fp cp x
  let E := prepArea cp
  let A := ([reg 3 fp,reg 151 cp]++old)++saved
  let B := [reg 151 cp]++dest++saved
  have first : PaidRule (seqs prelude) E (initial fp cp x xs) A 24 := by
    apply SlideInstall.keepPaid (linkSaved fp cp x hf sep) (by
      intro i h; simp [E,prepArea,preludeArea,SlideDescriptors.bank] at *; omega) (fun u h => ((known_append _ _ u).mp h).1)
    intro u v h fr out
    obtain ⟨regs,park⟩ := (known_append _ _ _).mp out
    refine (known_append _ _ _).mpr ⟨(known_append _ _ _).mpr ⟨regs,?_⟩,park⟩
    apply transport _ fr ((known_append _ _ _).mp h).2
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    have valid := (legal y hy).1
    apply (park_scalar ..).mpr
    simp [preludeArea,SlideDescriptors.bank]; omega
  have wires := SlideStraightCost.paid (passMany fp cp xs hf sep (fun y hy => (legal y hy).1) unique) (wires_price xs)
  have pass : PaidRule (seqs (xs.map Wire.text)) E A B (6*xs.length) := by
    apply SlideInstall.keepPaid wires (by
      intro i hi; rcases higher xs hi with rfl|rfl|⟨a,ha,rfl⟩
      all_goals simp [E,prepArea,SlideDescriptors.bank]
      have := (legal a ha).2.1; omega) (fun u h => ((known_append _ _ u).mp h).1)
    intro u v h fr out
    obtain ⟨regs,park⟩ := (known_append _ _ _).mp h
    have live : v 151=(cp : ℤ) := by
      apply (fr _ ?_).trans ((scalar_holds ..).mp regs.2.1)
      intro hit; rcases higher xs hit with no|no|⟨y,_,bad⟩ <;> omega
    refine (known_append _ _ _).mpr ⟨(known_append _ _ _).mpr ⟨⟨(scalar_holds ..).mpr live,trivial⟩,out⟩,?_⟩
    apply transport _ fr park
    have parked (f z : ℕ) (lo : 80≤f) : Parked (destinations cp xs) (field cp f z) := by
      apply (park_scalar ..).mpr
      intro hit; rcases higher xs hit with no|no|⟨y,hy,bad⟩ <;> try omega
      have := (legal y hy).2.1; omega
    simp only [saved,savedWords,Low.fields,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply parked <;> decide
  have endAt : PaidRule (seqs switchTexts) E B (passed cp xs++saved) 7 := by
    apply SlideInstall.keepPaid (switch cp (by omega)) (by intro i hi; simp [switchArea,E,prepArea,SlideDescriptors.bank] at *; omega)
      (fun u h => ⟨h.1,trivial⟩)
    intro u v h fr out
    obtain ⟨rd,park⟩ := (known_append _ _ _).mp h
    refine (known_append _ _ _).mpr ⟨(known_append _ _ _).mpr ⟨out,?_⟩,?_⟩
    · apply transport _ fr rd.2
      intro y hy; obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      have := (legal a ha).2.2
      apply (park_scalar ..).mpr; simp [switchArea]; omega
    · apply transport _ fr park
      simp [saved,savedWords,Low.fields,field,switchArea]; omega
  have go := SlideLink.paid prelude _ first (pass.seq endAt)
  exact go.widen (fun _ h => h) (fun _ h => h) (by unfold prepFee; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
