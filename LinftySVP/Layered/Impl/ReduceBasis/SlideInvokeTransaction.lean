import LinftySVP.Layered.Impl.ReduceBasis.SlideInvokePrepare

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def Wire.binding (x : Wire) := (x.dst,x.src)
def historyBindings : List (ℕ × ℕ) := [(14,14),(15,15),(16,16)]
def savedCaller (fp cp old pk : ℕ) (x : Low) := savedWords fp cp x++[field fp 12 old,field fp 13 pk]
def callerWords (fp cp old pk : ℕ) (x : Low) (xs : List Wire) := initial fp cp x xs++[field fp 12 old,field fp 13 pk]
def childExit (cp : ℕ) (y : Report) := reg 3 cp::y.fields cp
def callerExit (fp old pk : ℕ) (flag : Bool) (x : Low) (y : Report) := y.parent fp old pk++(returnedLow flag x y).regs
def callFee (xs : List Wire) (flag : Bool) (n : ℕ) := prepFee xs+n+(if flag then 65 else 63)

theorem codeAt (t : Text) (args : List (ℕ × ℕ)) (xs : List Wire) (flag : Bool)
    (eq : xs.map Wire.binding=args++historyBindings) :
    SlideLink.before (transferTexts xs) (.seq t (seqs (resumeTexts flag)))=SlideCalls.invoke t args flag := by
  have fields := congrArg (List.map (fun (x : ℕ × ℕ) => SlideCalls.passField x.1 x.2)) eq
  change SlideLink.before (transferTexts xs) (.seq t (seqs (resumeTexts flag)))=
    SlideLink.before (prelude++[seqs ((args++historyBindings).map (fun a => SlideCalls.passField a.1 a.2))]++switchTexts)
      (.seq t (seqs (resumeTexts flag)))
  simp only [transferTexts,List.map_map,Function.comp_def,Wire.binding,←fields]
  rfl

/-- Compose an actual child transaction at its real frame. The payload
predicates describe caller arrays and durable history crossing the two sides
of the call. The precise child footprint protects the two saved ledgers and
all seven parked words. -/
theorem transaction (t : Text) (args : List (ℕ × ℕ)) (xs : List Wire) (flag : Bool)
    (fp cp old pk : ℕ) (x : Low) (y : Report) (D : Finset ℕ) (fee : ℕ) (P Q : Memory → Prop)
    (hf : 257<fp) (sep : fp+96 ≤ cp) (eq : xs.map Wire.binding=args++historyBindings)
    (legal : ∀ a∈xs, a.src<96 ∧ a.dst<80 ∧ a.dst≠11) (unique : (xs.map Wire.dst).Nodup)
    (holdP : ∀ {u v}, SameOutside (prepArea cp) u v → P u → P v)
    (saved : Safe D (savedCaller fp cp old pk x))
    (holdQ : ∀ {u v}, SameOutside (resumeArea fp) u v → Q u → Q v)
    (child : Paid t D (fun u => SlideMemory.Known (passed cp xs) u ∧ P u)
      (fun v => SlideMemory.Known (childExit cp y) v ∧ Q v) fee) :
    Paid (SlideCalls.invoke t args flag) (prepArea cp ∪ D ∪ resumeArea fp)
      (fun u => SlideMemory.Known (callerWords fp cp old pk x xs) u ∧ P u)
      (fun v => SlideMemory.Known (callerExit fp old pk flag x y) v ∧ Q v) (callFee xs flag fee) := by
  let E := prepArea cp ∪ D ∪ resumeArea fp
  let parked := savedCaller fp cp old pk x
  let I (u : Memory) := (SlideMemory.Known (passed cp xs) u ∧ P u) ∧ SlideMemory.Known parked u
  let R (v : Memory) := SlideMemory.Known (childExit cp y) v ∧ Q v ∧ SlideMemory.Known parked v
  have head : Paid (seqs (transferTexts xs)) E (fun u => SlideMemory.Known (callerWords fp cp old pk x xs) u ∧ P u) I (prepFee xs) := by
    apply SlideInstall.keepPaid (prepare fp cp x xs hf sep legal unique) (Finset.subset_union_left.trans Finset.subset_union_left)
      (fun u h => ((known_append _ _ u).mp h.1).1)
    intro u v h fr out
    obtain ⟨pass,mem⟩ := (known_append _ _ _).mp out
    refine ⟨⟨pass,holdP fr h.2⟩,(known_append _ _ _).mpr ⟨mem,transport ?_ fr ((known_append _ _ _).mp h.1).2⟩⟩
    simp [prepArea,field,SlideDescriptors.bank]; omega
  have middle : Paid t E I R fee := by
    apply SlideInstall.keepPaid child (Finset.subset_union_right.trans Finset.subset_union_left)
      (fun _ h => h.1) (fun u v h fr out => ⟨out.1,out.2,transport saved fr h.2⟩)
  have tail : Paid (seqs (resumeTexts flag)) E R (fun v => SlideMemory.Known (callerExit fp old pk flag x y) v ∧ Q v)
      (if flag then 65 else 63) := by
    apply SlideInstall.keepPaid (resume flag fp cp old pk hf sep x y) Finset.subset_union_right
    · intro u h
      have data : SlideMemory.Known (childExit cp y++parked) u := (known_append _ _ _).mpr ⟨h.1,h.2.2⟩
      apply Journal.read (j := Journal.entry (childExit cp y++parked)) (fun _ hit => known_of_mem data hit)
      slide_read_sources
    · exact fun u v h fr out => ⟨out,holdQ fr h.2.1⟩
  rw [←codeAt t args xs flag eq]
  exact (SlideLink.paid (transferTexts xs) _ head (middle.seq tail)).widen (fun _ h => h) (fun _ h => h)
    (by unfold callFee; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInvoke
