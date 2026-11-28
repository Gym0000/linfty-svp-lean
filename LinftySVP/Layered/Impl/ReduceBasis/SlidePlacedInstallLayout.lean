import LinftySVP.Layered.Impl.ReduceBasis.SlideFieldTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideInstall (fullChange changedBasis projectedBasis tailChange embedded bufferStart)
open SlideFrame (Action)

structure Layout (m d : ℕ) where
  fp : ℕ
  bp : ℕ
  zp : ℕ
  dst : ℕ
  high : 257<fp
  basisHigh : 257<bp
  coeffHigh : 257<zp
  outHigh : 257<dst
  basisEnd : bp+2*(m*d) ≤ fp
  coeffEnd : zp+d ≤ fp
  outEnd : dst+2*(d*d) ≤ fp

def Layout.base {m d} (l : Layout m d) := l.fp+96
def Layout.work {m d} (l : Layout m d) := bufferStart l.base m d

def inputFields {m d} (l : Layout m d) (rp wp cnt : ℕ) : List (ℕ × ℕ) :=
  [(0,m),(1,d),(2,l.bp),(4,l.zp),(10,l.dst),(11,l.base),(14,rp),(15,wp),(16,cnt)]
def activeFields {m d} (l : Layout m d) (rp wp cnt : ℕ) : List (ℕ × ℕ) :=
  [(0,m),(1,d),(2,l.bp),(4,l.zp),(10,l.dst),(11,l.work),(12,0),(13,0),(14,rp),(15,wp),(16,cnt),(17,0),
   (18,d-1),(19,l.base),(20,fullChange l.base d),(21,changedBasis l.base d),(22,projectedBasis l.base m d),
   (23,tailChange l.base m d),(24,embedded l.base m d),(41,1)]
def fields {m d} (l : Layout m d) (xs : List (ℕ × ℕ)) := reg 3 l.fp::SlideFrame.memoryFields l.fp xs
def activeWords {m d} (l : Layout m d) (rp wp cnt : ℕ) :=
  [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 4 l.zp,field l.fp 10 l.dst,
   field l.fp 11 l.work,field l.fp 12 0,field l.fp 13 0,field l.fp 14 rp,field l.fp 15 wp,field l.fp 16 cnt,
   field l.fp 17 0,field l.fp 18 (d-1),field l.fp 19 l.base,field l.fp 20 (fullChange l.base d),
   field l.fp 21 (changedBasis l.base d),field l.fp 22 (projectedBasis l.base m d),
   field l.fp 23 (tailChange l.base m d),field l.fp 24 (embedded l.base m d),field l.fp 41 1]
def workArea {m d} (l : Layout m d) (endAt : ℕ) := SlideDescriptors.bank ∪ Finset.Ico l.fp (l.fp+80) ∪ Finset.Ico l.base endAt
def plan := SlideFrame.actions SlideInstall.allocations

macro "placed_install_bounds" l:ident : tactic => `(tactic|
  (have := Layout.high $l; have := Layout.basisHigh $l; have := Layout.coeffHigh $l; have := Layout.outHigh $l
   have := Layout.basisEnd $l; have := Layout.coeffEnd $l; have := Layout.outEnd $l
   try simp only [workArea,Layout.base,Layout.work,fullChange,changedBasis,projectedBasis,tailChange,embedded,bufferStart,
     SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   omega))

theorem planPaid {m d} (l : Layout m d) (rp wp cnt : ℕ) :
    PaidRule plan.text (SlideDescriptors.bank ∪ Finset.Ico l.fp (l.fp+80))
      (fields l (inputFields l rp wp cnt)) (activeWords l rp wp cnt) 195 := by
  let h := SlideFrame.table (inputFields l rp wp cnt)
  have valid : plan.ready h := SlideInstall.allocationReady m d l.base rfl rfl rfl
  have gives : ∀ b∈activeFields l rp wp cnt, plan.eval h b.1=some (b.2 : ℤ) := by
    intro b hit
    simp only [activeFields,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have ok : ∀ i∈SlideInstall.mask ∅ plan, i<80 := by
    have test : SlideInstall.mask ∅ plan ⊆ Finset.range 80 := by decide
    exact fun i hi => Finset.mem_range.mp (test hi)
  have result := plan.fields l.fp l.high (inputFields l rp wp cnt) (activeFields l rp wp cnt) valid gives
  exact SlideStraightCost.paid (SlideCount.retain result (plan.localArea l.fp ok) (fun _ _ _ _ h => h))
    (show SlideStraightCost.price plan.text=some 195 from rfl)

def compactPrepTexts := [SlideWorkspace.get 1 50,SlideWorkspace.get 4 51,SlideWorkspace.get 19 52]
def compactArea {m d} (l : Layout m d) := SlideDescriptors.bank ∪ Finset.Ico l.base (fullChange l.base d)

macro "placed_install_reads" l:ident : tactic => `(tactic|
  (try dsimp only [fields,SlideFrame.memoryFields,activeFields,List.map_cons,List.map_nil,Prod.fst,Prod.snd]
   slide_read_sources
   all_goals first | (apply (park_scalar ..).mpr; placed_install_bounds $l)
                   | (apply parkCoeff; intro _ _ _; placed_install_bounds $l)))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· placed_install_reads l); (· intro i hi; simp [E,compactArea,SlideDescriptors.bank] at *; omega)))
theorem compact {m d} (l : Layout m d) (z : Coeff d) (rp wp cnt : ℕ) :
    let ctx := activeWords l rp wp cnt++[coeff l.zp z]
    Paid (seqs (compactPrepTexts++[Completion.code])) (compactArea l) (SlideMemory.Known ctx)
      (fun v => Columns.Stored v l.base (C5.completion z)) (9+Completion.stepBound d (Completion.magnitude z).size) := by
  intro ctx
  let E := compactArea l
  let pre := [reg 50 d,reg 51 l.zp,reg 52 l.base,coeff l.zp z]
  have args : PaidRule (seqs compactPrepTexts) E ctx pre 9 := by
    apply SlideStraightCost.paid (ok := rfl)
    apply beginRule
    apply advance (loadField l.fp 1 d 50 l.high)
    · slide_read_sources
    · intro i hi; simp [E,compactArea,SlideDescriptors.bank] at *; omega
    stp advance (loadField l.fp 4 l.zp 51 l.high)
    stp advance (loadField l.fp 19 l.base 52 l.high)
    exact finishRule (by placed_install_reads l)
  have done := SlideInstall.keepPaid (SlideInstall.completion z l.zp l.base l.coeffHigh (by placed_install_bounds l))
    (E := E) (by intro i hi; simp [E,compactArea,Completion.writes,fullChange,SlideDescriptors.bank,show ctl=256 from rfl] at *; omega)
    (P' := SlideMemory.Known pre) (by intro u h; exact ⟨(scalar_holds ..).mp h.1,(scalar_holds ..).mp h.2.1,
      (scalar_holds ..).mp h.2.2.1,h.2.2.2.1⟩) (fun _ _ _ _ h => h)
  exact (SlideLink.paid compactPrepTexts _ args (done.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl))).widen
    (fun _ h => h) (fun _ h => h) (by omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
