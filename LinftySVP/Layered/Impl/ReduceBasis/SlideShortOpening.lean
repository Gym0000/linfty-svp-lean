import LinftySVP.Layered.Impl.ReduceBasis.SlideShortProjection

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open ArrayAudit (facts)
open SlideFrame (At Action)

def low : Low := ⟨0,0,0,0,0,0⟩
def zeroOps : Ops := [.const 4 0,.const 5 0,.const 6 0,.const 7 0,.const 8 0,.const 9 0]
def allocs : List Action := [SlideFrame.matrix 18 1 1,SlideFrame.matrix 19 0 1,SlideFrame.matrix 20 0 5]
def openingTexts := SlideCalls.enterNested::allocs.map Action.text
def openingArea (fp : ℕ) := Finset.Ico 4 10 ∪ SlideFrame.area fp

def openingOut {m d k qs} (l : Layout m d k qs) (B : Mat m d) :=
  [reg 3 l.fp,field l.fp 12 0,field l.fp 13 0,field l.fp 14 l.desc,field l.fp 15 l.data,field l.fp 16 0]++
    fixedFields l++[basis l.bp B]++low.regs

private theorem clearLow :
    Rule (Layered.block zeroOps) (Finset.Ico 4 10) [] low.regs := by
  apply Fragment.uniformBlock (det := by simp [zeroOps,Named.Op.lower])
  · intros; rfl
  · intro u _
    refine ⟨evalBlock_frame (by simp [zeroOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [low,Low.regs,SlideMemory.Known,reg,zeroOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

/-- Reset all six parkable registers and allocate exactly the three outer
matrices in the frame supplied by the standalone shortVia caller. -/
theorem opening {m d} (o : Oracle) (a : SlidePort.Args m d) (fp : ℕ) (hf : 257<fp) :
    Paid (seqs openingTexts) (openingArea fp) (Represents (facts (SlidePort.seed fp a .shortVia)))
      (Known (openingOut (canonical o a fp hf) a.basis)) 107 := by
  let l := canonical o a fp hf
  let h := SlidePort.fields fp a .shortVia
  let b := SlideFrame.beginAction
  let A := SlideFrame.actions allocs
  let data := basis l.bp a.basis
  let Keep (u : Memory) := data.Holds u ∧ Known low.regs u
  let P (s : Store) (u : Memory) := At fp s u ∧ Keep u
  have same (u v : Memory) (fr : SameOutside (SlideFrame.area fp) u v) (h₀ : Keep u) : Keep v := by
    have sep := l.basisStart
    change fp+96 ≤ l.bp at sep
    constructor
    · intro i
      apply Eq.trans (fr _ ?_) (h₀.1 i)
      change l.bp+i.val∉SlideFrame.area fp
      simp [SlideFrame.area,SlideFrame.regs,SlideCalls.frameWords,show ctl=256 from rfl]; omega
    · apply transport _ fr h₀.2
      simp [low,Low.regs,reg,SlideFrame.area,SlideFrame.regs,show ctl=256 from rfl]; omega
  have action (s : Store) (c : Action) (ok : c.ready s) :
      SlideSteps.Fragment c.text (openingArea fp) (P s) (P (c.eval s)) :=
    SlideCount.retain ((c.run fp hf s ok).weaken (P' := P s) (fun _ h => h.1) (fun _ => id))
      Finset.subset_union_right (fun u v before fr got => ⟨got,same u v fr before.2⟩)
  have reset : SlideSteps.Fragment (Layered.block zeroOps) (openingArea fp)
      (Represents (facts (SlidePort.seed fp a .shortVia))) (P h) := by
    apply SlideCount.retain (clearLow.weaken (P' := Represents (facts (SlidePort.seed fp a .shortVia)))
      (fun _ _ => trivial) (fun _ => id)) Finset.subset_union_left
    intro u v hu fr hz
    obtain ⟨hdr,mat⟩ := SlidePort.readEntry a .shortVia hf hu
    refine ⟨⟨(fr 3 (by decide)).trans hdr.pointer,hf,fun i z hit => (fr _ (by simp; omega)).trans (hdr.values i z hit)⟩,
      fun i => (fr _ (by change SlidePort.basisBase fp+i.val∉_; simp [SlidePort.basisBase]; omega)).trans (mat i),hz⟩
  have init : b.ready h := by simp [b,SlideFrame.beginAction,SlideFrame.actions,Action.ready,SlideCalls.frameWords]
  have enough : A.ready (b.eval h) := by
    refine (SlideInstall.initialized A ({0,1,5,11} : Finset ℕ) (b.eval h) ?_ (by decide)).1
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> apply SlideFrame.present_nat
    · exact (rfl : (b.eval h) 0=some (m : ℤ))
    · exact (rfl : (b.eval h) 1=some (d : ℤ))
    · exact (rfl : (b.eval h) 5=some (a.k : ℤ))
    · exact (rfl : (b.eval h) 11=some (l.up : ℤ))
  have run := (reset.seq (action h b init)).seq (action (b.eval h) A enough)
  have priced := SlideStraightCost.paid run (show SlideStraightCost.price (seqs openingTexts)=some 107 from rfl)
  apply priced.widen (fun _ h => h) _ le_rfl
  rintro v ⟨hdr,mat,regs⟩
  have fieldRead (s n : ℕ) (ok : (A.eval (b.eval h)) s=some (n : ℤ)) : (field fp s n).Holds v :=
    (scalar_holds ..).mpr (hdr.values s n ok)
  change Known _ v
  simp only [openingOut,fixedFields,List.cons_append,List.nil_append,known_cons] 
  exact ⟨(scalar_holds ..).mpr hdr.pointer,fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,
    fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,
    fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,fieldRead _ _ rfl,
    fieldRead _ _ rfl,mat,regs⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
