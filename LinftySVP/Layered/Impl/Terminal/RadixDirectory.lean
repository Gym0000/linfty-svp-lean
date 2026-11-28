import LinftySVP.Layered.Impl.Terminal.RadixDrive

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
open Algorithm Structured Kit Termination Search.Terminal

def sortLoads : List Load := [(148,14),(149,31),(150,30),(160,33)]
def openOps : Ops := [.add 160 160 Machine.one,.const 151 1,.sub 153 160 151]
def header := loads sortLoads++openOps
def footer := Machine.saveSlot Machine.Slot.records 148 ++ Machine.saveSlot Machine.Slot.radixTemp 149
def headerRegs := loadWrites sortLoads ∪ {151,153,160}
def changed (s a b n : ℕ) := headerRegs ∪ buffers a b n ∪ {245,s+14,s+31}
def fuel (n rounds : ℕ) := (29*n+22)*rounds+24

private theorem start {s a b n p : ℕ} {m : Memory} (sp : m 244=s) (low : 257 < s) (a₀ : m (s+14)=a)
    (b₀ : m (s+31)=b) (size : m (s+30)=n) (modulus : m (s+33)=p)
    (zero : m 240=0) (one : m 241=1) (two : m 242=2) :
    let u := evalBlock header m
    RawPath (block header) m u 15 ∧ SameOutside headerRegs m u ∧ Bank a b n p 1 u ∧ u 153=(p : ℤ) := by
  let x := evalBlock (loads sortLoads) m
  have valid : ∀ e ∈ sortLoads, e.1.val≠244 ∧ e.1.val≠245 := by
    intro e h; simp only [sortLoads,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨f,fields⟩ := loaded sortLoads m sp low valid (by decide)
  have regs := block_frame (D := {151,153,160}) openOps x (by decide)
  have a' : x 148=a := (fields (148,14) (by decide)).trans a₀
  have b' : x 149=b := (fields (149,31) (by decide)).trans b₀
  have n' : x 150=n := (fields (150,30) (by decide)).trans size
  have p' : x 160=p := (fields (160,33) (by decide)).trans modulus
  have one' : x 241=1 := (f 241 (by decide)).trans one
  refine ⟨raw_block _ _ (by decide),?_,?_,?_⟩ <;> rw [header,Merge.Signed.eval_append]
  · exact f.union_trans regs
  · refine ⟨(regs 148 (by decide)).trans a',(regs 149 (by decide)).trans b',(regs 150 (by decide)).trans n',?_,?_,
      ((f.union_trans regs) 240 (by decide)).trans zero,(regs 241 (by decide)).trans one',((f.union_trans regs) 242 (by decide)).trans two⟩
    all_goals change evalBlock openOps x _=_
    all_goals simp [openOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,p',one']
  · change evalBlock openOps x 153=_
    simp [openOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,p',one']

private theorem finish {s a b : ℕ} {m : Memory} (sp : m 244=s) (low : 257 < s) (source : m 148=a) (dest : m 149=b) :
    let u := evalBlock footer m
    RawPath (block footer) m u 6 ∧ SameOutside ({245,s+14,s+31}:Finset ℕ) m u ∧ u (s+14)=(a : ℤ) ∧ u (s+31)=(b : ℤ) := by
  have e (i z : ℕ) (hi : i≤256) : i≠s+z := by omega
  have g (i z : ℕ) (hi : i≤256) : s+z≠i := by omega
  refine ⟨raw_block _ _ (by decide),evalBlock_frame ?_,?_⟩
  all_goals simp (disch := omega) [footer,Machine.saveSlot,evalBlock,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,
    Finsupp.update_apply,sp,source,dest,(by omega),(by omega),e,g] <;> (repeat' split) <;> omega

theorem sort_records (xs : List Radix.Record) {m : Memory} {s a b p : ℕ} (low : 257 < s)
    (capA : s+44 ≤ a) (capB : s+44 ≤ b) (sep : Separate a b xs.length) (data : Pairs m a xs)
    (sp : m 244=s) (sa : m (s+14)=a) (sb : m (s+31)=b) (count : m (s+30)=xs.length)
    (modulus : m (s+33)=p) (zero : m 240=0) (one : m 241=1) (two : m 242=2) :
    ∃ (u : Memory) (k src dst : ℕ), RawPath Machine.sortRecords m u k ∧ k ≤ fuel xs.length p.size ∧
      SameOutside (changed s a b xs.length) m u ∧ Sides a b src dst ∧
      u (s+14)=(src : ℤ) ∧ u (s+31)=(dst : ℤ) ∧ Pairs u src (Radix.rounds p.size xs) := by
  obtain ⟨head,f,bank,guard⟩ := start sp low sa sb count modulus zero one two
  have input := data.keep (fun j lo _ => f _ (fun h => by
    have bound := Finset.mem_range.mp ((by decide : headerRegs ⊆ Finset.range 257) h); omega))
  obtain ⟨v,k,x,y,loop,bnd,g,sides,src,dst,sorted⟩ := rounds_loop xs p a b (by omega) (by omega) sep 0 p.size a b _
    (by omega) (Or.inl ⟨rfl,rfl⟩) (by simpa using bank) (by simpa using guard) input
  have kept := f.union_trans g
  have sp' : v 244=s := (g 244 (by simp [buffers,roundRegs,Finset.mem_Ico,show ctl=256 by rfl]; omega)).trans
    ((f 244 (by decide)).trans sp)
  obtain ⟨end_,h,src',dst'⟩ := finish sp' low src dst
  have bound : s+44 ≤ x := by rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  exact ⟨_,_,x,y,head.seq (loop.seq (end_.seq (.skip _))),by unfold fuel; omega,kept.union_trans h,sides,src',dst',
    sorted.keep (fun j lo _ => h _ (by simp; omega))⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
