import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitWordChartV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
open Algorithm Structured Kit ArrayKernel VisitAccess
open private ShortBank.operandCost from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReadAgreement
local notation "installProgram" => VisitRanges.program

private theorem afterGuard : soon installProgram 73 4 215=true := by decide +kernel

private theorem untagged {n i : ℕ} (h : n<2^257) (hi : 258 ≤ i) : n.testBit i=false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 257 ≤ i)))

structure Specials (X : ℕ) (s : State) : Prop where
  pointers : ∀ j z, z∈(run installProgram j s).support → ∀ o, installProgram[z.pc]?=some o →
    (∀ d p, o=.load d p → 258≤z.mem p) ∧ (∀ p d, o=.store p d → 258≤z.mem p)
  allocation : ∀ j z, z∈(run installProgram j s).support → z.pc=43 → bits (z.mem 152)≤X
  counter : ∀ j z, z∈(run installProgram j s).support → z.pc=212 → 0≤z.mem 73
  square : ∀ j z, z∈(run installProgram j s).support → z.pc=252 → bits (z.mem 58)≤X

private theorem dataWord {pc u o X T} (h : Fits X T (tags pc) u) (small : (tags pc).pending<2^257)
    (want : needed pc (tags pc) o=true) (cost : instructionCost u o≤T)
    (pointers : ∀ d p, o=.load d p → 258≤u p)
    (alloc : pc=43 → bits (u 152)≤X) : extra X u o := by
  have read (i : ℕ) (hit : u i∈operands u o) (clear : (tags pc).pending.testBit i=false) : bits (u i)≤X :=
    ((h i).1 clear).resolve_right (by have := ShortBank.operandCost u o _ hit; omega)
  cases o <;> try trivial
  case load d p =>
    exact read _ (by simp [operands]) (untagged small (show 258 ≤ (u p).toNat by have := pointers d p rfl; omega))
  case store p v =>
    rcases (by simpa only [needed,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] using want :
      (tags pc).pending.testBit v=false ∨ pc=43 ∧ v=152) with clear|⟨site,rfl⟩
    · exact read v (by simp [operands]) clear
    · exact alloc site

theorem runWords {H W X T u} (initial : ∀ i, bits (u i)≤X ∨ T<bits (u i))
    (slack : W+3≤X) (facts : Specials X (⟨0,u,false,0,0⟩ : State))
    (bounds : Anytime installProgram (⟨0,u,false,0,0⟩ : State) (WordRAM.Compiler.InstructionBounds H W))
    (cash : Anytime installProgram (⟨0,u,false,0,0⟩ : State) (fun m o => instructionCost m o≤T)) :
    Anytime installProgram (⟨0,u,false,0,0⟩ : State) (operandBound X) := by
  let s : State := ⟨0,u,false,0,0⟩
  have start : Fits X T (tags 0) u := by rw [zeroTags]; simpa [Fits] using initial
  have inv := invariant (P := installProgram) (s := s) (I := fun pc m => Fits X T (tags pc) m) VisitRanges.quiet start (by
    intro j z reach live h o hit
    obtain ⟨small,want,advance,branch⟩ := wordRow hit
    have ptr := facts.pointers j z reach o hit
    have ext := dataWord h small.1 want (cash j z reach live o hit) ptr.1 (facts.allocation j z reach)
    have advanceMem := storedStep h o (bounds j z reach live o hit) slack ext (fun r v op =>
      untagged small.2 (show 258 ≤ (z.mem r).toNat by have := ptr.2 r v op; omega)) (pc := z.pc)
    by_cases jump : ∃ r d, o=.jmpPos r d
    · obtain ⟨r,d,rfl⟩ := jump
      change Fits X T (tags (if 0<z.mem r then d else z.pc+1)) z.mem
      split
      · exact fitsJoin advanceMem (branch r d rfl)
      · exact fitsJoin advanceMem advance
    · have eq : (o.exec z.pc z.mem).1=z.pc+1 := by
        cases o <;> first | rfl | (exfalso; exact jump ⟨_,_,rfl⟩) | (have b := List.all_eq_true.mp VisitRanges.quiet _ (List.mem_of_getElem? hit); contradiction)
      rw [eq]
      exact fitsJoin advanceMem advance)
  intro j z reach live o hit
  have h := inv j z reach
  have small := (wordRow hit).1
  have want := (wordRow hit).2.1
  have raw := bounds j z reach live o hit
  have cost := cash j z reach live o hit
  have ext := dataWord h small.1 want cost (facts.pointers j z reach o hit).1 (facts.allocation j z reach)
  cases o <;> simp only [operandBound,operands,List.mem_cons,List.not_mem_nil,or_false,WordRAM.Compiler.InstructionBounds] at raw ⊢
  case jmpPos r d =>
    intro a ha; subst a
    simp only [needed,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at want
    rcases want with ((clear|look)|⟨site,rfl,rfl⟩)|⟨site,rfl⟩
    · have pay := ShortBank.operandCost z.mem (.jmpPos r d) _ (by simp [operands] : z.mem r∈_)
      exact ((h r).1 clear).resolve_right (by omega)
    · exact (jumpWidth VisitRanges.quiet bounds reach live hit look).trans (by omega)
    · by_cases pos : 0<z.mem 73
      · have next := oneMore reach live (.jmpPos 73 215) hit VisitRanges.quiet
        have atPc : (deterministicState z (.jmpPos 73 215)).pc=215 := by change (if _ then _ else _)=_; simp [pos]
        exact (seenSoon VisitRanges.quiet bounds 73 4 next rfl (by rw [atPc]; exact afterGuard)).trans (by omega)
      · have zero := facts.counter j z reach site
        simp [show z.mem 73=0 by omega,bits,FasterSVP.RAM.bits]
    · exact facts.square j z reach site
  all_goals simp only [extra] at ext
  all_goals intro x hx
  all_goals first | contradiction | (subst x; omega) | (rcases hx with rfl|rfl <;> omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitWords
