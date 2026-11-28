import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLPathCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost LLL Preprocessing FasterSVP.GDD26

theorem loopBound {m d p} (hp : 257<p) (B : Mat m d) (fuel : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ) :
    let l := LLL.layout p m d hp (fun _ => none)
    let q := tailLoop B fuel A U ops pk
    let h := active p m d fuel (ops+1) pk (width B)
    let done := active p m d 0 q.localOps q.peak (width B)
    Within loopCode (l.store h (initialData A U).grid) (l.store done (onlyU q.out)) (iterations hp B fuel A U ops pk) := by
  induction fuel generalizing A U ops pk with
  | zero =>
    intro l q h done
    let exit := Path.done (r := Port.reg 30) (body := body) (l.store h (initialData A U).grid)
      (l.publicStore _ _) 0 (by simp [h,active]) (by decide)
    exact ⟨exit.weaken (returnU hp (fun _ => none) _ U (fun _ _ => rfl)),le_rfl⟩
  | succ n ih =>
    intro l q h done
    let wb := width B
    let C := reduceSuffix A 0
    let V := updated A U
    let w := chargeWidth B A C V
    let paid := ops+arithmeticFee w
    let pk' := max pk w
    let t := reducedData A U
    let mid := tagged (active p m d (n+1) (paid+1) pk' wb) (LLLCache.tagValue C)
    let it := passSteps hp B A U n ops pk
    have prep := kernel (chargedPath hp (fun _ => none) B A U (n+1) (ops+1) pk)
    have numeric : Within chargedIteration (l.store h (initialData A U).grid) (l.store mid t.grid) it := by
      have eq : ops+1+arithmeticFee w=paid+1 := by dsimp [paid]; omega
      change Within chargedIteration (l.store h (initialData A U).grid)
        (l.store (tagged (active p m d (n+1) (ops+1+arithmeticFee w) pk' wb) (LLLCache.tagValue C)) t.grid) it at prep
      rw [eq] at prep; exact prep
    have tag : l.store mid t.grid (Port.reg 29).val=some (LLLCache.tagValue C : ℤ) := by simp [mid,tagged]
    have guard : l.store h (initialData A U).grid (Port.reg 30).val=some ((n+1 : ℕ) : ℤ) := by simp [h,active]
    cases hit : badPair C with
    | none =>
      have off : LLLCache.tagValue C=0 := by simp [LLLCache.tagValue,hit]
      let h' := active p m d 0 paid pk' wb
      have result : q=⟨V,paid,[],pk'⟩ := by simp only [q,tailLoop,show badPair (reduceSuffix A 0)=none from hit] <;> rfl
      have raw := Within.ofStraight (stopPath hp (fun _ => none) A U n paid pk' wb) (show SlideStraightCost.price onStop=some 3 from rfl)
      have stopped : Within onStop (l.store mid t.grid) (l.store h' (onlyU V)) 3 := by simpa only [mid,off] using raw
      have choose := Within.no (t := onHit) (by rw [off]; decide) tag (l.publicStore h' (onlyU V) ctl (by simp [temps])) stopped
      obtain ⟨pass,pc⟩ := numeric.seq choose
      let last := Path.done (r := Port.reg 30) (body := body) (l.store h' (onlyU V)) (l.publicStore _ _) 0 (by simp [h',active]) (by decide)
      let run := Path.more ((n+1 : ℕ) : ℤ) guard (by positivity) (l.publicStore _ _) pass last
      have fee : iterations hp B (n+1) A U ops pk=it+12 := by simp only [iterations,show badPair (reduceSuffix A 0)=none from hit]; rfl
      rw [fee]
      simp only [done,result]
      refine ⟨run,?_⟩
      change 3+(pass.budget.steps+3) ≤ it+12; omega
    | some pair =>
      obtain ⟨i,j⟩ := pair
      have pos := adjacent hit
      let A' := swap C i j
      let U' := swap V i j
      let h' := active p m d n (paid+1) pk' wb
      have result : q=tailLoop B n A' U' paid pk' := by simp only [q,tailLoop,show badPair (reduceSuffix A 0)=some (i,j) from hit] <;> rfl
      have raw := hitPaid hp (fun _ => none) A U n (paid+1) pk' wb i j hit
      have swapped : Within onHit (l.store mid t.grid) (l.store h' (initialData A' U').grid) (swapFee m d) := raw
      have choose := Within.yes (e := onStop) (by rw [pos.2]; exact_mod_cast (by have := pos.1; omega : 0<j.val)) tag swapped
      obtain ⟨pass,pc⟩ := numeric.seq choose
      obtain ⟨tail,tc⟩ := ih A' U' paid pk'
      let run := Path.more ((n+1 : ℕ) : ℤ) guard (by positivity) (l.publicStore _ _) pass tail
      have fee : iterations hp B (n+1) A U ops pk=it+4+swapFee m d+iterations hp B n A' U' paid pk' := by
        simp only [iterations,show badPair (reduceSuffix A 0)=some (i,j) from hit]; rfl
      rw [fee]
      simp only [done,result]
      refine ⟨run,?_⟩
      change 3+(pass.budget.steps+tail.budget.steps) ≤ _; omega

noncomputable def arraySteps {m d p} (hp : 257<p) (B : Mat m d) := 29+
  kernelSteps (startPath hp (fun _ => none) B)+
  iterations hp B (initialFuel B) B 1 (arithmeticFee (initialWidth B)) (initialWidth B)

/-- All matrices, including rank deficient and both actual kinds of slide LLL
operand. The instruction total is independent of the arrayFunded checker and
charges only the selected passes and swaps. The numeric leaves are startup
and each chargedIteration, with explicit control and copy prices. -/
theorem arrayPaid {m d p} (hp : 257<p) (B : Mat m d) :
    let l := LLL.layout p m d hp (fun _ => none)
    Paid LLL.arrayCode (LLL.owned p m d) (Represents (l.store (basicHeaders p m d) (bare B).grid))
      (fun v => LLL.decode p m d v=C5.lll B) (arraySteps hp B) := by
  intro l
  have prep := Within.ofStraight (preparePath l (bare B).grid p m d) (show SlideStraightCost.price LLL.prepare=some 29 from rfl)
  have start := kernel (startPath hp (fun _ => none) B)
  have body := loopBound hp B (initialFuel B) B 1 (arithmeticFee (initialWidth B)) (initialWidth B)
  exact ((prep.seq (start.seq body)).paid (SlideBudget.lllFragment hp B) fun _ pre => pre).widen
    (fun _ => id) (fun _ => id) (by unfold arraySteps; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
