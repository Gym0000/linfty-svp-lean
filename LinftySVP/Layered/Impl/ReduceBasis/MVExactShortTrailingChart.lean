import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds
open private ShortBank.shifted from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedPlacement
open private PointerChart.reachedCheck from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerTable

theorem trailing {C P : Program} {T : Table} {s : State} {fp base} (hi : 257<fp)
    (quiet : P.all ShortBank.quiet=true) (test : VisitAccess.verifyRows (guarded T) 0 C=true)
    (tail : ∀ j, P[base+j]?=(C[j]?).map (relocate base)) (pc : s.pc=base)
    (entry : Row.Holds fp (T 0) s.mem) (k : ℕ) : AtSteps P k s indirect := by
  let I (p : ℕ) (m : Memory) := ∃ j, p=base+j ∧ Row.Holds fp (T j) m
  have found {j o} (hit : P[base+j]?=some o) : ∃ i, C[j]?=some i ∧ relocate base i=o := by
    rw [tail] at hit
    exact Option.map_eq_some_iff.mp hit
  have next {p m i} (h : I p m) (hit : P[p]?=some i) : ptrHigh m i ∧ I (i.exec p m).1 (i.exec p m).2 := by
    obtain ⟨j,rfl,h⟩ := h
    obtain ⟨raw,fetch,rfl⟩ := found hit
    obtain ⟨fixed,kept⟩ := step_checked T hi h raw (PointerChart.reachedCheck test h fetch)
    obtain ⟨pc',mem'⟩ := ShortBank.shifted raw base j m
    exact ⟨by cases raw <;> exact fixed,_,pc',mem' ▸ kept⟩
  exact indirectOfInvariant (I := I) quiet ⟨0,by simpa using pc,entry⟩ (fun _ h hit => next h hit) k

/-- Three consecutive physical pieces. The witness for either completed
prefix may use its own window. The suffix table covers every subsequent fetch. -/
theorem atCut {a b c t u v z fp w₁ w₂ k n} {chart : Table}
    (equiv : Grid.Link.Equiv (.seq a (.seq b c)) t)
    (quiet : (fragment ctl (lowered t) 0).all ShortBank.quiet=true)
    (hi : 257<fp) (one : Steps w₁ a u v k) (fixedA : PlacedFixed a u k)
    (two : Steps w₂ b v z n) (fixedB : PlacedFixed b v n)
    (ok : VisitAccess.verifyRows (guarded chart) 0 (fragment ctl (lowered c) 0)=true)
    (after : Row.Holds fp (chart 0) z) (fuel : ℕ) :
    AtSteps (fragment ctl (lowered t) 0) fuel (⟨0,u,false,0,0⟩ : State) indirect := by
  let P := fragment ctl (lowered t) 0
  let s : State := ⟨0,u,false,0,0⟩
  have placed : At P s.pc (fragment ctl (lowered (.seq a (.seq b c))) s.pc) :=
    (equiv 0).symm ▸ At.self P
  obtain ⟨x,mx,px,onx,go⟩ := one s rfl
  have right : At P x.pc (fragment ctl (lowered (.seq b c)) x.pc) := px ▸ placed.second
  obtain ⟨y,my,py,ony,gy⟩ := two x mx
  have run₂ := (gy P (onx rfl) right.first (x.pc+(lowered b).size) le_rfl).run
  let init := fragment ctl (lowered a) 0++fragment ctl (lowered b) (lowered a).size
  have endPc : y.pc=init.length := by simpa [init,s,px] using py
  have suffix : P=init++(fragment ctl (lowered c) 0).map (relocate init.length) := by
    dsimp only [P,init]
    rw [←equiv 0]
    simp only [Grid.Link.fragment_seq,Nat.zero_add,List.length_append,fragment_length,List.append_assoc,
      ←fragment_relocate,Nat.add_zero]
  have tail (j) : P[init.length+j]?=((fragment ctl (lowered c) 0)[j]?).map (relocate init.length) := by
    rw [suffix,List.getElem?_append_right (by omega)]
    simp
  intro j hj x' hx live i fetch
  by_cases first : j<k
  · exact fixedA s rfl rfl P placed.first j first x' hx live i fetch
  · rw [show j=k+(j-k) by omega,run_add,((go P rfl placed.first (s.pc+(lowered a).size) le_rfl).run),PMF.pure_bind] at hx
    by_cases second : j-k<n
    · exact fixedB x mx (onx rfl) P right.first (j-k) second x' hx live i fetch
    · rw [show j-k=n+(j-k-n) by omega,run_add,run₂,PMF.pure_bind] at hx
      exact trailing hi quiet ok tail endPc (my ▸ after) (j-k-n+1) (j-k-n) (by omega) x' hx live i fetch

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
