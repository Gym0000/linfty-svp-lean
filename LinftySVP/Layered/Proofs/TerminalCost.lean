import LinftySVP.Layered.Proofs.PhaseCostBasic

/-! Bound all terminal reports and the work-abort return using the remaining reservation. -/

noncomputable section

namespace LinftySVP.Layered.Main
open Algorithm Model PhaseCosts Preprocessing.ClosureB07Polynomial

private theorem scan_ops {n : ℕ} {B : RationalBasis n} (fee : ℕ)
    (ps : List (Vec n × Vec n)) (left : ℕ) (best : Candidate B) :
    (terminalScan fee ps left best).OpsLe (2*(left-(left-ps.length*fee))+2*fee+3) := by
  induction ps generalizing left best with
  | nil =>
    apply ops_mono (costed_ops 3 _)
    omega
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    rw [terminalScan, guardWork_def]
    by_cases h : fee ≤ left
    · rw [ite_eq_left h]
      apply ops_mono (Comp.opsLe_pay (2*fee) (ih (left-fee) (update best (x-y))))
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · rw [ite_eq_right h]
      exact ops_mono (costed_ops (2*fee+3) _) (by omega)

private theorem bind_support {α β : Type*} {c : Comp α} {f : α → Comp β} {o : β × ℕ}
    (ho : o ∈ (c.bind f).dist.support) :
    ∃ x ∈ c.dist.support, ∃ y ∈ (f x.1).dist.support, o = (y.1,x.2+y.2) := by
  obtain ⟨x,hx,hm⟩ := (PMF.mem_support_bind_iff _ _ _).mp ho
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  exact ⟨x,hx,y,hy,rfl⟩

private theorem fold_credit {α β : Type*} (P : α → ℕ) (body : α → β → Comp α)
    (h : ∀ v g o, o ∈ (body v g).dist.support → o.2+P o.1 ≤ P v)
    (gs : List β) (start : Comp α) {K : ℕ}
    (hs : ∀ o ∈ start.dist.support, o.2+P o.1 ≤ K) :
    ∀ o ∈ (gs.foldl (fun acc g => acc.bind (fun v => body v g)) start).dist.support,
      o.2+P o.1 ≤ K := by
  induction gs generalizing start with
  | nil => exact hs
  | cons g gs ih =>
    apply ih
    intro o ho
    obtain ⟨x,hx,y,hy,rfl⟩ := bind_support ho
    have ha := hs x hx
    have hb := h x.1 g y hy
    change x.2+y.2+P y.1 ≤ K
    omega

private def credit {n : ℕ} {B : RationalBasis n} (v : SearchResult B × ℕ) : ℕ :=
  5*v.2 + (if v.1.stop.isSome then 0 else 3)

private theorem group_credit {n : ℕ} {B : RationalBasis n} {fee setup : ℕ}
    (hfee : 3 ≤ fee) (hsetup : fee ≤ setup)
    (ps : List (Vec n × Vec n)) (v : SearchResult B) (left : ℕ)
    (o : (SearchResult B × ℕ) × ℕ)
    (ho : o ∈ (if v.stop.isSome then Comp.pure (v,left) else
      match guardWork left setup with
      | .error e => costed 3 (⟨v.best,some e⟩,0)
      | .ok rem => Comp.pay setup (mapC (fun out => (out,rem-ps.length*fee))
          (terminalScan fee ps rem v.best))).dist.support) :
    o.2+credit o.1 ≤ credit (v,left) := by
  by_cases hs : v.stop.isSome = true
  · rw [ite_eq_left hs] at ho
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
    exact Nat.zero_add _ |>.le
  · rw [ite_eq_right hs, guardWork_def] at ho
    by_cases ha : setup ≤ left
    · rw [ite_eq_left ha] at ho
      let rem := left-setup
      let next := rem-ps.length*fee
      change o ∈ (Comp.pay setup (mapC (fun out => (out,next))
        (terminalScan fee ps rem v.best))).dist.support at ho
      obtain ⟨t,ht,u,hu,rfl⟩ := bind_support ho
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht
      obtain ⟨w,hw,y,hy,rfl⟩ := bind_support hu
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
      have count := scan_ops fee ps rem v.best w hw
      have hnext : next ≤ rem := Nat.sub_le _ _
      have hrem : rem+setup = left := Nat.sub_add_cancel ha
      have hexit : (if w.1.stop.isSome then 0 else 3) ≤ 3 := by split <;> decide
      simp only [credit, hs, Nat.add_zero]
      change setup+w.2+(5*next+(if w.1.stop.isSome then 0 else 3)) ≤ 5*left+3
      change w.2 ≤ 2*(rem-next)+2*fee+3 at count
      omega
    · rw [ite_eq_right ha] at ho
      change o ∈ (Comp.pay 3 (Comp.pure ((⟨v.best,some .work⟩ : SearchResult B),0))).dist.support at ho
      rw [Comp.dist_pay_pure] at ho
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
      simp [credit, hs]

private theorem terminal_with_ops {n : ℕ} {B : RationalBasis n} (fee work : ℕ)
    (hfee : 3 ≤ fee) (d : GridData n) (z : Vec n)
    (xs ys : List (Vec n)) (best : Candidate B) :
    (terminalWith fee work d z xs ys best).OpsLe (5*work+3) := by
  let start := (1+xs.length+ys.length)*fee
  unfold terminalWith
  dsimp only
  rw [guardWork_def]
  by_cases hs : start ≤ work
  · rw [ite_eq_left hs]
    let rem := work-start
    refine ops_mono (Comp.opsLe_pay start (map_ops Prod.fst (K := 5*rem+3) ?_)) ?_
    · intro out ho
      refine (Nat.le_add_right out.2 (credit out.1)).trans ?_
      revert out
      apply fold_credit credit
      · rintro ⟨v,left⟩ g o hg
        let L := Moments.OccurrenceList.ofList xs
        let R := Moments.OccurrenceList.ofList ys
        let l := (Search.Terminal.leftIds g).length
        let r := (Search.Terminal.rightIds g).length
        let H := Search.Terminal.threshold n
        let factor := if l+r ≤ H then 1+l*r else 1+2^n+l+r
        have hfactor : 0 < factor := by dsimp only [factor]; split <;> positivity
        let pairs := Search.Terminal.groupReports L R (inside d.ell) H g
        let vals := pairs.map (fun ij => (L.value ij.1,R.value ij.2))
        apply group_credit hfee (Nat.le_mul_of_pos_left fee hfactor) vals v left o
        dsimp only [vals]
        rw [List.length_map]
        exact hg
      · intro o ho
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp ho
        change 0+(5*rem+3) ≤ 5*rem+3
        exact Nat.zero_add _ |>.le
    · change start+(5*rem+3) ≤ 5*work+3
      omega
  · rw [ite_eq_right hs]
    exact ops_mono (costed_ops 3 _) (Nat.le_add_left ..)

theorem terminalCost_holds : ForReductions fun r => ReportWordsBound r → PhaseCost r .terminal := by
  intro r _ _
  have all := (work_cap_exp.mulPoly (Poly.constant 5)).add Input.positive (Exp.ofPoly (Poly.constant 3))
  obtain ⟨C,k,h⟩ := all
  refine ⟨C,k,?_⟩
  intro a ell he job kind reached
  cases job <;> try cases kind
  rename_i d z xs ys b
  have fee : 3 ≤ overhead a.n a.S := by
    change 3 ≤ Implementation.ClosureThreshold.price a.n a.S
    rw [Implementation.ClosureThreshold.price_eq]
    exact (show 3 ≤ 10^60 by decide).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by have := a.positive; omega)))
  change (terminal d z xs ys b).OpsLe _
  exact ops_mono (terminal_with_ops _ _ fee d z xs ys b)
    ((Nat.add_le_add_right (Nat.mul_comm 5 (Wcap a.n a.S)).le 3).trans (h a))

end LinftySVP.Layered.Main
