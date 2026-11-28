import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumRelaxDecision
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCompare

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

/-- Writing the tag does not inspect the preceding tag or the unused payload.
The source vector is below the tag, and the payload starts one word later. -/
def tagCopy (src : R) := seqs [op (.store Relax.slot two),op (.add Relax.old Relax.slot one),copyZ Relax.old src]

theorem tagCopyU {d} (src : R) (sh : 120 ≤ src.val) (ne : src.val≠Relax.old.val) (z : Coeff d) (dp k : ℕ) (high : 257<dp) (sep : dp+d≤k) :
    Runs (tagCopy src) (fun a => a Relax.slot.val=(k : ℤ) ∧ a src.val=(dp : ℤ) ∧ a rank.val=(d : ℤ) ∧
      Literals a ∧ CoeffAt a dp z) := by
  apply Runs.family
  intro a h
  obtain ⟨b,tag,ab,_⟩ := Path.run (storeU Relax.slot two k 2) a (fun j => ⟨(h j).1,(h j).2.2.2.1.2.2⟩)
  have rg j (r : R) := ab j r.val (by have := r.isLt; simp; omega)
  have litB j : Literals (b j) := ⟨(rg j zero).trans (h j).2.2.2.1.1,(rg j one).trans (h j).2.2.2.1.2.1,
    (rg j two).trans (h j).2.2.2.1.2.2⟩
  have vec j : CoeffAt (b j) dp z := by
    obtain h0|⟨_,vals⟩ := (h j).2.2.2.2
    · omega
    · exact Or.inr ⟨high,fun i => (ab j _ (by have := i.isLt; simp; omega)).trans (vals i)⟩
  obtain ⟨c,ptr,bc,addr⟩ := Path.run (addWordU Relax.old Relax.slot one k 1) b
    (fun j => ⟨(rg j Relax.slot).trans (h j).1,(litB j).2.1⟩)
  let P (a : Memory) := a Relax.old.val=((k+1 : ℕ) : ℤ) ∧ a src.val=(dp : ℤ) ∧ a rank.val=(d : ℤ) ∧
    Literals a ∧ CoeffAt a dp z
  have copied := UniformPreparedVector.copyZU Relax.old src (k+1) dp z (by omega) (by decide) sh
    (Or.inr high) (Or.inr (Or.inl (by omega))) P (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2.1)
    (fun _ h => h.2.2.2.1) (fun _ h => h.2.2.2.2)
  obtain ⟨v,cp,_,_⟩ := Path.run copied c (fun j => ⟨by simpa using addr j,
    (bc j _ (by simpa using ne)).trans ((rg j src).trans (h j).2.1),
    (bc j _ (by decide)).trans ((rg j rank).trans (h j).2.2.1),
    local_literals ((bc j).mono (by decide : _⊆locals 191)) (litB j),(vec j).bank (bc j) (by decide)⟩)
  exact ⟨_,tag.seq (ptr.seq (cp.seq (Path.skip _)))⟩

structure CommitInput {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb : ℕ) (a : Memory) : Prop where
  input : Relax.Input B t x y lo A p s tp xp yp dp tb a
  vec : CoeffAt a dp (x+y)
  decision : Relax.Decision B t (C5.score B t (x+y)) A tb (C5.parity (x+y)) a
  value : Rational.Pair a 188 (C5.score B t (x+y))

theorem CommitInput.keepComparison {m d B t x y lo A p s tp xp yp dp tb a b}
    (h : @CommitInput m d B t x y lo A p s tp xp yp dp tb a) (f : SameOutside {47, 48, 49} a b) :
    CommitInput B t x y lo A p s tp xp yp dp tb b :=
  ⟨h.input.keep (f.mono ((show {47, 48, 49} ⊆ Relax.registers by decide).trans Finset.subset_union_left)),
    h.vec.bank f (by decide), h.decision.keep f (by decide) (by decide) (by decide),
    keepPair f (by decide) (by decide) h.value⟩

theorem commitU {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb : ℕ) (lay : Relax.Placement B p s tp xp yp dp tb) :
    Fragment Relax.commitCode (Relax.commitWrites B t lo A (x+y) tb) (CommitInput B t x y lo A p s tp xp yp dp tb)
      (fun v => Slots.At (Relax.resultTable B t lo A (x+y)) tb v) := by
  let z := x+y
  let q := C5.score B t z
  let i := C5.parity z
  let P := CommitInput B t x y lo A p s tp xp yp dp tb
  have st : Runs Relax.commitCode P := by
    apply Runs.branch (z := if Relax.eligible B t q A i then 1 else 0) (fun _ h => h.decision.improves)
    · intro on
      have ix : i<A.size := by
        by_contra no
        simp [Relax.eligible,no] at on
      let k := Slots.atIndex tb d i
      have sep : dp+d≤k := lay.table.trans (Nat.le_add_right ..)
      have liveStore : Runs Relax.store P := (tagCopyU trial (by decide) (by decide) z dp k lay.above sep).weaken
        (fun a h => ⟨h.decision.location ix,h.input.dest,h.input.prices.matrix.columns,h.input.prices.literals,h.vec⟩)
      apply Runs.qlt Relax.q Relax.lo q lo (by decide) (by decide) (by decide) (by decide)
        (fun _ h => h.value) (fun _ h => h.input.lower) (fun _ _ h f => h.keepComparison f)
        (fun _ => skipRuns P) (fun _ => liveStore)
    · intro _; exact skipRuns P
  exact st.withSpec (fun _ h => Relax.commit_path h.input z h.vec h.decision h.value)

theorem relaxU {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb ops pk : ℕ) :
    let r := C5.relax B t x lo A y
    Fragment Relax.body (Relax.changes B t lo A (x+y) dp tb)
      (fun a => Relax.Input B t x y lo A p s tp xp yp dp tb a ∧ MV.Ledger a ops pk)
      (fun b => Slots.At r.out tb b ∧ MV.Ledger b (ops+r.localOps) (max pk r.peak)) := by
  intro r
  by_cases lay : Relax.Placement B p s tp xp yp dp tb
  swap; · exact UniformPreparedScore.vacuous (fun _ h => lay h.1.placement)
  apply Path.fragment (fun _ h => Relax.body_path h.1 ops pk h.2)
  intro a h
  let z := x+y
  let q := C5.score B t z
  let idx := C5.parity z
  obtain ⟨b,trial,ab,v⟩ := Path.run (trialU B t x y lo A p s tp xp yp dp tb lay) a (fun j => (h j).1)
  have ab' j := (ab j).mono (Finset.union_subset_union (by decide : Relax.trialRegisters⊆Relax.registers) (by rfl))
  have hb j := (h j).1.keep (ab' j)
  have high := lay.above
  have cash j := (h j).2.keep (ab j)
    (by simp [Relax.trialArea,Relax.trialRegisters,locals,ledger,words,show ctl=256 from rfl]; omega)
    (by simp [Relax.trialArea,Relax.trialRegisters,locals,peak,words,show ctl=256 from rfl]; omega)
  obtain ⟨c,decision,bc,chosen⟩ := Path.run (decisionU B t A p s tp tb idx q) b (fun j =>
    let g := hb j
    ⟨g.prices,g.cells,g.tablePtr,g.capacity,(v j).2.1,(v j).2.2⟩)
  have hc j := (hb j).keep ((bc j).mono ((show Relax.inspectWrites⊆Relax.registers by decide).trans Finset.subset_union_left))
  obtain ⟨e,bill,ce,_⟩ := Path.run (relaxBillU B t x y lo A p s tp xp yp dp tb ops pk) c
    (fun j => ⟨hc j,(cash j).keep (bc j) (by decide) (by decide),(chosen j).cost⟩)
  have he j := (hc j).keep ((ce j).mono ((show Relax.chargeWrites⊆Relax.registers by decide).trans Finset.subset_union_left))
  have be j : SameOutside (locals 256) (b j) (e j) := ((bc j).mono (by decide : _⊆locals 256)).trans ((ce j).mono (by decide))
  obtain ⟨u,commit,_,_⟩ := Path.run (commitU B t x y lo A p s tp xp yp dp tb lay) e
    (fun j => ⟨he j,(v j).1.keep (by decide) (be j),(chosen j).keep (ce j) (by decide) (by decide) (by decide),
      keepPair (ce j) (by decide) (by decide) (keepPair (bc j) (by decide) (by decide) (v j).2.2)⟩)
  have tail := Path.append (xs := Relax.billParts) (ys := [Relax.commitCode]) bill (commit.seq (Path.skip _))
  exact ⟨_,Path.append (xs := Relax.trialParts) (ys := Relax.decisionParts++(Relax.billParts++[Relax.commitCode]))
    trial (Path.append (xs := Relax.decisionParts) (ys := Relax.billParts++[Relax.commitCode]) decision tail)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
