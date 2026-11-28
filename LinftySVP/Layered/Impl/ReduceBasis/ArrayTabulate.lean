import LinftySVP.Layered.Impl.ReduceBasis.ArrayFor

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

/-- Logical indices of a rectangular array. The ordinal used for tabulation
is column-major loop order, independently of its physical stride. -/
structure Plane (K : Type) (m d : ℕ) where
  key : Fin m → Fin d → K
  inj : ∀ {r s i j}, key r i=key s j → r=s ∧ i=j

def ordinal {m d} (r : Fin m) (j : Fin d) := j.val*m+r.val
theorem ordinal_inj {m d} {r s : Fin m} {i j : Fin d} (eq : ordinal r i=ordinal s j) : r=s ∧ i=j := by
  have he : m*i.val+r.val=m*j.val+s.val := by simpa only [ordinal,Nat.mul_comm m] using eq
  have pos : m>0 := Nat.zero_lt_of_lt r.isLt
  have k := congrArg (· / m) he
  simp only [Nat.mul_add_div pos,Nat.div_eq_of_lt r.isLt,Nat.div_eq_of_lt s.isLt,Nat.add_zero] at k
  rw [k] at he; exact ⟨Fin.ext (Nat.add_left_cancel he),Fin.ext k⟩
theorem ordinal_lt {m d} (r : Fin m) (j : Fin d) : ordinal r j<d*m := by
  have b := Nat.mul_le_mul_right m (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at b; have := r.isLt; unfold ordinal; omega

noncomputable def Plane.paint {K m d} (v : Plane K m d) (old : Grid K) (y : Fin m → Fin d → ℚ) (n : ℕ) : Grid K := by
  classical
  exact fun k => if e : ∃ x : Fin m × Fin d, v.key x.1 x.2=k then
    if ordinal e.choose.1 e.choose.2<n then some (y e.choose.1 e.choose.2) else old k else old k

theorem Plane.atKey {K m d} (v : Plane K m d) (old : Grid K) (y) (n : ℕ) (r : Fin m) (j : Fin d) :
    v.paint old y n (v.key r j)=if ordinal r j<n then some (y r j) else old (v.key r j) := by
  classical
  have e : ∃ x : Fin m × Fin d, v.key x.1 x.2=v.key r j := ⟨(r,j),rfl⟩
  obtain ⟨a,b⟩ := v.inj e.choose_spec
  simp only [paint,dite_eq_left e,a,b]

theorem Plane.off {K m d} (v : Plane K m d) (old : Grid K) (y) (n : ℕ) (k : K)
    (separate : ∀ r j, v.key r j≠k) : v.paint old y n k=old k := by
  classical
  have no : ¬ ∃ x : Fin m × Fin d, v.key x.1 x.2=k := by rintro ⟨⟨r,j⟩,e⟩; exact separate r j e
  simp [paint,no]

theorem Plane.start {K m d} (v : Plane K m d) (old : Grid K) (y) : v.paint old y 0=old := by
  classical
  funext k; unfold paint; split <;> simp

theorem Plane.step {K m d} [DecidableEq K] (v : Plane K m d) (old : Grid K) (y) (r : Fin m) (j : Fin d) :
    Function.update (v.paint old y (ordinal r j)) (v.key r j) (some (y r j))=v.paint old y (ordinal r j+1) := by
  classical
  funext k
  by_cases eq : k=v.key r j
  · subst k; simp [v.atKey]
  · rw [Function.update_of_ne eq]
    by_cases hit : ∃ x : Fin m × Fin d, v.key x.1 x.2=k
    · obtain ⟨⟨a,b⟩,rfl⟩ := hit
      have ne : ordinal a b≠ordinal r j := by
        intro h; obtain ⟨rfl,rfl⟩ := ordinal_inj h; contradiction
      have iff : ordinal a b<ordinal r j+1 ↔ ordinal a b<ordinal r j := by omega
      simp [v.atKey,iff]
    · have no (r j) : v.key r j≠k := fun e => hit ⟨(r,j),e⟩
      rw [v.off _ _ _ _ no,v.off _ _ _ _ no]

/-- Tabulate one physical result at each iteration. Uninitialized entries may
be absent from old. In-place uses prove their scalar reads in the partial grid. -/
theorem Plane.tabulate {K m d} [DecidableEq K] (v : Plane K m d) (l : Layout K) (h : Headers)
    (cols rows : Counter) (old : Grid K) (y : Fin m → Fin d → ℚ) (body : Text) (dc : h cols.length=some (d : ℤ))
    (cf : h cols.index=none ∧ h cols.left=none)
    (rh : ∀ j : Fin d, let a := cols.env h d j.val
      a rows.length=some (m : ℤ) ∧ a rows.index=none ∧ a rows.left=none)
    (cell : ∀ (j : Fin d) (r : Fin m),
      let g := v.paint old y (ordinal r j)
      Nonempty (Row l (rows.env (cols.env h d j.val) m r.val) body g (Function.update g (v.key r j) (some (y r j))))) :
    Nonempty (Row l h (cols.code (rows.code body)) old (v.paint old y (d*m))) := by
  have outer := cols.run l h (fun i => v.paint old y (i*m)) d (rows.code body) dc cf.1 cf.2
  apply (by simpa [v.start] using outer : _ → _)
  intro j
  obtain ⟨dim,ef,eg⟩ := rh j
  rw [Nat.add_mul,Nat.one_mul]
  apply (rows.run l _ (fun i => v.paint old y (j.val*m+i)) m body dim ef eg)
  intro r
  have z := cell j r
  dsimp only at z
  rw [v.step old y r j] at z
  simpa only [ordinal,Nat.add_assoc] using z

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
