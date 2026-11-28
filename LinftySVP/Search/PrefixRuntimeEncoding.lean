import LinftySVP.Search.PrefixTable

/-! The physical category code identifies every finite category exactly. -/

namespace LinftySVP.Search.ClassVector

theorem code_injective (s n : ℕ) : Function.Injective (@code s n) := by
  induction n with
  | zero => intro a b h; cases a; cases b; rfl
  | succ n ih =>
    intro x y h
    cases x with
    | cons a x =>
      cases y with
      | cons b y =>
        have hp : 0 < s ^ n := lt_of_le_of_lt (Nat.zero_le _) x.code.isLt
        have he : a.val * s ^ n + x.code.val = b.val * s ^ n + y.code.val :=
          congrArg Fin.val h
        have hd (c : ℕ) (d : Fin (s ^ n)) :
            (c * s ^ n + d.val) / s ^ n = c := by
          rw [Nat.mul_comm c (s ^ n), Nat.mul_add_div hp,
            Nat.div_eq_of_lt d.isLt, Nat.add_zero]
        have hh := congrArg (fun z => z / s ^ n) he
        rw [hd, hd] at hh
        have hab : a = b := Fin.ext hh
        subst b
        have hxy : x = y := ih (Fin.ext (by omega))
        subst y
        rfl

theorem code_surjective (s n : ℕ) : Function.Surjective (@code s n) := by
  classical
  letI : Fintype (ClassVector s n) := Fintype.ofEquiv (Fin n → Fin s) (equivFunction s n).symm
  have he : Fintype.card (ClassVector s n) = s ^ n := by
    rw [Fintype.card_congr (equivFunction s n)]
    simp
  by_contra hn
  simpa [he] using Fintype.card_lt_of_injective_not_surjective _ (code_injective s n) hn

end LinftySVP.Search.ClassVector
