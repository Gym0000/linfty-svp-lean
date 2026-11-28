import LinftySVP.Layered.Impl.Terminal.Retrieval

/-! The same half-open binary mask is used to screen light cross tests
and to form the root bound of heavy queries. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Masks
open Algorithm Model Search Search.Terminal

def encode {n : ℕ} (f : Fin n → Fin 2) := (ClassVector.ofFn f).code.val
def push (a : ℕ) (v : Fin 2) := 2*a+v.val

theorem encode_fold {n : ℕ} (f : Fin n → Fin 2) (a : ℕ) :
    (List.ofFn f).foldl push a = a*2^n+encode f := by
  induction n generalizing a with
  | zero => simp [encode,ClassVector.ofFn,ClassVector.code]
  | succ k ih =>
    rw [List.ofFn_succ,List.foldl_cons,ih]
    change (2*a+(f 0).val)*2^k+encode (Fin.tail f) = a*2^(k+1)+((f 0).val*2^k+encode (Fin.tail f))
    rw [pow_succ]; ring

theorem complement_code {n : ℕ} (f : Fin n → Fin 2) :
    encode (fun i => complement (f i)) + encode f + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (Fin.tail f)
    change (1-(f 0).val)*2^n+encode (fun i => complement (Fin.tail f i))+
      ((f 0).val*2^n+encode (Fin.tail f))+1 = 2^(n+1)
    rw [pow_succ]
    generalize h : f 0 = b
    fin_cases b <;> simp <;> omega

theorem query_code {n : ℕ} {α : Type} (inside : α → Fin n → Bool) (x : α) :
    (queryBounds inside x).code.val = 2^n-1-encode (category inside x) := by
  have h := complement_code (category inside x)
  change encode (fun i => complement (category inside x i)) = _
  omega

def hits : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, x, y => x%2*(y%2) + hits k (x/2) (y/2)

private theorem pushed_hits (k x y : ℕ) (a b : Fin 2) :
    hits (k+1) (push x a) (push y b) = a.val*b.val + hits k x y := by
  simp only [hits,push,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt,
    Nat.mul_add_div (by decide : 0 < 2),Nat.div_eq_of_lt a.isLt,Nat.div_eq_of_lt b.isLt,Nat.add_zero]

private def leftDigits (q : List (Fin 2 × Fin 2)) := (q.map Prod.fst).foldl push 0
private def rightDigits (q : List (Fin 2 × Fin 2)) := (q.map Prod.snd).foldl push 0

private theorem no_hits (q : List (Fin 2 × Fin 2)) :
    hits q.length (leftDigits q) (rightDigits q) = 0 ↔ ∀ p ∈ q, p.1.val = 0 ∨ p.2.val = 0 := by
  induction q using List.reverseRecOn with
  | nil => simp [hits]
  | append_singleton xs p ih =>
    simp only [leftDigits,rightDigits,List.map_append,List.foldl_append,List.map_cons,List.map_nil,
      List.foldl_cons,List.foldl_nil,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    rw [pushed_hits,Nat.add_eq_zero_iff,Nat.mul_eq_zero]
    change ((_ ∨ _) ∧ hits xs.length (leftDigits xs) (rightDigits xs) = 0) ↔ _
    rw [ih]
    constructor
    · rintro ⟨last,prior⟩ t ht
      rcases List.mem_append.mp ht with prev | one
      · exact prior _ prev
      · obtain rfl := List.mem_singleton.mp one
        exact last
    · intro all
      exact ⟨all p (List.mem_append_right _ (by simp)),fun t ht => all t (List.mem_append_left _ ht)⟩

theorem light_compatible {n : ℕ} {α : Type} (inside : α → Fin n → Bool) (x y : α) :
    hits n (encode (category inside x)) (encode (category inside y)) = 0 ↔ Compatible inside x y := by
  let pairs := List.ofFn (fun i => (category inside x i,category inside y i))
  have lx : leftDigits pairs = encode (category inside x) := by
    simp [leftDigits,pairs,List.map_ofFn,Function.comp_def,encode_fold]
  have ry : rightDigits pairs = encode (category inside y) := by
    simp [rightDigits,pairs,List.map_ofFn,Function.comp_def,encode_fold]
  have result := no_hits pairs
  rw [lx,ry,show pairs.length = n by simp [pairs]] at result
  rw [result]
  simp only [pairs,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,Compatible,category]
  constructor <;> intro h i <;> specialize h i <;>
    cases hx : inside x i <;> cases hy : inside y i <;> simp_all

theorem inside_integer (ell q : ℚ) :
    (-ell/2 ≤ q ∧ q < ell/2) ↔
      (-(ell.num*(q.den : ℤ)) ≤ (2*q.num)*(ell.den : ℤ) ∧
        (2*q.num)*(ell.den : ℤ) < ell.num*(q.den : ℤ)) := by
  have qd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have ed : (0 : ℚ) < ell.den := by exact_mod_cast ell.den_pos
  have qnum : (q.num : ℚ) = q*q.den := (Rat.mul_den_eq_num q).symm
  have enum : (ell.num : ℚ) = ell*ell.den := (Rat.mul_den_eq_num ell).symm
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · exact_mod_cast (show -((ell.num : ℚ)*q.den) ≤ (2*q.num)*(ell.den : ℚ) by
        rw [qnum,enum]; nlinarith [mul_le_mul_of_nonneg_right
          (show -ell ≤ 2*q by linarith) (mul_nonneg qd.le ed.le)])
    · exact_mod_cast (show (2*q.num : ℚ)*(ell.den : ℚ) < ell.num*(q.den : ℚ) by
        rw [qnum,enum]; nlinarith [mul_lt_mul_of_pos_right (show 2*q < ell by linarith) (mul_pos qd ed)])
  · rintro ⟨lo,hi⟩
    have l : -((ell.num : ℚ)*q.den) ≤ (2*q.num)*(ell.den : ℚ) := by exact_mod_cast lo
    have h : (2*q.num : ℚ)*(ell.den : ℚ) < ell.num*(q.den : ℚ) := by exact_mod_cast hi
    rw [qnum,enum] at l h
    constructor
    · by_contra! bad
      nlinarith [mul_lt_mul_of_pos_right (show 2*q < -ell by linarith) (mul_pos qd ed)]
    · by_contra! bad
      nlinarith [mul_le_mul_of_nonneg_right (show ell ≤ 2*q by linarith) (mul_nonneg qd.le ed.le)]

end LinftySVP.Layered.Main.Impl.Terminal.Masks
