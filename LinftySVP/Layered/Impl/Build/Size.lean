import LinftySVP.Layered.Impl.Build.Schedule

/-! The remaining number of loop iterations decreases even on an early stop.
The charge for moving three list packets fits the reservation of one node. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model

def visits : ℕ → ℕ
  | 0 => 1
  | k+1 => 2*visits k+2

private def debt {n : ℕ} (k : ℕ) : List (Susp n) → ℕ
  | [] => 0
  | f :: rest => (match f.left with | none => visits k + 1 | some _ => 1) + debt (k+1) rest

def rank {n : ℕ} (σ : Node n) : ℕ :=
  (match σ.top with | .fresh => visits σ.level | _ => 1) + debt σ.level σ.ctx

def weight {n : ℕ} : Outcome n → ℕ
  | .done _ => 0
  | .next σ => rank σ

private theorem rank_entry {n : ℕ} (k c fs) :
    rank (⟨k,c,entryTop n k,fs⟩ : Node n) = visits k + debt k fs := by
  cases k <;> simp [rank,entryTop,visits]

private theorem deliver_weight {n : ℕ} (A : RationalBasis n) (k xs fs) :
    weight (deliver A k xs fs) = debt k fs := by
  cases fs with
  | nil => rfl
  | cons f rest =>
    obtain ⟨p,v,l⟩ := f
    cases l with
    | none => simp only [deliver,weight,rank_entry,debt]; omega
    | some ys => rfl

theorem after_list_lt (x : Ctx) (σ : Node x.a.n) (h : σ.top ≠ .fresh) (res) :
    weight (afterList x σ res) < rank σ := by
  have eqn : rank σ = 1+debt σ.level σ.ctx := by
    cases ht : σ.top <;> simp_all [rank]
  rw [eqn]
  cases res with
  | error e => change 0 < 1+_; omega
  | ok xs => change weight (deliver ..) < _; rw [deliver_weight]; omega

theorem after_offset_lt (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .fresh) (res) :
    weight (afterOffset x σ res) < rank σ := by
  have pos := good.top; rw [top] at pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have eqn : rank σ = 2*visits k+2+debt (k+1) σ.ctx := by rw [rank,top,hk,visits]
  rw [eqn]
  cases res with
  | error e => change 0 < _; omega
  | ok v => simp only [afterOffset,weight,rank_entry,hk,Nat.succ_sub_one,debt]; omega

private theorem three_lists (x : Ctx) :
    3*(2+2*x.a.n*Lcap x.a.n) ≤ 2*frameWords x := by
  have one : 0 < Lcap x.a.n := Implementation.ClosureThreshold.Lmax_pos x.a.n
  simp only [frameWords,Nat.add_mul,Nat.mul_assoc]; omega

theorem output_fee (x : Ctx) {load : ℕ} (h : load ≤ 2*frameWords x) :
    iterCost x load+3 ≤ fee x := by
  unfold iterCost fee
  omega

theorem shift_fee (x : Ctx) (res : Answer (Vec x.a.n)) :
    iterCost x (answerWords wordsV res).length+3 ≤ fee x := by
  have scale : x.a.n ≤ x.a.n * Lcap x.a.n :=
    Nat.le_mul_of_pos_right _ (Implementation.ClosureThreshold.Lmax_pos _)
  apply output_fee
  have bound := answer_vec_length res
  have total := three_lists x
  rw [Nat.mul_assoc] at total
  omega

theorem leaf_fee (x : Ctx) {c : Vec x.a.n} {res : Answer (List (Vec x.a.n))}
    (h : res ∈ (leaf x.a.S x.d c).value.support) :
    iterCost x (answerWords listWords res).length+3 ≤ fee x := by
  have len := answer_list_length res (fun xs he => leaf_length (he ▸ h))
  apply output_fee
  have total := three_lists x
  omega

theorem merge_fee (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (xs ys : List (Vec x.a.n))
    (top : σ.top = .merge xs ys) {res : Answer (List (Vec x.a.n))}
    (h : res ∈ (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys).value.support) :
    iterCost x ((listWords xs).length+(listWords ys).length+(answerWords listWords res).length)+3 ≤ fee x := by
  have fact := good.top; rw [top] at fact
  obtain ⟨k,v,_,_,hx,hy⟩ := fact
  have left := Nat.mul_le_mul_left (2*x.a.n) (build_length _ _ _ _ _ hx)
  have right := Nat.mul_le_mul_left (2*x.a.n) (build_length _ _ _ _ _ hy)
  have out := answer_list_length res (fun a he => merge_length (he ▸ h))
  apply output_fee
  simp only [listWords_length]
  have total := three_lists x
  omega

end LinftySVP.Layered.Main.Impl.Build
