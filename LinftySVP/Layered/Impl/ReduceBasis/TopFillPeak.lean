import LinftySVP.Layered.Proofs.C5.Slide
import LinftySVP.Layered.Proofs.C5.WorkBitsTrace

/-! The peak counter of the actual C5 model is bounded by its own work.
This is a structural accounting invariant, including nested oracle calls. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillPeak
open C5

def Good {α} (r : Run α) : Prop := r.peak ≤ r.work

theorem paidGood {α} (n : ℕ) (x : α) : Good (paid n x) := Nat.zero_le _
theorem pureGood {α} (x : α) : Good (pure x) := Nat.zero_le _
theorem arithmeticGood {α} (n : ℕ) (x : α) : Good (arithmetic n x) := by
  have h : n+2 ≤ (n+2)^8 := Nat.le_self_pow (by decide) _
  change n ≤ arithmeticFee n+0
  unfold arithmeticFee; omega

theorem bindGood {α β} (x : Run α) (f : α → Run β) (a : Good x) (b : Good (f x.out)) :
    Good (x >>= f) := by
  change max x.peak (f x.out).peak ≤ (x >>= f).work
  rw [Run.work_bind]
  exact max_le (a.trans (Nat.le_add_right ..)) (b.trans (Nat.le_add_left ..))

theorem queryGood (o : Oracle) {m d} (B : Mat m d) (h : Good (o B)) : Good (query o B) := by
  have f := arithmeticGood (width B+zwidth (o B).out) ()
  simp only [Good,query,Run.work,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at *
  exact max_le (h.trans (Nat.le_add_left ..)) (f.trans (Nat.le_add_right ..))

theorem foldGood {α β} (xs : List α) (f : β → α → Run β) (h : ∀ b a, Good (f b a)) (b : β) :
    Good (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact pureGood b
  | cons a xs ih => exact bindGood (f b a) _ (h b a) (ih _)

theorem mapGood {α β} (xs : List α) (f : α → Run β) (h : ∀ a, Good (f a)) : Good (xs.mapM f) := by
  have loop (xs : List α) (acc : List β) : Good (List.mapM.loop f xs acc) := by
    induction xs generalizing acc with
    | nil => exact pureGood _
    | cons a xs ih => exact bindGood (f a) _ (h a) (ih _)
  exact loop xs []

theorem lllLoopGood {m d} (B : Mat m d) (n : ℕ) (U : Change d) : Good (lllLoop B n U) := by
  induction n generalizing U with
  | zero => exact paidGood _ _
  | succ n ih =>
    unfold lllLoop
    apply bindGood _ _ (arithmeticGood _ _)
    split
    · exact pureGood _
    · exact ih _

theorem lllGood {m d} (B : Mat m d) : Good (lll B) :=
  bindGood _ _ (arithmeticGood _ _) (lllLoopGood _ _ _)

theorem faceGood {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) : Good (face B t V) :=
  foldGood _ _ (fun _ _ => arithmeticGood _ _) _

theorem walkGood {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (s n : ℕ) (z : Coeff d) :
    Good (walk B V t s n z) := by
  induction n generalizing z with
  | zero => exact paidGood _ _
  | succ n ih =>
    unfold walk
    apply bindGood _ _ (faceGood _ _ _)
    apply bindGood _ _ (arithmeticGood _ _)
    split
    · exact ih _
    · exact pureGood _

theorem cvpGood {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) : Good (cvp B V t) :=
  bindGood _ _ (faceGood _ _ _) (foldGood _ _ (fun _ _ => walkGood _ _ _ _ _ _) _)

theorem popGood {m d} (B : Mat m d) (t : Point m) (A : Table d) : Good (popIndex B t A) := by
  unfold popIndex
  apply foldGood
  intro a i
  split <;> first | exact arithmeticGood _ _ | exact paidGood _ _

theorem relaxGood {m d} (B : Mat m d) (t : Point m) (u : Coeff d) (lo : ℚ) (A : Table d) (v : Coeff d) :
    Good (relax B t u lo A v) := arithmeticGood _ _

theorem enumerateLoopGood {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (n : ℕ) (A : Table d) :
    Good (enumerateLoop B V t n A) := by
  induction n generalizing A with
  | zero => exact paidGood _ _
  | succ n ih =>
    unfold enumerateLoop
    apply bindGood _ _ (popGood _ _ _)
    split
    · exact pureGood _
    · exact bindGood _ _ (foldGood _ _ (fun _ _ => relaxGood _ _ _ _ _ _) _) (ih _)

theorem enumerateGood {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) : Good (enumerate B V t) :=
  bindGood _ _ (cvpGood _ _ _) (bindGood _ _ (paidGood _ _)
    (bindGood _ _ (enumerateLoopGood _ _ _ _ _) (pureGood _)))

theorem doneGood {m r} (B : Mat m (r+1)) (A : Table (r+1)) (lo : ℚ) : Good (layerDone B A lo) := by
  unfold layerDone
  rw [←Array.foldlM_toList]
  apply foldGood
  intro b x
  cases x with
  | none => exact paidGood _ _
  | some v => exact arithmeticGood _ _

theorem layersGood {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (n i : ℕ) (A : Table (r+1)) :
    Good (layers B V n i A) := by
  induction n generalizing i A with
  | zero => exact paidGood _ _
  | succ n ih =>
    unfold layers
    apply bindGood _ _ (doneGood _ _ _)
    split
    · exact pureGood _
    · exact bindGood _ _ (enumerateGood _ _ _) (bindGood _ _
        (foldGood _ _ (fun _ _ => arithmeticGood _ _) _) (ih _ _))

theorem representativesGood {m r} (B : Mat m (r+1)) (V : List (Coeff r)) : Good (representatives B V) :=
  bindGood _ _ (paidGood _ _) (bindGood _ _ (arithmeticGood _ _)
    (bindGood _ _ (layersGood _ _ _ _ _) (pureGood _)))

theorem filterGood {m d} (B : Mat m d) (L : List (Coeff d)) : Good (filterFacets B L) := by
  unfold filterFacets
  apply bindGood _ _ (mapGood _ _ (fun _ => arithmeticGood _ _))
  apply bindGood _ _ (paidGood _ _)
  apply foldGood
  rintro V ⟨q,z⟩
  dsimp only
  split
  · exact pureGood _
  · exact bindGood _ _ (foldGood _ _ (fun _ _ => arithmeticGood _ _) _) (pureGood _)

theorem rankGood {m} (d : ℕ) (B : Mat m d) : Good (rankFacets d B) := by
  induction d with
  | zero => exact paidGood _ _
  | succ d ih => exact bindGood _ _ (ih _) (bindGood _ _ (representativesGood _ _) (filterGood _ _))

theorem mappedGood {m d} (B : Mat m d) (r : Run (Change d)) (h : Good r) : Good (mappedSVP B r) :=
  bindGood _ _ h (bindGood _ _ (bindGood _ _ (rankGood _ _)
    (bindGood _ _ (foldGood _ _ (fun _ _ => arithmeticGood _ _) _) (pureGood _)))
    (bindGood _ _ (arithmeticGood _ _) (pureGood _)))

theorem basicGood {m d} (B : Mat m d) : Good (basicMV B) := mappedGood B _ (lllGood B)

theorem installGood {m d} (B : Mat m d) (z : Coeff d) : Good (C5.install B z) :=
  bindGood _ _ (arithmeticGood _ _) (bindGood _ _ (lllGood _) (arithmeticGood _ _))

theorem primalGood (o : Oracle) (h : ∀ {m d} (B : Mat m d), Good (o B)) {m d} (B : Mat m d) :
    Good (primal o B) := bindGood _ _ (queryGood o B (h B)) (installGood _ _)

theorem dualGood (o : Oracle) (h : ∀ {m d} (B : Mat m d), Good (o B)) {m d} (B : Mat m d) :
    Good (dualMove o B) := bindGood _ _ (arithmeticGood _ _) (bindGood _ _ (primalGood o h _)
      (bindGood _ _ (arithmeticGood _ _) (bindGood _ _ (lllGood _) (arithmeticGood _ _))))

theorem moveGood (o : Oracle) (h : ∀ {m d} (B : Mat m d), Good (o B)) {m d}
    (B : Mat m d) (U : Change d) (s l : ℕ) (dual : Bool) : Good (moveAt o B U s l dual) := by
  unfold moveAt
  apply bindGood _ _ (arithmeticGood _ _)
  split
  · exact bindGood _ _ (dualGood o h _) (arithmeticGood _ _)
  · exact bindGood _ _ (primalGood o h _) (arithmeticGood _ _)

theorem sweepGood (o : Oracle) (h : ∀ {m d} (B : Mat m d), Good (o B)) {m d}
    (B : Mat m d) (k : ℕ) (U : Change d) : Good (primalSweep o B k U) :=
  bindGood _ _ (moveGood o h _ _ _ _ _) (foldGood _ _ (fun _ _ => moveGood o h _ _ _ _ _) _)

theorem tourGood (o : Oracle) (h : ∀ {m d} (B : Mat m d), Good (o B)) {m d}
    (B : Mat m d) (k : ℕ) (U : Change d) : Good (tour o B k U) := by
  unfold tour
  apply bindGood _ _ (sweepGood o h _ _ _)
  apply bindGood _ _ (moveGood o h _ _ _ _ _)
  apply bindGood _ _ (arithmeticGood _ _)
  split <;> exact pureGood _

theorem loopGood (o : Oracle) (h : ∀ {m d} (B : Mat m d), Good (o B)) {m d}
    (B : Mat m d) (k n : ℕ) (U : Change d) : Good (slideLoop o B k n U) := by
  induction n generalizing U with
  | zero => exact paidGood _ _
  | succ n ih =>
    unfold slideLoop
    apply bindGood _ _ (tourGood o h _ _ _)
    split
    split
    · exact ih _
    · exact pureGood _

theorem shortGood (o : Oracle) (h : ∀ {m d} (B : Mat m d), Good (o B)) {m d}
    (B : Mat m d) (k : ℕ) : Good (shortVia o B k) :=
  bindGood _ _ (bindGood _ _ (arithmeticGood _ _) (loopGood o h _ _ _ _))
    (bindGood _ _ (queryGood o _ (h _)) (bindGood _ _ (arithmeticGood _ _) (pureGood _)))

theorem conditionGood {m d} (B : Mat m d) (U : Change d) (r : ℕ) : Good (conditionAt B U r) := by
  unfold conditionAt
  apply bindGood _ _ (arithmeticGood _ _)
  split
  all_goals apply bindGood
  · exact queryGood basicMV _ (basicGood _)
  · exact bindGood _ _ (installGood _ _) (bindGood _ _ (arithmeticGood _ _)
      (bindGood _ _ (lllGood _) (arithmeticGood _ _)))
  · exact shortGood basicMV (fun B => basicGood B) _ _
  · exact bindGood _ _ (installGood _ _) (bindGood _ _ (arithmeticGood _ _)
      (bindGood _ _ (lllGood _) (arithmeticGood _ _)))

theorem exactGood {m d} (B : Mat m d) : Good (exactMV B) :=
  mappedGood B _ (bindGood _ _ (lllGood _) (foldGood _ _ (fun _ _ => conditionGood _ _ _) _))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillPeak
