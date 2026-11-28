import LinftySVP.Layered.Proofs.C5.Arithmetic

/-! MV13, ECCC TR10-014 rev. 1, Algorithms 1, 3 and 4. VEnum scans all
pending slots once per extraction. It reads and replaces one indexed slot
per neighbour, so both scans together cost O(4^r) per layer. -/

namespace LinftySVP.Layered.Main.C5
open FasterSVP.GDD26
open scoped BigOperators

def parity {d} (z : Coeff d) : ℕ := ∑ i, 2^i.val * (z i % 2).toNat

def score {m d} (B : Mat m d) (t : Point m) (z : Coeff d) := normSq (t + position B z)

def InCell {m d} (B : Mat m d) (s : ℕ) (t : Point m) : Prop :=
  ∀ z : Coeff d, normSq t ≤ normSq (t - (s : ℚ) • position B z)

/-- MV13 Thm. 3.2. Strict comparison excludes all boundary ties besides ±z. -/
def Relevant {m d} (B : Mat m d) (z : Coeff d) : Prop :=
  z ≠ 0 ∧ ∀ u, parity u = parity z → u ≠ z → u ≠ -z → score B 0 z < score B 0 u

def Facets {m d} (B : Mat m d) (V : List (Coeff d)) : Prop :=
  V.Nodup ∧ ∀ z, z ∈ V ↔ Relevant B z

def Representatives {m d} (B : Mat m d) (t : Point m) (L : List (Coeff d)) : Prop :=
  ∀ z, ∃ u ∈ L, parity u = parity z ∧ score B t u ≤ score B t z

def face {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) : Run (ℚ × Coeff d) :=
  V.foldlM (fun (best : ℚ × Coeff d) v =>
    let a := position B v
    let ratio := 2 * (t ⬝ᵥ a) / normSq a
    arithmetic (width B + pwidth t + zwidth v) (if best.1 < ratio then (ratio,v) else best)) (0,0)

def walk {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (s : ℕ) :
    ℕ → Coeff d → Run (Coeff d)
  | 0, z => paid 1 z
  | fuel+1, z => do
    let x := t + position B z
    let (a,v) ← face B x V
    let _ ← arithmetic (width B + pwidth x + s.size + zwidth z + zwidth v) ()
    if s < a then walk B V t s fuel (vectorView (z - (s : ℤ) • v)).read else pure z

/-- Dyadic CVPP scaling from MV13 Thm. 4.2. The last scale is exactly one.
The returned integer coefficients describe the residual t+Bz. -/
def cvp {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) : Run (Coeff d) := do
  let (a,_) ← face B t V
  let levels := (⌈a⌉₊).size + 1
  (List.range levels).reverse.foldlM (fun z i => walk B V t (2^i) (2^d) z) 0

abbrev Table (d : ℕ) := Array (Option (Coeff d × Bool))

def tableValues {d} (A : Table d) : List (Coeff d) :=
  A.toList.filterMap (fun x => x.map Prod.fst)

/-- Minimum pending key. Equal scores select the lowest parity address. -/
def popIndex {m d} (B : Mat m d) (t : Point m) (A : Table d) :
    Run (Option (ℕ × ℚ × Coeff d)) :=
  (List.range A.size).foldlM (fun best i =>
    match A[i]?.join with
    | some (z,true) =>
      let u := score B t z
      arithmetic (width B + pwidth t + zwidth z) (match best with
        | none => some (i,u,z)
        | some b => if u < b.2.1 then some (i,u,z) else best)
    | _ => paid 2 best) none

def relax {m d} (B : Mat m d) (t : Point m) (u : Coeff d) (lo : ℚ)
    (A : Table d) (v : Coeff d) : Run (Table d) :=
  let z := (vectorView (u + v)).read
  let j := parity z
  let q := score B t z
  let old := A[j]?.join
  let better := match old with
    | none => true
    | some (w,_) => decide (q < score B t w)
  arithmetic (width B + pwidth t + zwidth u + zwidth v +
    (old.map (fun x => zwidth x.1)).getD 0)
    (if decide (lo ≤ q) && better then A.setIfInBounds j (some (z,true)) else A)

def enumerateLoop {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    ℕ → Table d → Run (Table d)
  | 0, A => paid 1 A
  | fuel+1, A => do
    let best ← popIndex B t A
    match best with
    | none => pure A
    | some (j,q,z) =>
      let A' ← V.foldlM (relax B t z q) (A.setIfInBounds j (some (z,false)))
      enumerateLoop B V t fuel A'

def enumerateFrom {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (z : Coeff d) :
    Run (List (Coeff d)) := do
  let A : Table d := Array.replicate (2^d) none
  let _ ← paid (4 * 2^d + d + 1) ()
  let T ← enumerateLoop B V t (2^d) (A.setIfInBounds (parity z) (some (z,true)))
  pure (tableValues T)

def enumerate {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) := do
  let z ← cvp B V t
  enumerateFrom B V t z

def initCols {m r} (B : Mat m (r+1)) : Mat m r := fun i j => B i j.castSucc

def layerInsert {m r} (B : Mat m (r+1)) (i : ℕ) (A : Table (r+1)) (v : Coeff r) :
    Run (Table (r+1)) :=
  let z : Coeff (r+1) := (vectorView (Fin.snoc v (i : ℤ) : Coeff (r+1))).read
  let key := parity z
  let old := A[key]?.join
  let better := match old with
    | none => true
    | some (u,_) => decide (score B 0 z < score B 0 u)
  arithmetic (width B + zwidth z + (old.map fun x => zwidth x.1).getD 0)
    (if better then A.setIfInBounds key (some (z,false)) else A)

def layerDone {m r} (B : Mat m (r+1)) (A : Table (r+1)) (lo : ℚ) : Run Bool :=
  A.foldlM (fun done x => match x with
    | some (z,_) => arithmetic (width B + zwidth z) (done && decide (score B 0 z ≤ lo))
    | none => paid 1 false) true

def layers {m r} (B : Mat m (r+1)) (V : List (Coeff r)) :
    ℕ → ℕ → Table (r+1) → Run (Table (r+1))
  | 0, _, A => paid 1 A
  | fuel+1, i, A => do
    let lo := (i : ℚ)^2 * gsSq B (Fin.last r)
    let done ← layerDone B A lo
    if done then pure A else
      let t := (i : ℚ) • col B (Fin.last r)
      let L ← enumerate (initCols B) V t
      let next ← L.foldlM (layerInsert B i) A
      layers B V fuel (i+1) next

/-- Babai's nearest-plane radius for 2L bounds a sufficient last-layer
index. The dynamic stopping test may exit much earlier (MV13 Lem. 5.3). -/
def layerFuel {m r} (B : Mat m (r+1)) : ℕ :=
  Nat.sqrt ⌈(∑ j, gsSq B j) / gsSq B (Fin.last r)⌉₊ + 3

def representatives {m r} (B : Mat m (r+1)) (V : List (Coeff r)) : Run (List (Coeff (r+1))) := do
  let _ ← paid (4 * 2^(r+1)) ()
  let _ ← arithmetic (width B) ()
  let T ← layers B V (layerFuel B) 0 (Array.replicate (2^(r+1)) none)
  pure (tableValues T)

/-- Each input coset supplies one representative. Both signs are tested.
Stable mergesort retains parity-address order, then the stored orientation,
on equal lengths. Output order is fixed by cons in the accepting fold. -/
def filterFacets {m d} (B : Mat m d) (L : List (Coeff d)) : Run (List (Coeff d)) := do
  let signed := L.flatMap fun z => [z,-z]
  let keys ← signed.mapM fun z => arithmetic (width B + zwidth z) (score B 0 z,z)
  let bits := keys.foldl (fun w u => max w (u.1.num.natAbs.size + u.1.den.size)) 1
  let _ ← paid ((keys.length+1) * (keys.length.size+1) * arithmeticFee (bits+d)) ()
  let sorted := keys.mergeSort (fun a b => decide (a.1 ≤ b.1))
  sorted.foldlM (fun V (q,z) => do
    if q = 0 then return V
    let ok ← V.foldlM (fun keep v =>
      arithmetic (width B + zwidth z + zwidth v)
        (keep && decide (q < score B 0 ((2 : ℤ) • v-z)))) true
    pure (if ok then z :: V else V)) []

/-- One recursive prefix call, shared by *all* targets in the next rank. -/
def rankFacets {m} : (d : ℕ) → Mat m d → Run (List (Coeff d))
  | 0, _ => paid 1 []
  | d+1, B => do
    let V ← rankFacets d (initCols B)
    let L ← representatives B V
    filterFacets B L

def pick {m d} (B : Mat m d) (V : List (Coeff d)) : Run (Coeff d) := do
  let best ← V.foldlM (fun (a : Option (ℚ × Coeff d)) z =>
    let q := score B 0 z
    arithmetic (width B + zwidth z) (match a with
      | none => some (q,z)
      | some (p,_) => if q < p then some (q,z) else a)) none
  pure ((best.map Prod.snd).getD 0)

def svpPrepared {m d} (B : Mat m d) : Run (Coeff d) := do
  let V ← rankFacets d B
  pick B V

def mappedSVP {m d} (B : Mat m d) (prepare : Run (Change d)) : Run (Coeff d) := do
  let U ← prepare
  let C := (matrixView (applyChange B U)).read
  let z ← svpPrepared C
  let _ ← arithmetic (width B + width C + width (intMatrixRat U) + zwidth z) ()
  pure (U.mulVec z)

/-- MV13 Cor. 5.5, coefficient transport used by both exact kernels. -/
theorem mapped_output {m d} (B : Mat m d) (p : Run (Change d)) :
    (mappedSVP B p).out = p.out.mulVec (svpPrepared (applyChange B p.out)).out := by
  change p.out.mulVec (svpPrepared (matrixView (applyChange B p.out)).read).out = _
  exact congrArg (fun T : Mat m d => p.out.mulVec (svpPrepared T).out) (matrixView_read (applyChange B p.out))

/-- Nonrecursive exact kernel for the half-rank calls in MV13 Lemma 5.1. -/
def basicMV : Oracle := fun B => mappedSVP B (lll B)

private theorem position_add {m d} (B : Mat m d) (u v : Coeff d) :
    position B (u+v) = position B u + position B v := by
  unfold position
  rw [← Matrix.mulVec_add]
  congr 1
  ext i
  simp

private theorem position_sub {m d} (B : Mat m d) (u v : Coeff d) :
    position B (u-v) = position B u - position B v := by
  unfold position
  rw [← Matrix.mulVec_sub]
  congr 1
  ext i
  simp

private theorem position_smul {m d} (B : Mat m d) (n : ℤ) (u : Coeff d) :
    position B (n • u) = (n : ℚ) • position B u := by
  unfold position
  rw [← Matrix.mulVec_smul]
  congr 1
  ext i
  simp

private theorem position_zero {m d} (B : Mat m d) : position B 0 = 0 := by
  change B.mulVec (fun _ => ((0 : ℤ) : ℚ)) = 0
  exact B.mulVec_zero

private theorem position_neg {m d} (B : Mat m d) (u : Coeff d) :
    position B (-u) = -position B u := by
  simpa only [zero_sub, position_zero] using position_sub B 0 u

private theorem position_injective {m d} {B : Mat m d} (h : FullColRank B) :
    Function.Injective (position B) := by
  intro u v e
  have e' := (Matrix.mulVec_injective_iff.mpr h) e
  funext i
  exact_mod_cast congrFun e' i

private theorem norm_dot {m} (x : Point m) : normSq x = x ⬝ᵥ x := by
  simp [normSq, dotProduct, pow_two]

private theorem norm_nonneg {m} (x : Point m) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_pos {m} {x : Point m} (hx : x ≠ 0) : 0 < normSq x :=
  lt_of_le_of_ne (norm_nonneg x) (fun e => hx (dotProduct_self_eq_zero.mp ((norm_dot x).symm.trans e.symm)))

private theorem vec_pos {m d} {B : Mat m d} (h : FullColRank B) {u : Coeff d} (hu : u ≠ 0) :
    0 < normSq (position B u) :=
  norm_pos fun e => hu (position_injective h (e.trans (position_zero B).symm))

private theorem norm_add {m} (x y : Point m) :
    normSq (x+y) = normSq x + normSq y + 2 * (x ⬝ᵥ y) := by
  simp only [norm_dot, add_dotProduct, dotProduct_add, dotProduct_comm y x]
  ring

private theorem norm_sub_scale {m} (x y : Point m) (a : ℚ) :
    normSq (x-a•y) = normSq x + a^2 * normSq y - 2*a*(x ⬝ᵥ y) := by
  simp only [norm_dot, sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, dotProduct_comm y x]
  ring

private theorem cell_all {m d} (B : Mat m d) (s : ℕ) (hs : 0 < s) (x : Point m) :
    InCell B s x ↔ ∀ z, 2 * (x ⬝ᵥ position B z) ≤ (s : ℚ) * normSq (position B z) := by
  have hp : (0 : ℚ) < s := by exact_mod_cast hs
  apply forall_congr'
  intro z
  rw [norm_sub_scale]
  constructor
  · intro e
    exact (le_of_mul_le_mul_left (a := (s : ℚ)) (by nlinarith only [e]) hp)
  · intro e
    nlinarith only [mul_le_mul_of_nonneg_left e hp.le]

private theorem parity_cons {d} (z : Coeff (d+1)) :
    parity z = (z 0 % 2).toNat + 2 * parity (fun i : Fin d => z i.succ) := by
  simp [parity, Fin.sum_univ_succ, pow_succ, Finset.mul_sum, mul_left_comm, mul_comm]

private theorem parity_bound {d} (z : Coeff d) : parity z < 2^d := by
  induction d with
  | zero => simp [parity]
  | succ d ih =>
    rw [parity_cons, pow_succ]
    have := ih (fun i => z i.succ)
    omega

private theorem parity_digit {d} {u v : Coeff d} (he : parity u = parity v) (i : Fin d) :
    u i % 2 = v i % 2 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [parity_cons, parity_cons] at he
    refine Fin.cases ?_ (fun j => ?_) i
    · omega
    · apply ih (u := fun k => u k.succ) (v := fun k => v k.succ)
      omega

private theorem parity_half {d} {u v : Coeff d} (he : parity u = parity v) :
    ∃ w : Coeff d, u - v = (2 : ℤ) • w := by
  refine ⟨fun i => (u i - v i) / 2, ?_⟩
  funext i
  have := parity_digit he i
  change u i - v i = 2 * ((u i - v i) / 2)
  omega

/-- A parity competitor gives the integral half-sum and half-difference. Both pieces are
strictly shorter, and their inner product measures the competitor's norm deficit. -/
private theorem acute_split {m d} {B : Mat m d} (h : FullColRank B) {z : Coeff d}
    (hz : z ≠ 0) (hr : ¬ Relevant B z) :
    ∃ a b : Coeff d, z = a+b ∧ 0 ≤ position B a ⬝ᵥ position B b ∧
      normSq (position B a) < normSq (position B z) ∧
      normSq (position B b) < normSq (position B z) ∧ a ≠ 0 ∧ b ≠ 0 := by
  classical
  have bad : ¬ ∀ u, parity u = parity z → u ≠ z → u ≠ -z → score B 0 z < score B 0 u :=
    fun good => hr ⟨hz, good⟩
  push Not at bad
  obtain ⟨u, hp, hpz, hnz, hlen⟩ := bad
  obtain ⟨b, eb⟩ := parity_half hp.symm
  let a := z-b
  have ea : z = a+b := by dsimp [a]; abel
  have eu : u = a-b := by
    dsimp [a]
    rw [two_zsmul] at eb
    ext i
    have e := congrFun eb i
    simp only [Pi.sub_apply, Pi.add_apply] at e ⊢
    omega
  have ha : a ≠ 0 := by intro e; apply hnz; rw [eu, ea, e]; simp
  have hb : b ≠ 0 := by intro e; apply hpz; rw [eu, ea, e]; simp
  simp only [score, zero_add, eu, ea, position_add, position_sub] at hlen
  have subnorm := norm_sub_scale (position B a) (position B b) 1
  simp only [one_smul, one_pow, one_mul, mul_one] at subnorm
  rw [norm_add, subnorm] at hlen
  refine ⟨a,b,ea,(by linarith),?_,?_,ha,hb⟩ <;> rw [ea,position_add,norm_add]
  · linarith [vec_pos h hb]
  · linarith [vec_pos h ha]

private theorem acute_induction {m d} {B : Mat m d} (h : FullColRank B) {P : Coeff d → Prop}
    (zero : P 0) (relevant : ∀ z, Relevant B z → P z)
    (add : ∀ a b, a ≠ 0 → b ≠ 0 → 0 ≤ position B a ⬝ᵥ position B b →
      P a → P b → P (a+b)) (z : Coeff d) : P z := by
  classical
  let weight (v : Coeff d) := (A4Math.cleared_normSq B v).choose
  have spec (v : Coeff d) : (weight v : ℚ) = (denLcm B : ℚ)^2 * normSq (position B v) :=
    (A4Math.cleared_normSq B v).choose_spec
  have mono {u v : Coeff d} (e : normSq (position B u) < normSq (position B v)) :
      weight u < weight v := by
    have hD : (0 : ℚ) < denLcm B := by exact_mod_cast denLcm_pos B
    exact_mod_cast (show (weight u : ℚ) < weight v by rw [spec, spec]; gcongr)
  induction z using (measure weight).wf.induction with
  | h z ih =>
    by_cases e : z = 0
    · simpa only [e] using zero
    by_cases r : Relevant B z
    · exact relevant z r
    obtain ⟨a,b,ha,hp,la,lb,na,nb⟩ := acute_split h e r
    exact ha ▸ add a b na nb hp (ih a (mono la)) (ih b (mono lb))

private theorem facets_bound {m d} {B : Mat m d} (h : FullColRank B)
    {V : List (Coeff d)} (hv : Facets B V) (x : Point m) {c : ℚ} (hc : 0 ≤ c)
    (bound : ∀ z ∈ V, 2*(x ⬝ᵥ position B z) ≤ c * normSq (position B z)) (z : Coeff d) :
    2*(x ⬝ᵥ position B z) ≤ c * normSq (position B z) := by
  apply acute_induction h (P := fun z => 2*(x ⬝ᵥ position B z) ≤ c * normSq (position B z))
  · simp [position_zero, normSq]
  · exact fun v r => bound v ((hv.2 v).mpr r)
  · intro a b _ _ hp ha hb
    rw [position_add, dotProduct_add, norm_add]
    nlinarith only [ha, hb, mul_nonneg hc hp]

private theorem view_value {d} {α : Type} (z : Fin d → α) : (vectorView z).read = z := by
  funext i
  simp [vectorView]

private theorem out_bind {α β : Type} (x : Run α) (f : α → Run β) :
    (x >>= f).out = (f x.out).out := rfl

private theorem out_pure {α : Type} (v : α) : (pure v : Run α).out = v := rfl

private theorem run_fold {α β : Type} (f : β → α → Run β) (l : List α) (b : β) :
    (l.foldlM f b).out = l.foldl (fun b a => (f b a).out) b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => exact ih (f b a).out

private def facetRatio {m d} (B : Mat m d) (x : Point m) (v : Coeff d) : ℚ :=
  2*(x ⬝ᵥ position B v) / normSq (position B v)

private theorem max_fold {α : Type} (key : α → ℚ) (l : List α) (b : ℚ × α) :
    let p := l.foldl (fun a v => if a.1 < key v then (key v,v) else a) b
    b.1 ≤ p.1 ∧ (∀ v ∈ l, key v ≤ p.1) ∧ (p = b ∨ p.2 ∈ l ∧ p.1 = key p.2) := by
  induction l generalizing b with
  | nil => simp
  | cons v l ih =>
    dsimp only [List.foldl_cons]
    split
    next e =>
      obtain ⟨base, bound, hit⟩ := ih (key v,v)
      refine ⟨e.le.trans base, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact base
        · exact bound w hw
      · right
        rcases hit with hit | ⟨mem, val⟩
        · rw [hit]; simp
        · exact ⟨List.mem_cons_of_mem _ mem, val⟩
    next e =>
      obtain ⟨base, bound, hit⟩ := ih b
      refine ⟨base, ?_, hit.imp_right (fun ⟨mem,val⟩ => ⟨List.mem_cons_of_mem _ mem,val⟩)⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (le_of_not_gt e).trans base
      · exact bound w hw

private theorem face_spec {m d} (B : Mat m d) (x : Point m) (V : List (Coeff d)) :
    let p := (face B x V).out
    0 ≤ p.1 ∧ (∀ v ∈ V, facetRatio B x v ≤ p.1) ∧
      (p = (0,0) ∨ p.2 ∈ V ∧ p.1 = facetRatio B x p.2) := by
  unfold face
  rw [run_fold]
  exact max_fold (facetRatio B x) V (0,0)

private theorem face_bounds {m d} {B : Mat m d} (h : FullColRank B)
    {V : List (Coeff d)} (hv : Facets B V) (x : Point m) (z : Coeff d) :
    2*(x ⬝ᵥ position B z) ≤ (face B x V).out.1 * normSq (position B z) := by
  have spec := face_spec B x V
  apply facets_bound h hv x spec.1 _ z
  intro v hm
  exact (div_le_iff₀ (vec_pos h ((hv.2 v).mp hm).1)).mp (spec.2.1 v hm)

/-- The comparisons at w and v+w bound the entire segment from x to x−aBv,
where v attains the maximal facet ratio a. -/
private theorem moved_face_bound {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (x : Point m) (a : ℚ) (v : Coeff d)
    (val : (face B x V).out.1 = a) {s : ℚ} (hs : 0 ≤ s) (step : s ≤ a)
    (tight : a*normSq (position B v) = 2*(x ⬝ᵥ position B v)) (w : Coeff d) :
    2*((x-s • position B v) ⬝ᵥ position B w) ≤ a*normSq (position B w) := by
  have left := face_bounds h hv x w
  have right := face_bounds h hv x (v+w)
  rw [val] at left
  rw [val,position_add,dotProduct_add,norm_add] at right
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
  by_cases sg : 0 ≤ position B v ⬝ᵥ position B w
  · nlinarith only [left,mul_nonneg hs sg]
  · nlinarith only [right,tight,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr step) (le_of_not_ge sg)]

/-- MV13 Lem. 3.6. A maximally violated facet decreases the norm and keeps
the rational residual in the doubled cell at the current scale. -/
theorem face_step {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (x : Point m) (s : ℕ) (hs : 0 < s) (start : InCell B (2*s) x)
    (cut : (s : ℚ) < (face B x V).out.1) :
    let y := x - (s : ℚ) • position B (face B x V).out.2
    InCell B (2*s) y ∧ normSq y < normSq x := by
  let p := (face B x V).out
  let a := p.1
  let v := p.2
  change (s : ℚ) < a at cut
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have a0 : 0 < a := hsQ.trans cut
  obtain ⟨mem, eqn⟩ : v ∈ V ∧ a = facetRatio B x v := by
    rcases (face_spec B x V).2.2 with e | e
    · simp [a,p,e] at a0
    · exact e
  have pos := vec_pos h ((hv.2 v).mp mem).1
  have tight : a * normSq (position B v) = 2*(x ⬝ᵥ position B v) :=
    (eq_div_iff pos.ne').mp eqn
  have cap : a ≤ 2*(s : ℚ) := by
    have e := ((cell_all B (2*s) (by omega) x).mp start) v
    push_cast at e
    exact (mul_le_mul_iff_left₀ pos).mp (tight.trans_le e)
  change InCell B (2*s) (x-(s : ℚ) • position B v) ∧ _
  constructor
  · apply (cell_all B (2*s) (by omega) _).mpr
    intro w
    push_cast
    exact (moved_face_bound h hv x a v rfl hsQ.le cut.le tight w).trans
      (mul_le_mul_of_nonneg_right cap (norm_nonneg _))
  · change normSq (x-(s : ℚ) • position B v) < normSq x
    rw [norm_sub_scale]
    have lt := mul_lt_mul_of_pos_right cut pos
    nlinarith only [mul_lt_mul_of_pos_left (lt.trans_eq tight) hsQ]

/-- MV13 Lem. 3.7 with k=2. Norm levels, including closed-cell ties, inject
into parity classes along a strictly decreasing CVPP2 walk. -/
theorem same_parity_level {m d} (B : Mat m d) (t : Point m) (s : ℕ) (u v : Coeff d)
    (eqv : parity u = parity v)
    (hu : InCell B (2*s) (t+(s : ℚ) • position B u))
    (hv : InCell B (2*s) (t+(s : ℚ) • position B v)) :
    normSq (t+(s : ℚ) • position B u) = normSq (t+(s : ℚ) • position B v) := by
  obtain ⟨w, hw⟩ := parity_half eqv
  have diff : (s : ℚ) • (position B u - position B v) =
      ((2*s : ℕ) : ℚ) • position B w := by
    rw [← position_sub, hw, position_smul, smul_smul]
    push_cast
    rw [mul_comm]
  have e : t + (s : ℚ) • position B u - ((2*s : ℕ) : ℚ) • position B w =
      t + (s : ℚ) • position B v := by rw [← diff, smul_sub]; abel
  have e' : t + (s : ℚ) • position B v - ((2*s : ℕ) : ℚ) • position B (-w) =
      t + (s : ℚ) • position B u := by rw [position_neg, smul_neg, ← diff, smul_sub]; abel
  exact le_antisymm (e ▸ hu w) (e' ▸ hv (-w))

private theorem cell_one_min {m d} (B : Mat m d) (t : Point m) (u : Coeff d) :
    InCell B 1 (t+position B u) ↔ ∀ v, score B t u ≤ score B t v := by
  constructor
  · intro e v
    simpa only [score, Nat.cast_one, one_smul, position_sub,
      show t+position B u-(position B u-position B v) = t+position B v by abel] using e (u-v)
  · intro e w
    simpa only [score, Nat.cast_one, one_smul, position_sub, add_sub_assoc] using e (u-w)

private theorem score_cross {m d} (B : Mat m d) (t : Point m) (u a b : Coeff d) :
    score B t (u+(a+b)) + score B t u =
    score B t (u+a) + score B t (u+b) + 2 * (position B a ⬝ᵥ position B b) := by
  simp only [score, position_add, ← add_assoc, norm_add, add_dotProduct]
  ring

/-- MV13 Lem. 3.8, tied closest residuals are joined by same-length facet
steps. The optimized array enumeration needs these edges on its first shell. -/
theorem tied_connected {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) (u v : Coeff d)
    (hu : InCell B 1 (t+position B u)) (hv' : InCell B 1 (t+position B v)) :
    Relation.ReflTransGen (fun a b => b-a ∈ V ∧ score B t a = score B t b) u v := by
  let R := fun (a b : Coeff d) => b-a ∈ V ∧ score B t a = score B t b
  have path (w : Coeff d) : ∀ u : Coeff d, (∀ v, score B t u ≤ score B t v) →
      (∀ v, score B t (u+w) ≤ score B t v) → Relation.ReflTransGen R u (u+w) := by
    induction w using acute_induction h with
    | zero =>
      intro u _ _
      rw [add_zero]
    | relevant w rel =>
      intro u first last
      exact Relation.ReflTransGen.single ⟨by simpa using (hv.2 w).mpr rel,
        le_antisymm (first _) (last _)⟩
    | add a b _ _ hp ia ib =>
      intro u first last
      have equal := le_antisymm (first _) (last u)
      have mid : score B t (u+a) = score B t u := by
        linarith only [score_cross B t u a b, equal, first (u+a), first (u+b), hp]
      have hm : ∀ v, score B t (u+a) ≤ score B t v := fun v => mid.trans_le (first v)
      rw [← add_assoc] at last ⊢
      exact (ia u first hm).trans (ib (u+a) hm last)
  have e : u+(v-u) = v := by abel
  simpa only [e] using path (v-u) u ((cell_one_min B t u).mp hu)
    (e.symm ▸ (cell_one_min B t v).mp hv')

private theorem walk_output {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (s fuel : ℕ)
    (z : Coeff d) : (walk B V t s (fuel+1) z).out =
    if (s : ℚ) < (face B (t+position B z) V).out.1 then
      (walk B V t s fuel (z - (s : ℤ) • (face B (t+position B z) V).out.2)).out
    else z := by
  let p := (face B (t+position B z) V).out
  change (if (s : ℚ) < p.1 then walk B V t s fuel (vectorView (z-(s : ℤ) • p.2)).read
    else pure z).out = _
  rw [view_value]
  split <;> simp_all [p]
  rfl

/-- MV13 Lem. 3.6–3.7 and 4.1, monotone residuals have distinct norm levels
indexed by mod-2 cosets, even if the closed cell has tied boundary points. -/
theorem walk_cell {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) (s : ℕ) (hs : 0 < s) (z : Coeff d)
    (start : InCell B (2*s) (t+position B z)) :
    InCell B s (t+position B (walk B V t s (2^d) z).out) := by
  classical
  let point (u : Coeff d) := t + position B (z+(s : ℤ) • u)
  have expand (u : Coeff d) : point u = (t+position B z) + (s : ℚ) • position B u := by
    simp only [point, position_add, position_smul, Int.cast_natCast, add_assoc]
  have go (n : ℕ) (u : Coeff d) (free : Finset ℕ) (cap : free.card ≤ n)
      (cell : InCell B (2*s) (point u))
      (unused : ∀ w, InCell B (2*s) (point w) → normSq (point w) ≤ normSq (point u) →
        parity w ∈ free) :
      InCell B s (t+position B (walk B V t s n (z+(s : ℤ) • u)).out) := by
    induction n generalizing u free with
    | zero =>
      have hm := unused u cell le_rfl
      have := Finset.card_pos.mpr ⟨_,hm⟩
      omega
    | succ n ih =>
      rw [walk_output]
      change InCell B s (t + position B (if (s : ℚ) < (face B (point u) V).out.1 then _ else _))
      split
      next cut =>
        let v := (face B (point u) V).out.2
        have eqz : z+(s : ℤ) • u - (s : ℤ) • v = z+(s : ℤ) • (u-v) := by rw [smul_sub]; abel
        change InCell B s (t + position B (walk B V t s n (z+(s : ℤ) • u-(s : ℤ) • v)).out)
        rw [eqz]
        have eqp : point (u-v) = point u - (s : ℚ) • position B v := by
          rw [expand, expand, position_sub, smul_sub]; abel
        have step := face_step h hv (point u) s hs cell cut
        change InCell B (2*s) (point u-(s : ℚ) • position B v) ∧ _ at step
        rw [← eqp] at step
        apply ih (u-v) (free.erase (parity u)) _ step.1
        · intro w cw lew
          apply Finset.mem_erase.mpr
          refine ⟨?_, unused w cw (lew.trans step.2.le)⟩
          intro same
          have eq := same_parity_level B (t+position B z) s w u same
            ((expand w) ▸ cw) ((expand u) ▸ cell)
          rw [← expand, ← expand] at eq
          linarith only [eq,lew,step.2]
        · rw [Finset.card_erase_of_mem (unused u cell le_rfl)]
          omega
      next stop =>
        apply (cell_all B s hs _).mpr
        intro w
        exact (face_bounds h hv (point u) w).trans
          (mul_le_mul_of_nonneg_right (le_of_not_gt stop) (norm_nonneg _))
  simpa only [smul_zero, add_zero] using go (2^d) 0 (Finset.range (2^d)) (by simp)
    (by simpa [point] using start) (fun w _ _ => Finset.mem_range.mpr (parity_bound w))

/-- MV13 Thm. 4.2 and Rem. 4.5. A target may have a perpendicular component. -/
theorem cvp_cell {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) :
    InCell B 1 (t+position B (cvp B V t).out) := by
  let down (n : ℕ) (z : Coeff d) := ((List.range n).reverse.foldlM
    (fun z i => walk B V t (2^i) (2^d) z) z).out
  have descend (n : ℕ) (z : Coeff d) (e : InCell B (2^n) (t+position B z)) :
      InCell B 1 (t+position B (down n z)) := by
    induction n generalizing z with
    | zero => exact e
    | succ n ih =>
      have step := walk_cell h hv t (2^n) (by positivity) z
        (by simpa only [pow_succ, Nat.mul_comm] using e)
      apply (show down (n+1) z = down n (walk B V t (2^n) (2^d) z).out by
        simp only [down, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.foldlM_cons]
        rfl) ▸ ih _ step
  let a := (face B t V).out.1
  let n := ⌈a⌉₊.size + 1
  apply descend n 0
  rw [position_zero, add_zero]
  apply (cell_all B (2^n) (by positivity) t).mpr
  have hn : ⌈a⌉₊ ≤ 2^n := by
    have small := Nat.lt_size_self ⌈a⌉₊
    dsimp [n]
    rw [pow_succ]
    omega
  have ha : a ≤ ((2^n : ℕ) : ℚ) := (Nat.le_ceil a).trans (by exact_mod_cast hn)
  intro w
  exact (face_bounds h hv t w).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

private theorem parity_of_digits {d} {u v : Coeff d} (e : ∀ i, u i % 2 = v i % 2) :
    parity u = parity v := by simp [parity, e]

private theorem parity_neg {d} (u : Coeff d) : parity (-u) = parity u := by
  apply parity_of_digits
  intro i
  change -u i % 2 = u i % 2
  omega

private theorem parity_reflect {d} (u v : Coeff d) : parity ((2 : ℤ) • v-u) = parity u := by
  apply parity_of_digits
  intro i
  change (2*v i-u i) % 2 = u i % 2
  omega

private def slot {d} (A : Table d) (j : ℕ) := A[j]?.join

private def Indexed {d} (A : Table d) : Prop :=
  A.size = 2^d ∧ ∀ j z b, slot A j = some (z,b) → parity z = j

private def Covers {m d} (B : Mat m d) (t : Point m) (A : Table d) (y : Coeff d) : Prop :=
  ∃ w b, slot A (parity y) = some (w,b) ∧ score B t w ≤ score B t y

private theorem slot_empty {d} (n j : ℕ) :
    slot (Array.replicate n none : Table d) j = none := by
  simp only [slot, Array.getElem?_replicate]
  split <;> rfl

private theorem indexed_empty (d : ℕ) : Indexed (Array.replicate (2^d) none : Table d) :=
  ⟨by simp, by simp [slot_empty]⟩

private theorem slot_set {d} (A : Table d) {i : ℕ} (hi : i < A.size) (w : Coeff d) (b) (j : ℕ) :
    slot (A.setIfInBounds i (some (w,b))) j = if i = j then some (w,b) else slot A j := by
  by_cases e : i = j
  · subst j; simp [slot,hi]
  · simp [slot,e]

private theorem indexed_set {d} {A : Table d} (valid : Indexed A) (z : Coeff d) (b) :
    Indexed (A.setIfInBounds (parity z) (some (z,b))) := by
  refine ⟨by simpa using valid.1, ?_⟩
  intro j w c eq
  rw [slot_set A (valid.1 ▸ parity_bound z)] at eq
  split at eq
  next e => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq); exact e
  next => exact valid.2 _ _ _ eq

private theorem covered_rep {m d} {B : Mat m d} {t : Point m} {A : Table d} (valid : Indexed A)
    (all : ∀ y, Covers B t A y) : Representatives B t (tableValues A) := by
  intro y
  obtain ⟨w,b,e,le⟩ := all y
  refine ⟨w, List.mem_filterMap.mpr ⟨some (w,b),?_,rfl⟩, valid.2 _ _ _ e, le⟩
  apply List.mem_iff_getElem?.mpr
  refine ⟨parity y,?_⟩
  rw [Array.getElem?_toList]
  unfold slot at e
  cases v : A[parity y]? with
  | none => simp [v] at e
  | some u => simp [v] at e; rw [e]

private def offer {m d} (B : Mat m d) (t : Point m) (A : Table d) (z : Coeff d) (b : Bool) :=
  if (slot A (parity z)).all (fun p => decide (score B t z < score B t p.1)) then
    A.setIfInBounds (parity z) (some (z,b)) else A

private theorem offer_spec {m d} (B : Mat m d) (t : Point m) {A : Table d} (idx : Indexed A)
    (z : Coeff d) (b : Bool) :
    let T := offer B t A z b
    Indexed T ∧ Covers B t T z ∧ ∀ y, Covers B t A y → Covers B t T y := by
  unfold offer
  split
  next ok =>
    refine ⟨indexed_set idx _ _, ⟨z,b,by rw [slot_set _ (idx.1 ▸ parity_bound z), ite_eq_left rfl],le_rfl⟩,?_⟩
    intro y cy
    obtain ⟨w,f,e,le⟩ := cy
    by_cases same : parity z = parity y
    · have less : score B t z < score B t w := by simpa [same,e] using ok
      exact ⟨z,b,by rw [slot_set _ (idx.1 ▸ parity_bound z), ite_eq_left same],less.le.trans le⟩
    · exact ⟨w,f,by rw [slot_set _ (idx.1 ▸ parity_bound z), ite_eq_right same,e],le⟩
  next no =>
    refine ⟨idx,?_,fun _ e => e⟩
    cases old : slot A (parity z) with
    | none => simp [old] at no
    | some p => exact ⟨p.1,p.2,old,by simpa [old] using no⟩

private theorem covers_le {m d} {B : Mat m d} {t : Point m} {A : Table d} {x y : Coeff d}
    (c : Covers B t A x) (p : parity x = parity y) (le : score B t x ≤ score B t y) :
    Covers B t A y := by
  obtain ⟨w,b,old,l⟩ := c
  exact ⟨w,b,p ▸ old,l.trans le⟩

private theorem parity_shift {d} (z w : Coeff d) : parity (z-(2 : ℤ) • w) = parity z := by
  apply parity_of_digits
  intro i
  change (z i-2*w i)%2=z i%2
  omega

private theorem parity_add_right {d} {u v : Coeff d} (p : parity u = parity v) (w : Coeff d) :
    parity (u+w) = parity (v+w) := by
  apply parity_of_digits
  intro i
  have e := parity_digit p i
  change (u i+w i)%2=(v i+w i)%2
  omega

private theorem cell_two_min {m d} (B : Mat m d) (t : Point m) (y : Coeff d) :
    InCell B 2 (t+position B y) ↔ ∀ u, parity u = parity y → score B t y ≤ score B t u := by
  constructor
  · intro c u p
    obtain ⟨w,eq⟩ := parity_half p.symm
    have e : position B y-position B u = (2 : ℚ) • position B w := by
      rw [← position_sub,eq,position_smul]; norm_num
    simpa only [score,Nat.cast_ofNat,← e,show t+position B y-(position B y-position B u) =
      t+position B u by abel] using c w
  · intro lower w
    have e := lower (y-(2 : ℤ) • w) (parity_shift y w)
    simpa only [score,Nat.cast_ofNat,position_sub,position_smul,Int.cast_ofNat,add_sub_assoc] using e

private theorem interior_unique {m d} {B : Mat m d} (h : FullColRank B) (t : Point m) (y u : Coeff d)
    {c : ℚ} (small : c < 2)
    (interior : ∀ w, 2*((t+position B y) ⬝ᵥ position B w) ≤ c*normSq (position B w))
    (p : parity u = parity y) (le : score B t u ≤ score B t y) : u = y := by
  obtain ⟨w,eq⟩ := parity_half p.symm
  by_contra ne
  have nw : w ≠ 0 := by intro ew; rw [ew,smul_zero,sub_eq_zero] at eq; exact ne eq.symm
  have delta : position B y-position B u = (2 : ℚ) • position B w := by
    rw [← position_sub,eq,position_smul]; norm_num
  have e : t+position B y - (2 : ℚ) • position B w = t+position B u := by rw [← delta]; abel
  simp only [score,← e,norm_sub_scale] at le
  linarith only [le,interior w,mul_lt_mul_of_pos_right small (vec_pos h nw)]

private theorem enum_predecessor {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) (y : Coeff d)
    (minimum : ∀ u, parity u = parity y → score B t y ≤ score B t u)
    (outer : ¬ InCell B 1 (t+position B y)) :
    ∃ p, score B t p < score B t y ∧ ∀ u, parity u = parity p → score B t u ≤ score B t p →
      ∃ v ∈ V, parity (u+v) = parity y ∧ score B t u ≤ score B t (u+v) ∧
        score B t (u+v) ≤ score B t y := by
  let x := t+position B y
  let a := (face B x V).out.1
  let v := (face B x V).out.2
  have one : 1 < a := by
    by_contra! low
    apply outer
    apply (cell_all B 1 (by decide) x).mpr
    intro w
    exact (face_bounds h hv x w).trans (mul_le_mul_of_nonneg_right low (norm_nonneg _))
  have mem : v ∈ V ∧ a = facetRatio B x v := by
    rcases (face_spec B x V).2.2 with e | e
    · norm_num [a,e] at one
    · exact e
  have pos := vec_pos h ((hv.2 v).mp mem.1).1
  have tight := (eq_div_iff pos.ne').mp mem.2
  have doubled := (cell_two_min B t y).mpr minimum
  have bound := (cell_all B 2 (by decide) x).mp doubled v
  have cap : a ≤ 2 := (mul_le_mul_iff_left₀ pos).mp (tight.trans_le bound)
  let p := y-v
  have sub : t+position B p = x-position B v := by simp only [p,x,position_sub,add_sub_assoc]
  have step : score B t p < score B t y := by
    have calcNorm := norm_sub_scale x (position B v) 1
    simp only [one_smul,one_pow,one_mul,mul_one] at calcNorm
    change normSq (t+position B p) < normSq x
    rw [sub,calcNorm]
    nlinarith only [tight,mul_lt_mul_of_pos_right one pos]
  refine ⟨p,step,?_⟩
  intro u par le
  have py : p+v=y := sub_add_cancel _ _
  have par' : parity (u+v) = parity y := py ▸ parity_add_right par v
  refine ⟨v,mem.1,par',le.trans (step.le.trans (minimum _ par')),?_⟩
  rcases cap.lt_or_eq with inside | edge
  · have boundP (w : Coeff d) : 2*((t+position B p) ⬝ᵥ position B w) ≤ a*normSq (position B w) := by
      rw [sub]
      simpa only [one_smul] using moved_face_bound h hv x a v rfl zero_le_one one.le tight w
    rw [interior_unique h t p u inside boundP par le, py]
  · -- At ratio two, u+v and u−v have the target parity. Their average squared
    -- length bounds each one once the target is known to minimize that coset.
    have pminus : parity (u-v) = parity y := by
      have e : u+v-(2 : ℤ) • v = u-v := by rw [two_zsmul]; abel
      exact e ▸ (parity_shift (u+v) v).trans par'
    have other := minimum _ pminus
    have sc := score_cross B t u v (-v)
    simp only [add_neg_cancel,add_zero,← sub_eq_add_neg,position_neg,dotProduct_neg,← norm_dot] at sc
    have ns := norm_sub_scale x (position B v) 1
    simp only [one_smul,one_pow,one_mul,mul_one] at ns
    change normSq (t+position B u) ≤ normSq (t+position B p) at le
    rw [sub,ns] at le
    change score B t (u+v) ≤ normSq x
    change normSq x ≤ score B t (u-v) at other
    change score B t u ≤ _ at le
    rw [edge] at tight
    linarith only [le,tight,sc,other]

private theorem score_wf {m d} (B : Mat m d) (t : Point m) :
    WellFounded (fun u v : Coeff d => score B t u < score B t v) := by
  let M : Mat m (d+1) := fun i => Fin.snoc (B i) (t i)
  let w (u : Coeff d) : Coeff (d+1) := Fin.snoc u 1
  have q (u : Coeff d) : position M (w u) = t+position B u := by
    funext i
    simp [M,w,position,Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,add_comm]
  let n (u : Coeff d) := (A4Math.cleared_normSq M (w u)).choose
  apply Subrelation.wf (r := fun a b => n a < n b) _ (measure n).wf
  intro u v e
  have E (s : Coeff d) : (n s : ℚ) = (denLcm M : ℚ)^2 * score B t s := by
    rw [score,← q]
    exact (A4Math.cleared_normSq M (w s)).choose_spec
  have pos : (0 : ℚ) < denLcm M := by exact_mod_cast denLcm_pos M
  exact_mod_cast (show (n u : ℚ) < n v by rw [E,E]; gcongr)

private theorem closed_covers {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) (z : Coeff d) (hz : InCell B 1 (t+position B z))
    (A : Table d) (idx : Indexed A) (seed : Covers B t A z)
    (closed : ∀ u b, slot A (parity u) = some (u,b) → ∀ v ∈ V,
      score B t u ≤ score B t (u+v) → Covers B t A (u+v)) :
    Representatives B t (tableValues A) := by
  apply covered_rep idx
  have first (y : Coeff d) (cell : InCell B 1 (t+position B y)) : Covers B t A y := by
    have path := tied_connected h hv t z y hz cell
    have along : score B t z = score B t y ∧ Covers B t A y := by
      clear cell
      induction path with
      | refl => exact ⟨rfl,seed⟩
      | @tail u y path edge ih =>
        obtain ⟨w,b,old,small⟩ := ih.2
        have wpar := idx.2 _ _ _ old
        have cu : InCell B 1 (t+position B u) := (cell_one_min B t u).mpr
          (fun k => ih.1.symm.trans_le ((cell_one_min B t z).mp hz k))
        have wu := interior_unique h t u w (by norm_num : (1 : ℚ) < 2)
          ((cell_all B 1 (by decide) _).mp cu) wpar small
        subst w
        have ey : u+(y-u)=y := by abel
        refine ⟨ih.1.trans edge.2,?_⟩
        simpa only [ey] using closed u b old (y-u) edge.1 (ey.symm ▸ edge.2.le)
    exact along.2
  intro y
  induction y using (score_wf B t).induction with
  | h y ih =>
    by_cases minY : ∀ u, parity u = parity y → score B t y ≤ score B t u
    · by_cases cell : InCell B 1 (t+position B y)
      · exact first y cell
      obtain ⟨p,lt,edge⟩ := enum_predecessor h hv t y minY cell
      obtain ⟨u,b,old,le⟩ := ih p lt
      have par := idx.2 _ _ _ old
      obtain ⟨v,mem,pv,up,down⟩ := edge u par le
      exact covers_le (closed u b (par.symm ▸ old) v mem up) pv down
    · push Not at minY
      obtain ⟨u,par,lt⟩ := minY
      exact covers_le (ih u lt) par lt.le

private abbrev Candidate (d : ℕ) := Option (ℕ × ℚ × Coeff d)

private def popSlot {m d} (B : Mat m d) (t : Point m) (A : Table d) (o : Candidate d) (j : ℕ) :
    Candidate d :=
  match slot A j with
  | some (z,true) =>
    match o with
    | none => some (j,score B t z,z)
    | some p => if score B t z < p.2.1 then some (j,score B t z,z) else o
  | _ => o

private def PopSpec {m d} (B : Mat m d) (t : Point m) (A : Table d) (L : List ℕ) :
    Candidate d → Prop
  | none => ∀ j ∈ L, ∀ z, slot A j ≠ some (z,true)
  | some (j,q,z) => slot A j = some (z,true) ∧ q = score B t z ∧
    ∀ k ∈ L, ∀ w, slot A k = some (w,true) → q ≤ score B t w

private theorem pop_consider {m d} (B : Mat m d) (t : Point m) (A : Table d)
    (L : List ℕ) (o : Candidate d) (ok : PopSpec B t A L o) (j : ℕ) :
    PopSpec B t A (L++[j]) (popSlot B t A o j) := by
  have absent (no : ∀ z, slot A j ≠ some (z,true)) : PopSpec B t A (L++[j]) o := by
    cases o with
    | none =>
      intro k hk z
      rcases List.mem_append.mp hk with hk | hk
      · exact ok k hk z
      · simpa only [List.mem_singleton.mp hk] using no z
    | some p =>
      obtain ⟨i,q,z⟩ := p
      exact ⟨ok.1,ok.2.1,by
        intro k hk w e
        rcases List.mem_append.mp hk with hk | hk
        · exact ok.2.2 k hk w e
        · exact (no w ((List.mem_singleton.mp hk) ▸ e)).elim⟩
  cases es : slot A j with
  | none => simpa [popSlot,es] using absent (by simp [es])
  | some p =>
    obtain ⟨v,b⟩ := p
    cases b with
    | false => simpa [popSlot,es] using absent (by simp [es])
    | true =>
      simp only [popSlot,es]
      cases o with
      | none =>
        refine ⟨es,rfl,?_⟩
        intro k hk w e
        rcases List.mem_append.mp hk with hk | hk
        · exact (ok k hk w e).elim
        · have eq := es.symm.trans ((List.mem_singleton.mp hk) ▸ e)
          obtain rfl : v = w := congrArg Prod.fst (Option.some.inj eq)
          exact le_rfl
      | some p =>
        obtain ⟨i,q,z⟩ := p
        change PopSpec B t A (L++[j]) (if score B t v < q then some (j,score B t v,v) else some (i,q,z))
        split
        next less =>
          refine ⟨es,rfl,?_⟩
          intro k hk w e
          rcases List.mem_append.mp hk with hk | hk
          · exact less.le.trans (ok.2.2 k hk w e)
          · have eq := es.symm.trans ((List.mem_singleton.mp hk) ▸ e)
            obtain rfl : v = w := congrArg Prod.fst (Option.some.inj eq)
            exact le_rfl
        next ge =>
          refine ⟨ok.1,ok.2.1,?_⟩
          intro k hk w e
          rcases List.mem_append.mp hk with hk | hk
          · exact ok.2.2 k hk w e
          · have eq := es.symm.trans ((List.mem_singleton.mp hk) ▸ e)
            obtain rfl : v = w := congrArg Prod.fst (Option.some.inj eq)
            exact le_of_not_gt ge

private theorem pop_spec {m d} (B : Mat m d) (t : Point m) (A : Table d) :
    PopSpec B t A (List.range A.size) (popIndex B t A).out := by
  have fold (L : List ℕ) : PopSpec B t A L (L.foldl (popSlot B t A) none) := by
    induction L using List.reverseRecOn with
    | nil => intro j mem; simp at mem
    | append_singleton L j ih =>
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using pop_consider B t A L _ ih j
  unfold popIndex
  rw [run_fold]
  convert fold (List.range A.size) using 2
  funext best i
  unfold popSlot slot
  cases e : A[i]?.join with
  | none => rfl
  | some p => obtain ⟨z,b⟩ := p; cases b <;> rfl

private def PendingAbove {m d} (B : Mat m d) (t : Point m) (A : Table d) (q : ℚ) :=
  ∀ j z, slot A j = some (z,true) → q ≤ score B t z

private def FinishedBelow {m d} (B : Mat m d) (t : Point m) (A : Table d) (q : ℚ) :=
  ∀ j z, slot A j = some (z,false) → score B t z ≤ q

private theorem offer_pending {m d} (B : Mat m d) (t : Point m) {A : Table d} (idx : Indexed A)
    (q : ℚ) (lower : PendingAbove B t A q) (upper : FinishedBelow B t A q)
    (z : Coeff d) (ge : q ≤ score B t z) :
    let T := offer B t A z true
    PendingAbove B t T q ∧ ∀ j w, slot T j = some (w,false) ↔ slot A j = some (w,false) := by
  unfold offer
  split
  next yes =>
    have lt : parity z < A.size := idx.1 ▸ parity_bound z
    constructor
    · intro j w ew
      rw [slot_set A lt] at ew
      split at ew
      · obtain rfl : z = w := congrArg Prod.fst (Option.some.inj ew)
        exact ge
      · exact lower _ _ ew
    · intro j w
      rw [slot_set A lt]
      split
      next e =>
        constructor
        · simp
        · intro old
          have small : score B t z < score B t w := by simpa [e,old] using yes
          exact (small.not_ge ((upper _ _ old).trans ge)).elim
      next => rfl
  next => exact ⟨lower, fun _ _ => Iff.rfl⟩

private theorem relax_value {m d} (B : Mat m d) (t : Point m) (u : Coeff d) (q : ℚ)
    (A : Table d) (v : Coeff d) :
    (relax B t u q A v).out = if q ≤ score B t (u+v) then offer B t A (u+v) true else A := by
  unfold relax
  rw [view_value]
  unfold offer slot
  by_cases le : q ≤ score B t (u+v) <;> cases old : A[parity (u+v)]?.join with
  | none => simp [arithmetic, le,old]
  | some p => simp [arithmetic, le,old]

private structure ScanResult {m d} (B : Mat m d) (t : Point m) (A : Table d) (u : Coeff d)
    (q : ℚ) (V : List (Coeff d)) (T : Table d) : Prop where
  indexed : Indexed T
  mono : ∀ y, Covers B t A y → Covers B t T y
  neighbors : ∀ v ∈ V, q ≤ score B t (u+v) → Covers B t T (u+v)
  lower : PendingAbove B t T q
  finished : ∀ j w, slot T j = some (w,false) ↔ slot A j = some (w,false)

private theorem relax_scan {m d} (B : Mat m d) (t : Point m) (A : Table d) (u : Coeff d) (q : ℚ)
    (V : List (Coeff d)) (idx : Indexed A) (lower : PendingAbove B t A q)
    (upper : FinishedBelow B t A q) :
    ScanResult B t A u q V (V.foldlM (relax B t u q) A).out := by
  induction V generalizing A with
  | nil => exact ⟨idx,fun _ e => e,by simp,lower,fun _ _ => Iff.rfl⟩
  | cons v V ih =>
    let N := (relax B t u q A v).out
    have step : ScanResult B t A u q [v] N := by
      dsimp only [N]
      rw [relax_value]
      split
      next ge =>
        obtain ⟨val,found,mono⟩ := offer_spec B t idx (u+v) true
        obtain ⟨low,old⟩ := offer_pending B t idx q lower upper (u+v) ge
        exact ⟨val,mono,by simpa using (fun _ : q ≤ score B t (u+v) => found),low,old⟩
      next lt => exact ⟨idx,fun _ e => e,by simp [lt],lower,fun _ _ => Iff.rfl⟩
    have later := ih N step.indexed step.lower (fun j w e => upper j w ((step.finished j w).mp e))
    refine ⟨later.indexed,fun y e => later.mono y (step.mono y e),?_,later.lower,
      fun j w => (later.finished j w).trans (step.finished j w)⟩
    intro v' mem ge
    rcases List.mem_cons.mp mem with rfl | mem
    · exact later.mono _ (step.neighbors _ (by simp) ge)
    · exact later.neighbors _ mem ge

/-- Each pop removes its address from free. The threshold bounds pending scores from
below and settled scores from above, so a later relaxation preserves every settled slot. -/
private structure QueueState {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (seed : Coeff d) (A : Table d) (free : Finset ℕ) (lo : ℚ) : Prop where
  indexed : Indexed A
  initial : Covers B t A seed
  pending : PendingAbove B t A lo
  finished : FinishedBelow B t A lo
  outside : ∀ j, j < 2^d → j ∉ free → ∃ w, slot A j = some (w,false)
  neighbors : ∀ j w, slot A j = some (w,false) → ∀ v ∈ V,
    score B t w ≤ score B t (w+v) → Covers B t A (w+v)

private theorem queue_pop {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (seed : Coeff d) (A : Table d) (free : Finset ℕ) (lo : ℚ)
    (st : QueueState B t V seed A free lo) (u : Coeff d)
    (old : slot A (parity u) = some (u,true)) (min : PendingAbove B t A (score B t u)) :
    let mark := A.setIfInBounds (parity u) (some (u,false))
    let T := (V.foldlM (relax B t u (score B t u)) mark).out
    parity u ∈ free ∧ QueueState B t V seed T (free.erase (parity u)) (score B t u) := by
  let i := parity u
  let q := score B t u
  let mark := A.setIfInBounds i (some (u,false))
  have access (j : ℕ) : slot mark j = if i=j then some (u,false) else slot A j :=
    slot_set A (st.indexed.1 ▸ parity_bound u) u false j
  have member : i ∈ free := by
    by_contra no
    obtain ⟨w,ew⟩ := st.outside i (parity_bound u) no
    exact Bool.noConfusion (congrArg Prod.snd (Option.some.inj (old.symm.trans ew)))
  have set : ∀ j w, slot mark j = some (w,false) ↔ (j=i ∧ w=u) ∨ slot A j = some (w,false) := by
    intro j w
    rw [access]
    by_cases e : i = j
    · subst j
      have prev : slot A i = some (u,true) := old
      simp [prev,eq_comm]
    · simp [e,Ne.symm e]
  have mono (y : Coeff d) (cy : Covers B t A y) : Covers B t mark y := by
    obtain ⟨w,b,ew,le⟩ := cy
    by_cases e : i=parity y
    · have eq := old.symm.trans (e.symm ▸ ew)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨u,false,by simp only [access,ite_eq_left e],le⟩
    · exact ⟨w,b,by rw [access,ite_eq_right e,ew],le⟩
  have low : PendingAbove B t mark q := by
    intro j w ew
    rw [access] at ew
    split at ew
    · simp at ew
    · exact min _ _ ew
  have high : FinishedBelow B t mark q := by
    intro j w ew
    rcases (set j w).mp ew with ⟨_,rfl⟩ | prev
    · exact le_rfl
    · exact (st.finished _ _ prev).trans (st.pending _ _ old)
  have scan := relax_scan B t mark u q V (indexed_set st.indexed u false) low high
  refine ⟨member,scan.indexed,scan.mono _ (mono _ st.initial),scan.lower,
    fun j w e => high j w ((scan.finished _ _).mp e),?_,?_⟩
  · intro j jb miss
    by_cases e : j=i
    · exact ⟨u,(scan.finished _ _).mpr ((set _ _).mpr (.inl ⟨e,rfl⟩))⟩
    · have fj : j ∉ free := fun m => miss (Finset.mem_erase.mpr ⟨e,m⟩)
      obtain ⟨w,ew⟩ := st.outside j jb fj
      exact ⟨w,(scan.finished _ _).mpr ((set _ _).mpr (.inr ew))⟩
  · intro j w ew v mem le
    rcases (set _ _).mp ((scan.finished _ _).mp ew) with ⟨_,rfl⟩ | prev
    · exact scan.neighbors _ mem le
    · exact scan.mono _ (mono _ (st.neighbors _ _ prev v mem le))

private theorem queue_initial {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d) :
    let A : Table d := Array.replicate (2^d) none
    QueueState B t V z (A.setIfInBounds (parity z) (some (z,true))) (Finset.range (2^d))
      (score B t z) := by
  let A : Table d := Array.replicate (2^d) none
  let T := A.setIfInBounds (parity z) (some (z,true))
  have access (j : ℕ) : slot T j = if parity z = j then some (z,true) else none := by
    rw [show slot T j = _ from slot_set A (by simpa [A] using parity_bound z) z true j,slot_empty]
  have empty (j : ℕ) (w : Coeff d) : slot T j ≠ some (w,false) := by simp [access]
  refine ⟨indexed_set (indexed_empty d) _ _, ⟨z,true,by rw [access,ite_eq_left rfl],le_rfl⟩,?_,
    fun j w e => (empty j w e).elim,fun j lj no => (no (Finset.mem_range.mpr lj)).elim,
    fun j w e => (empty j w e).elim⟩
  intro j w ew
  rw [access] at ew
  split at ew
  · obtain rfl : z=w := congrArg Prod.fst (Option.some.inj ew)
    exact le_rfl
  · contradiction

private theorem enumerate_loop_correct {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) (z : Coeff d) (hz : InCell B 1 (t+position B z))
    (n : ℕ) (A : Table d) (free : Finset ℕ) (lo : ℚ) (st : QueueState B t V z A free lo)
    (cap : free.card ≤ n) :
    Representatives B t (tableValues (enumerateLoop B V t n A).out) := by
  have finish {A : Table d} {free : Finset ℕ} {lo : ℚ} (st : QueueState B t V z A free lo)
      (absent : ∀ j w, slot A j ≠ some (w,true)) : Representatives B t (tableValues A) := by
    apply closed_covers h hv t z hz A st.indexed st.initial
    intro w b e
    cases b with
    | true => exact (absent _ _ e).elim
    | false => exact st.neighbors _ _ e
  induction n generalizing A free lo with
  | zero =>
    apply finish st
    intro j w pending
    have zero : free = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨u,old⟩ := st.outside j ((st.indexed.2 _ _ _ pending) ▸ parity_bound w) (by simp [zero])
    simp [pending] at old
  | succ n ih =>
    have spec := pop_spec B t A
    cases best : (popIndex B t A).out with
    | none =>
      have no : ∀ j w, slot A j ≠ some (w,true) := by
        intro j w e
        have b : j < A.size := st.indexed.1 ▸ (st.indexed.2 _ _ _ e) ▸ parity_bound w
        rw [best] at spec
        exact spec j (List.mem_range.mpr b) w e
      simpa only [enumerateLoop,out_bind,best,out_pure] using finish st no
    | some p =>
      obtain ⟨j,q,u⟩ := p
      rw [best] at spec
      obtain ⟨old,rfl,lowest⟩ := spec
      obtain rfl : parity u = j := st.indexed.2 _ _ _ old
      have low : PendingAbove B t A (score B t u) := by
        intro k w e
        have p := st.indexed.2 _ _ _ e
        exact lowest k (List.mem_range.mpr (st.indexed.1 ▸ p ▸ parity_bound w)) w e
      obtain ⟨mem,next⟩ := queue_pop B t V z A free lo st u old low
      simp only [enumerateLoop,out_bind,best]
      apply ih _ _ _ next
      rw [Finset.card_erase_of_mem mem]
      omega

/-- MV13 Lem. 5.2 (including its equal-distance case, Lem. 3.8). Each pop
uses a single parity slot, every final slot attains the coset minimum. -/
theorem enumerate_seeded {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) (z : Coeff d) (hz : InCell B 1 (t+position B z)) :
    Representatives B t (enumerateFrom B V t z).out := by
  exact enumerate_loop_correct h hv t z hz (2^d) _ _ _ (queue_initial B t V z) (by simp)

/-- MV13 Lem. 5.2 with the deterministic CVPP seed. -/
theorem enumerate_correct {m d} {B : Mat m d} (h : FullColRank B) {V : List (Coeff d)}
    (hv : Facets B V) (t : Point m) : Representatives B t (enumerate B V t).out :=
  enumerate_seeded h hv t _ (cvp_cell h hv t)

open A4Math Preprocessing InnerProductSpace in
private theorem real_sq {m} (x : Point m) : (normSq x : ℝ) = ‖toE x‖^2 := by
  rw [norm_dot, ← inner_toE, real_inner_self_eq_norm_sq]

private theorem gs_real {m d} (B : Mat m d) (j : Fin d) : (gsSq B j : ℝ) = ‖gs B j‖^2 := by
  rw [gsSq,real_sq,Preprocessing.rationalGS_spec]

open A4Math Preprocessing in
private theorem gs_positive {m d} {B : Mat m d} (h : FullColRank B) (j : Fin d) :
    0 < gsSq B j := by
  apply norm_pos
  intro zero
  let F := prefixMatrix B j
  have ep := gs_eq_projected_prefix B j (prefixMatrix_fullColRank B h j)
  rw [← rationalGS_spec B j,zero] at ep
  have eq := A4.orthogonalProjection_residual F (col B j)
  rw [toE_injective ep.symm,sub_zero,Matrix.mulVec_eq_sum] at eq
  apply h.notMem_span_image (x := j) (s := Set.Iio j) (by simp)
  rw [eq]
  apply Submodule.sum_mem
  intro a _
  rw [op_smul_eq_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨a.val,lt_trans a.isLt j.isLt⟩,a.isLt,rfl⟩

open A4Math InnerProductSpace in
private theorem layer_lower {m r} (B : Mat m (r+1)) (z : Coeff (r+1)) :
    (z (Fin.last r) : ℚ)^2 * gsSq B (Fin.last r) ≤ score B 0 z := by
  let j := Fin.last r
  let x := toE (position B z)
  have inner_eq : inner ℝ x (gs B j) = (z j : ℝ)*‖gs B j‖^2 := by
    dsimp only [x,position]
    rw [toE_mulVec,sum_inner,Finset.sum_eq_single j]
    · simp [real_inner_smul_left,inner_col_gs_self]
    · intro i _ ne
      rw [real_inner_smul_left,real_inner_comm]
      have ort : inner ℝ (gs B j) (toE (col B i)) = 0 :=
        gramSchmidt_inv_triangular ℝ _ (Fin.lt_last_iff_ne_last.mpr ne)
      rw [ort,mul_zero]
    · simp
  have b := abs_real_inner_le_norm x (gs B j)
  rw [inner_eq,abs_mul,abs_of_nonneg (sq_nonneg ‖gs B j‖)] at b
  have le : |(z j : ℝ)| * ‖gs B j‖ ≤ ‖x‖ := by
    by_cases hp : ‖gs B j‖ = 0
    · simp [hp]
    apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (_root_.norm_nonneg _) (Ne.symm hp))).mp
    nlinarith only [b]
  have le2 := mul_self_le_mul_self (mul_nonneg (abs_nonneg _) (_root_.norm_nonneg _)) le
  have final : (z j : ℝ)^2 * (gsSq B j : ℝ) ≤ (score B 0 z : ℝ) := by
    rw [gs_real,score,zero_add,real_sq]
    simpa only [← sq, mul_pow,sq_abs] using le2
  exact_mod_cast final

open A4Math Preprocessing InnerProductSpace in
private theorem parity_radius {m d} (B : Mat m d) (z : Coeff d) :
    ∃ w, parity w = parity z ∧ score B 0 w ≤ ∑ j, gsSq B j := by
  -- Nearest-plane rounding of Bz/2 gives a correction u. Doubling the residual
  -- preserves the parity of z and bounds each Gram–Schmidt coefficient by one.
  let y := (1/2 : ℚ) • position B z
  let u := reductionCoefficients B d le_rfl y
  let w := z-(2 : ℤ) • u
  let X := toE (position B w)
  have res : position B w = (2 : ℚ) • (y-position B u) := by
    simp only [w,y,position_sub,position_smul,Int.cast_ofNat,smul_sub,smul_smul]
    norm_num
  have small (i : Fin d) : |inner ℝ X (gs B i)| ≤ ‖gs B i‖^2 := by
    have e := (reductionCoefficients_spec B d le_rfl y).2 i i.isLt
    change 2 * |inner ℝ (toE (y-position B u)) (gs B i)| ≤ _ at e
    simpa only [X,res,toE_smul,real_inner_smul_left,abs_mul,Rat.cast_ofNat,abs_two] using e
  have mem : X ∈ Submodule.span ℝ (Set.range (gs B)) := by
    change _ ∈ Submodule.span ℝ (Set.range (gramSchmidt ℝ _))
    rw [span_gramSchmidt]
    exact toE_mulVec_mem_span _ _
  obtain ⟨c,repr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  have coord (i : Fin d) : inner ℝ X (gs B i) = c i * ‖gs B i‖^2 := by
    rw [← repr,sum_inner,Finset.sum_eq_single i]
    · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    · intro k _ ne
      rw [real_inner_smul_left, show inner ℝ (gs B k) (gs B i) = 0 from gramSchmidt_orthogonal ℝ _ ne,
        mul_zero]
    · simp
  have terms (i : Fin d) : c i * inner ℝ X (gs B i) ≤ ‖gs B i‖^2 := by
    have si := small i
    rw [coord, abs_mul, abs_of_nonneg (sq_nonneg ‖gs B i‖)] at si
    by_cases zero : ‖gs B i‖^2 = 0
    · simp [coord,zero]
    have pos := (sq_nonneg ‖gs B i‖).lt_of_ne (Ne.symm zero)
    have absle : |c i| ≤ 1 := (mul_le_mul_iff_left₀ pos).mp (si.trans_eq (one_mul _).symm)
    rw [coord, ← mul_assoc]
    apply (mul_le_mul_of_nonneg_right _ pos.le).trans_eq (one_mul _)
    nlinarith [abs_le.mp absle |>.1, abs_le.mp absle |>.2, sq_abs (c i),
      mul_self_le_mul_self (abs_nonneg _) absle]
  have bound : ‖X‖^2 ≤ ∑ i, ‖gs B i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [← repr]
    simp only [inner_sum, real_inner_smul_right]
    exact Finset.sum_le_sum fun i _ => terms i
  refine ⟨w,?_,?_⟩
  · unfold parity
    apply Finset.sum_congr rfl
    intro i _
    have e : w i % 2 = z i % 2 := by change (z i-2*u i)%2=z i%2; omega
    rw [e]
  · have e : (score B 0 w : ℝ) ≤ ((∑ i, gsSq B i : ℚ) : ℝ) := by
      simpa only [score, zero_add, real_sq, Rat.cast_sum, gs_real] using bound
    exact_mod_cast e

private theorem bounded_layer {m r} {B : Mat m (r+1)} (h : FullColRank B) (z : Coeff (r+1)) :
    ∃ w, parity w = parity z ∧ score B 0 w ≤ score B 0 z ∧
      (w (Fin.last r)).natAbs < layerFuel B := by
  let S := ∑ j, gsSq B j
  let g := gsSq B (Fin.last r)
  have gp : 0 < g := gs_positive h _
  obtain ⟨u,pu,su⟩ := parity_radius B z
  have witness : ∃ w, parity w = parity z ∧ score B 0 w ≤ score B 0 z ∧ score B 0 w ≤ S := by
    by_cases e : score B 0 z ≤ S
    · exact ⟨z,rfl,le_rfl,e⟩
    · exact ⟨u,pu,su.trans (le_of_not_ge e),su⟩
  obtain ⟨w,p,l,b⟩ := witness
  refine ⟨w,p,l,?_⟩
  let k := (w (Fin.last r)).natAbs
  have sk : (k : ℚ)^2 * g ≤ S := by
    simpa only [k, Nat.cast_natAbs, Int.cast_abs, sq_abs] using (layer_lower B w).trans b
  have cap : (k^2 : ℕ) ≤ ⌈S/g⌉₊ := by
    exact_mod_cast (show (k : ℚ)^2 ≤ (⌈S/g⌉₊ : ℚ) from ((le_div_iff₀ gp).mpr sk).trans (Nat.le_ceil _))
  have := Nat.le_sqrt'.mpr cap
  change k < Nat.sqrt ⌈S/g⌉₊ + 3
  omega

private theorem position_snoc {m r} (B : Mat m (r+1)) (v : Coeff r) (i : ℤ) :
    position B (Fin.snoc v i : Coeff (r+1)) = (i : ℚ) • col B (Fin.last r) + position (initCols B) v := by
  funext a
  simp [position,initCols,Fin.sum_univ_castSucc,Matrix.mulVec,dotProduct,col,add_comm,mul_comm]

private theorem parity_snoc {r} (v : Coeff r) (i : ℤ) :
    parity (Fin.snoc v i : Coeff (r+1)) = parity v + 2^r * (i%2).toNat := by
  simp [parity,Fin.sum_univ_castSucc]

private theorem layer_insert_value {m r} (B : Mat m (r+1)) (i : ℕ) (A : Table (r+1)) (v : Coeff r) :
    (layerInsert B i A v).out = offer B 0 A (Fin.snoc v (i : ℤ)) false := by
  unfold layerInsert
  rw [view_value]
  unfold offer
  cases e : slot A (parity (Fin.snoc v (i : ℤ) : Coeff (r+1))) with
  | none => simp [slot] at e; simp [arithmetic,e]
  | some p => simp [slot] at e; simp [arithmetic,e]

private theorem insert_layer {m r} (B : Mat m (r+1)) (i : ℕ) (L : List (Coeff r)) (A : Table (r+1))
    (idx : Indexed A) :
    let T := (L.foldlM (layerInsert B i) A).out
    Indexed T ∧ (∀ y, Covers B 0 A y → Covers B 0 T y) ∧
      ∀ v ∈ L, Covers B 0 T (Fin.snoc v (i : ℤ)) := by
  induction L generalizing A with
  | nil => exact ⟨idx,fun _ e => e,by simp⟩
  | cons v L ih =>
    let next := (layerInsert B i A v).out
    have spec := offer_spec B 0 idx (Fin.snoc v (i : ℤ)) false
    rw [← layer_insert_value] at spec
    obtain ⟨valid,mono,all⟩ := ih next spec.1
    refine ⟨valid,fun y e => mono y (spec.2.2 y e),?_⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact mono _ spec.2.1
    · exact all _ rest

private theorem done_slots {m r} (B : Mat m (r+1)) (A : Table (r+1)) (lo : ℚ)
    (done : (layerDone B A lo).out = true) (j : ℕ) (hj : j < A.size) :
    ∃ w b, slot A j = some (w,b) ∧ score B 0 w ≤ lo := by
  let test (x : Option (Coeff (r+1) × Bool)) := x.any (fun p => decide (score B 0 p.1 ≤ lo))
  have folding (xs : List (Option (Coeff (r+1) × Bool))) (acc : Bool) :
      (xs.foldlM (fun (keep : Bool) (x : Option (Coeff (r+1) × Bool)) => match x with
        | some (z,_) => arithmetic (width B + zwidth z) (keep && decide (score B 0 z ≤ lo))
        | none => paid 1 false) acc).out = (acc && xs.all test) := by
    induction xs generalizing acc with
    | nil => simp; rfl
    | cons head xs ih =>
      cases head with
      | none => simpa [List.foldlM_cons,List.all_cons,test,out_bind,paid] using ih false
      | some p =>
        rcases p with ⟨z,b⟩
        simpa [List.foldlM_cons,List.all_cons,test,Bool.and_assoc,out_bind,arithmetic] using ih (acc && decide (score B 0 z ≤ lo))
  unfold layerDone at done
  rw [← Array.foldlM_toList,folding,Bool.true_and] at done
  have good := List.all_eq_true.mp done A[j] (by
    apply List.mem_iff_getElem?.mpr; exact ⟨j,by simp [hj]⟩)
  cases e : A[j] with
  | none => simp [e,test] at good
  | some p => exact ⟨p.1,p.2,by simp [slot,Array.getElem?_eq_getElem hj,e],by simpa [test,e] using good⟩

private theorem layer_at {m r} (B : Mat m (r+1)) (i : ℕ) (z : Coeff (r+1))
    (last : (z (Fin.last r)).natAbs = i) :
    ∃ v : Coeff r, parity (Fin.snoc v (i : ℤ) : Coeff (r+1)) = parity z ∧
      score B 0 (Fin.snoc v (i : ℤ)) = score B 0 z := by
  have orient (w : Coeff (r+1)) (eq : w (Fin.last r) = (i : ℤ)) :
      ∃ v : Coeff r, (Fin.snoc v (i : ℤ) : Coeff (r+1)) = w := by
    refine ⟨fun j => w j.castSucc,?_⟩
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa using eq.symm
    · simp
  by_cases sign : 0 ≤ z (Fin.last r)
  · obtain ⟨v,ev⟩ := orient z (by omega)
    exact ⟨v,ev ▸ rfl,ev ▸ rfl⟩
  · obtain ⟨v,ev⟩ := orient (-z) (by change -(z (Fin.last r)) = ↑i; omega)
    refine ⟨v,ev ▸ parity_neg _,?_⟩
    rw [ev]
    simp [score, position_neg, normSq]

private theorem layers_invariant {m r} {B : Mat m (r+1)} (h : FullColRank B) (V : List (Coeff r))
    (each : ∀ i : ℕ, let t := (i : ℚ) • col B (Fin.last r)
      Representatives (initCols B) t (enumerate (initCols B) V t).out)
    (n i : ℕ) (A : Table (r+1)) (idx : Indexed A) (fuel : layerFuel B ≤ i+n)
    (prev : ∀ z, (z (Fin.last r)).natAbs < i → Covers B 0 A z) :
    let T := (layers B V n i A).out
    Indexed T ∧ ∀ z, Covers B 0 T z := by
  induction n generalizing i A with
  | zero =>
    refine ⟨idx,?_⟩
    intro z
    obtain ⟨w,p,l,lt⟩ := bounded_layer h z
    exact covers_le (prev w (by omega)) p l
  | succ n ih =>
    let j := Fin.last r
    let lo := (i : ℚ)^2 * gsSq B j
    let t := (i : ℚ) • col B j
    let L := (enumerate (initCols B) V t).out
    by_cases done : (layerDone B A lo).out = true
    · have eq : (layers B V (n+1) i A).out = A := by
        simp only [layers,out_bind,← show lo = (i : ℚ)^2 * gsSq B (Fin.last r) from rfl,
          done, ite_true,out_pure]
      dsimp only
      rw [eq]
      refine ⟨idx,?_⟩
      intro z
      by_cases prior : (z j).natAbs < i
      · exact prev z prior
      obtain ⟨w,b,stored,small⟩ := done_slots B A lo done (parity z) (idx.1 ▸ parity_bound z)
      refine ⟨w,b,stored,small.trans (le_trans ?_ (layer_lower B z))⟩
      have qi : (i : ℚ) ≤ ((z j).natAbs : ℚ) := by exact_mod_cast le_of_not_gt prior
      have sqi := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℚ) i) qi 2
      simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs] at sqi
      exact mul_le_mul_of_nonneg_right sqi (gs_positive h j).le
    · have eq : (layers B V (n+1) i A).out = (layers B V n (i+1) (L.foldlM (layerInsert B i) A).out).out := by
        simp only [layers,out_bind,← show lo = (i : ℚ)^2 * gsSq B (Fin.last r) from rfl,
          ite_eq_right done]
        rfl
      dsimp only
      rw [eq]
      obtain ⟨valid,mono,new⟩ := insert_layer B i L A idx
      apply ih (i+1) _ valid (by omega)
      intro z small
      by_cases prior : (z j).natAbs < i
      · exact mono _ (prev z prior)
      have last : (z j).natAbs = i := by change (z j).natAbs < i+1 at small; omega
      obtain ⟨v,p,eq⟩ := layer_at B i z last
      obtain ⟨w,mw,pw,lw⟩ := each i v
      apply covers_le (new w mw)
      · rw [parity_snoc, pw, ← parity_snoc,p]
      · apply le_trans _ eq.le
        simpa only [score,zero_add,position_snoc,Int.cast_natCast] using lw

/-- MV13 Lem. 5.3. Negative layers are covered by sign symmetry at target zero. -/
theorem layers_cover {m r} {B : Mat m (r+1)} (h : FullColRank B) (V : List (Coeff r))
    (each : ∀ i : ℕ, let t := (i : ℚ) • col B (Fin.last r)
      Representatives (initCols B) t (enumerate (initCols B) V t).out) :
    Representatives B 0 (representatives B V).out := by
  have spec := layers_invariant h V each (layerFuel B) 0 _ (indexed_empty (r+1)) (by simp)
    (by intros; omega)
  exact covered_rep spec.1 spec.2

private theorem proper_facet {m d} {B : Mat m d} (h : FullColRank B) (x : Point m)
    (w : Coeff d) (nw : w ≠ 0) (le : normSq (position B w) ≤ x ⬝ᵥ position B w) :
    ∃ v, Relevant B v ∧ normSq (position B v) ≤ normSq (position B w) ∧
      normSq (position B v) ≤ x ⬝ᵥ position B v := by
  induction w using acute_induction h with
  | zero => exact (nw rfl).elim
  | relevant w hr => exact ⟨w,hr,le_rfl,le⟩
  | add a b na nb hp ia ib =>
    rw [position_add,norm_add,dotProduct_add] at le
    rw [position_add,norm_add]
    by_cases ca : normSq (position B a) ≤ x ⬝ᵥ position B a
    · obtain ⟨v,hr,short,cut⟩ := ia na ca
      exact ⟨v,hr,by linarith [norm_nonneg (position B b)],cut⟩
    · obtain ⟨v,hr,short,cut⟩ := ib nb (by linarith)
      exact ⟨v,hr,by linarith [norm_nonneg (position B a)],cut⟩

private theorem filter_blocker {m d} {B : Mat m d} (h : FullColRank B)
    {z : Coeff d} (nz : z ≠ 0) (nr : ¬ Relevant B z) :
    ∃ v, Relevant B v ∧ score B 0 v < score B 0 z ∧ score B 0 ((2 : ℤ) • v-z) ≤ score B 0 z := by
  obtain ⟨a,b,eq,hp,la,_,na,_⟩ := acute_split h nz nr
  have le : normSq (position B a) ≤ position B z ⬝ᵥ position B a := by
    rw [eq, position_add, add_dotProduct, dotProduct_comm (position B b), ← norm_dot]
    linarith
  obtain ⟨v,rel,len,cut⟩ := proper_facet h (position B z) a na le
  refine ⟨v,rel,by simpa only [score,zero_add] using len.trans_lt la,?_⟩
  simp only [score, zero_add, position_sub, position_smul, Int.cast_ofNat]
  rw [norm_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm (position B v) (position B z), ← norm_dot, ← norm_dot]
  linarith

private theorem filter_pass {m d} {B : Mat m d} {z v : Coeff d} (rel : Relevant B z)
    (nz : v ≠ 0) (ne : v ≠ z) : score B 0 z < score B 0 ((2 : ℤ) • v-z) := by
  apply rel.2 _ (parity_reflect _ _)
  · intro e
    apply ne
    funext i
    have := congrFun e i
    change 2*v i-z i=z i at this
    omega
  · intro e
    apply nz
    funext i
    have := congrFun e i
    change 2*v i-z i= -z i at this
    change v i = 0
    omega

private theorem signed_complete {m d} {B : Mat m d} {L : List (Coeff d)}
    (rep : Representatives B 0 L) {z : Coeff d} (rel : Relevant B z) :
    z ∈ L.flatMap (fun a => [a,-a]) := by
  obtain ⟨v,mem,par,le⟩ := rep z
  refine List.mem_flatMap.mpr ⟨v,mem,?_⟩
  by_cases e : v = z
  · simp [e]
  by_cases en : v = -z
  · simp [en]
  exact ((rel.2 v par e en).not_ge le).elim

private theorem run_map {α β : Type} (f : α → Run β) (l : List α) :
    (l.mapM f).out = l.map (fun a => (f a).out) := by
  have aux (xs : List α) (acc : List β) : (List.mapM.loop f xs acc).out =
      acc.reverse ++ xs.map (fun a => (f a).out) := by
    induction xs generalizing acc with
    | nil => simp [List.mapM.loop]; rfl
    | cons a xs ih =>
      change (List.mapM.loop f xs ((f a).out :: acc)).out = _
      rw [ih]
      simp
  unfold List.mapM
  simpa only [List.reverse_nil,List.nil_append] using aux l []

private def keepFacet {m d} (B : Mat m d) (A : List (Coeff d)) (p : ℚ × Coeff d) :=
  if p.1 = 0 then A else if A.all (fun v => decide (p.1 < score B 0 ((2 : ℤ) • v-p.2)))
    then p.2 :: A else A

private theorem filter_value {m d} (B : Mat m d) (L : List (Coeff d)) :
    let keys := (L.flatMap fun z => [z,-z]).map (fun z => (score B 0 z,z))
    (filterFacets B L).out = (keys.mergeSort (fun a b => decide (a.1 ≤ b.1))).foldl
      (keepFacet B) [] := by
  dsimp only
  unfold filterFacets
  let keys := ((L.flatMap fun z => [z,-z]).mapM (fun z =>
    arithmetic (width B + zwidth z) (score B 0 z,z))).out
  change (((keys.mergeSort _).foldlM (m := Run) _ ([] : List (Coeff d))).out) = _
  rw [run_fold]
  have ke : keys = (L.flatMap fun z => [z,-z]).map (fun z => (score B 0 z,z)) := run_map _ _
  rw [ke]
  congr 1
  funext A ⟨q,z⟩
  change (if q = 0 then pure A else (_ >>= _) : Run (List (Coeff d))).out = _
  by_cases e : q = 0
  · simp only [e, ite_true, keepFacet]; rfl
  rw [ite_eq_right e]
  change (if (A.foldlM (m := Run) _ true).out = true then z :: A else A) = _
  rw [run_fold]
  have all_eq (l : List (Coeff d)) (b : Bool) : l.foldl
      (fun keep v => keep && decide (q < score B 0 ((2 : ℤ) • v-z))) b =
      (b && l.all (fun v => decide (q < score B 0 ((2 : ℤ) • v-z)))) := by
    induction l generalizing b with
    | nil => simp
    | cons v l ih => simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]
  simp only [keepFacet, ite_eq_right e, arithmetic, all_eq, Bool.true_and]

private theorem filter_scan {m d} {B : Mat m d} (h : FullColRank B)
    (K : List (ℚ × Coeff d)) (A : List (Coeff d))
    (valid : ∀ p ∈ K, p.1 = score B 0 p.2)
    (sorted : K.Pairwise (fun a b => a.1 ≤ b.1))
    (nd : A.Nodup) (sound : ∀ v ∈ A, Relevant B v)
    (cover : ∀ v, Relevant B v → v ∈ A ∨ (score B 0 v,v) ∈ K) :
    Facets B (K.foldl (keepFacet B) A) := by
  induction K generalizing A with
  | nil => exact ⟨nd,fun z => ⟨sound z, fun r => (cover z r).resolve_right (by simp)⟩⟩
  | cons p K ih =>
    obtain ⟨q,z⟩ := p
    obtain rfl : q = score B 0 z := valid _ (.head _)
    have main := fun A' n s c => ih A' (fun p hp => valid p (.tail _ hp))
      (List.pairwise_cons.mp sorted).2 n s c
    rw [List.foldl_cons]
    by_cases add : Relevant B z ∧ z ∉ A
    · have qpos : 0 < score B 0 z := by simpa only [score,zero_add] using vec_pos h add.1.1
      have test : (A.all fun v => decide (score B 0 z < score B 0 ((2 : ℤ) • v-z))) = true := by
        apply List.all_eq_true.mpr
        intro v hv
        exact decide_eq_true (filter_pass add.1 (sound v hv).1 (fun e => add.2 (e ▸ hv)))
      simp only [keepFacet, ite_eq_right qpos.ne', test, ite_true]
      apply main _ (List.nodup_cons.mpr ⟨add.2,nd⟩)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact add.1
        · exact sound _ hv
      · intro v rv
        rcases cover v rv with old | rest
        · exact .inl (.tail _ old)
        rcases List.mem_cons.mp rest with eq | rest
        · exact .inl (List.mem_cons.mpr (.inl (congrArg Prod.snd eq)))
        · exact .inr rest
    · have skip : keepFacet B A (score B 0 z,z) = A := by
        unfold keepFacet
        by_cases zero : z = 0
        · simp [zero,score,position_zero,normSq]
        by_cases mem : z ∈ A
        · have fail : ¬ (A.all fun v => decide (score B 0 z < score B 0 ((2 : ℤ) • v-z))) = true := by
            intro ok
            have bad := of_decide_eq_true (List.all_eq_true.mp ok z mem)
            simp only [two_zsmul, add_sub_cancel_right, lt_self_iff_false] at bad
          simp only [ite_eq_right fail, ite_self]
        obtain ⟨v,rv,small,block⟩ := filter_blocker h zero (fun rz => add ⟨rz,mem⟩)
        have old : v ∈ A := (cover v rv).resolve_right (by
          intro eq
          rcases List.mem_cons.mp eq with eq | rest
          · exact small.ne (congrArg Prod.fst eq)
          · exact small.not_ge ((List.pairwise_cons.mp sorted).1 _ rest))
        have fail : ¬ (A.all fun w => decide (score B 0 z < score B 0 ((2 : ℤ) • w-z))) = true :=
          fun ok => block.not_gt (of_decide_eq_true (List.all_eq_true.mp ok v old))
        simp only [ite_eq_right fail, ite_self]
      rw [skip]
      apply main _ nd sound
      intro v rv
      rcases cover v rv with old | rest
      · exact .inl old
      rcases List.mem_cons.mp rest with eq | rest
      · have ez : v = z := congrArg Prod.snd eq
        subst v
        exact .inl (by by_contra m; exact add ⟨rv,m⟩)
      · exact .inr rest

/-- MV13 Lem. 4.9 and Thm. 3.2, signed representative filter. -/
theorem filter_correct {m d} {B : Mat m d} (h : FullColRank B) (L : List (Coeff d))
    (rep : Representatives B 0 L) : Facets B (filterFacets B L).out := by
  let keys := (L.flatMap fun z => [z,-z]).map fun z => (score B 0 z,z)
  let le := fun (a b : ℚ × Coeff d) => decide (a.1 ≤ b.1)
  rw [filter_value]
  apply filter_scan h (keys.mergeSort le) []
  · intro p hp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hp)
    rfl
  · have sorted := List.pairwise_mergeSort (le := le)
        (fun a b c ab bc => decide_eq_true (le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
        (fun a b => by change (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true; simp [le_total]) keys
    simpa only [le, decide_eq_true_eq] using sorted
  · simp
  · simp
  · intro v rv
    exact .inr (List.mem_mergeSort.mpr (List.mem_map.mpr ⟨v,signed_complete rep rv,rfl⟩))

/-- MV13 Alg. 3, prefix independence. -/
theorem init_fullRank {m r} {B : Mat m (r+1)} (h : FullColRank B) :
    FullColRank (initCols B) := h.comp Fin.castSucc (Fin.castSucc_injective _)

/-- MV13 Thm. 5.4, correctness part. -/
theorem rankFacets_correct {m d} (B : Mat m d) (h : FullColRank B) :
    Facets B (rankFacets d B).out := by
  induction d with
  | zero =>
    refine ⟨by simp [rankFacets,paid], fun z => ?_⟩
    have hz : z = 0 := Subsingleton.elim _ _
    simp [rankFacets,paid,Relevant,hz]
  | succ r ih =>
    apply filter_correct h
    apply layers_cover h
    intro i
    exact enumerate_correct (init_fullRank h) (ih _ (init_fullRank h)) _

private theorem min_fold {α : Type} (q : α → ℚ) (l : List α) (u : α) :
    let step := fun (best : Option (ℚ × α)) z => match best with
      | none => some (q z,z)
      | some (p,_) => if q z < p then some (q z,z) else best
    ∃ w ∈ u::l, l.foldl step (some (q u,u)) = some (q w,w) ∧
      ∀ v ∈ u::l, q w ≤ q v := by
  dsimp only
  induction l generalizing u with
  | nil => exact ⟨u, by simp, rfl, by simp⟩
  | cons v l ih =>
    rw [List.foldl_cons]
    by_cases e : q v < q u
    · simp only [ite_eq_left e]
      obtain ⟨w,hw,val,le⟩ := ih v
      refine ⟨w,List.mem_cons_of_mem _ hw,val,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (le v (by simp)).trans e.le
      · exact le a ha
    · simp only [ite_eq_right e]
      obtain ⟨w,hw,val,le⟩ := ih u
      refine ⟨w,by simp_all only [List.mem_cons]; tauto,val,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le _ (by simp)
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (le u (by simp)).trans (le_of_not_gt e)
      · exact le _ (by simp [ha])

/-- MV13 Cor. 5.5. A shortest nonzero vector is relevant. -/
theorem pick_shortest {m d} {B : Mat m d} (h : FullColRank B) (hd : 0 < d)
    {V : List (Coeff d)} (hv : Facets B V) : IsShortest B (position B (pick B V).out) := by
  obtain ⟨x, mem, nz, lower⟩ := A4Math.exists_isShortest B hd h
  obtain ⟨w, rfl⟩ := mem
  change position B w ≠ 0 at nz
  have nw : w ≠ 0 := fun e => nz (e ▸ position_zero B)
  have rel : Relevant B w := by
    by_contra er
    obtain ⟨a,_,_,_,lt,_,na,_⟩ := acute_split h nw er
    exact lt.not_ge (lower (position B a) ⟨a,rfl⟩
      (fun e => na (position_injective h (e.trans (position_zero B).symm))))
  have mw := (hv.2 w).mpr rel
  cases V with
  | nil => simp at mw
  | cons v l =>
    obtain ⟨u,mu,value,le⟩ := min_fold (score B 0) l v
    have out : (pick B (v::l)).out = u := by
      unfold pick
      change (((v::l).foldlM (m := Run) _ (none : Option (ℚ × Coeff d))).out.map Prod.snd).getD 0 = u
      rw [run_fold, List.foldl_cons]
      change ((l.foldl _ (some (score B 0 v,v))).map Prod.snd).getD 0 = u
      simp only [arithmetic]
      convert congrArg (fun o : Option (ℚ × Coeff d) => (o.map Prod.snd).getD 0) value using 1
      congr 3
      funext b y
      rcases b with _ | ⟨p,w⟩ <;> rfl
      rfl
    rw [out]
    refine ⟨⟨u,rfl⟩, fun e => ((hv.2 u).mp mu).1
      (position_injective h (e.trans (position_zero B).symm)), ?_⟩
    intro y my ny
    exact (show normSq (position B u) ≤ normSq (position B w) by
      simpa only [score, zero_add] using le w mw).trans (lower y my ny)

/-- MV13 Cor. 5.5 on a prepared rectangular input, preserving coefficient indices. -/
theorem prepared_shortest {m d} (B : Mat m d) (h : FullColRank B) (hd : 0 < d) :
    IsShortest B (position B (svpPrepared B).out) :=
  pick_shortest h hd (rankFacets_correct B h)

/-- GDD26 App. A.4, transport the selected integer vector through the actual change. -/
theorem mapped_shortest {m d} (B : Mat m d) (h : FullColRank B) (hd : 0 < d)
    (p : Run (Change d)) (hu : IsUnit p.out.det) :
    IsShortest B (position B (mappedSVP B p).out) := by
  have rank := fullColRank_mul_intMatrix B h p.out hu
  have sol := prepared_shortest (applyChange B p.out) (by simpa using rank) hd
  have pos : position B (mappedSVP B p).out = position (applyChange B p.out)
      (svpPrepared (applyChange B p.out)).out := by
    rw [show position (applyChange B p.out) = position (B * intMatrixRat p.out) from congrArg position (applyChange_eq ..)]
    change B.mulVec _ = (B * intMatrixRat p.out).mulVec _
    rw [← Matrix.mulVec_mulVec, intMatrixRat_mulVec, mapped_output]
  rw [pos]
  have heq : FasterSVP.GDD26.lattice (applyChange B p.out) = FasterSVP.GDD26.lattice B := by
    rw [applyChange_eq]
    exact sameLattice_mul_intMatrix B p.out hu
  simpa only [IsShortest, heq] using sol

end LinftySVP.Layered.Main.C5
