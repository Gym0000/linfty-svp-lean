import LinftySVP.Layered.Impl.ReduceBasis.MVFilter
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceFold

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open C5 FasterSVP.GDD26
open scoped BigOperators
abbrev Scored (d : ℕ) := ℚ × Coeff d
def signedList {d} (L : List (Coeff d)) := L.flatMap (fun z => [z,-z])
def keyed {m d} (B : Mat m d) (z : Coeff d) : Scored d := (C5.score B 0 z,z)
def keyof {m d} (B : Mat m d) (z : Coeff d) := C5.arithmetic (C5.width B+zwidth z) (keyed B z)
def widths {m d} (B : Mat m d) (zs : List (Coeff d)) := zs.map fun z => C5.width B+zwidth z
def maxBits {d} (L : List (Scored d)) := L.foldl (fun w u => max w (u.1.num.natAbs.size+u.1.den.size)) 1
def sortingFee (n bits d : ℕ) := (n+1)*(n.size+1)*arithmeticFee (bits+d)
def compareMember {m d} (B : Mat m d) (k : Scored d) (b : Bool) (v : Coeff d) :=
  C5.arithmetic (C5.width B+zwidth k.2+zwidth v) (b && decide (k.1<C5.score B 0 ((2 : ℤ) • v-k.2)))
def acceptKey {m d} (B : Mat m d) (vs : List (Coeff d)) (k : Scored d) : Run (List (Coeff d)) := do
  if k.1=0 then return vs
  let keep ← vs.foldlM (compareMember B k) true
  pure (if keep then k.2::vs else vs)
def order {d} (a b : Scored d) := decide (a.1≤b.1)

@[simp] theorem signed_length {d} (L : List (Coeff d)) : (signedList L).length=2*L.length := by
  induction L with
  | nil => rfl
  | cons a l ih => change ([a,-a]++signedList l).length=2*(a::l).length; simp [ih]; omega

theorem make_run {m d} (B : Mat m d) (zs : List (Coeff d)) :
    zs.mapM (keyof B)=⟨zs.map (keyed B),((widths B zs).map arithmeticFee).sum,[],(widths B zs).foldr max 0⟩ := by
  have aux (xs : List (Coeff d)) (acc : List (Scored d)) :
      List.mapM.loop (keyof B) xs acc=⟨acc.reverse++xs.map (keyed B),((widths B xs).map arithmeticFee).sum,[],(widths B xs).foldr max 0⟩ := by
    induction xs generalizing acc with
    | nil => simp [List.mapM.loop,Pure.pure,paid,widths]
    | cons z zs ih => rw [List.mapM.loop]; simp [Bind.bind,ih,keyof,C5.arithmetic,widths,List.append_assoc]
  simpa [List.mapM] using aux zs []

theorem member_calls {m d} (B : Mat m d) (k : Scored d) (xs : List (Coeff d)) (b : Bool) :
    (xs.foldlM (compareMember B k) b).calls=[] := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => rw [List.foldlM_cons]; simp [Bind.bind,compareMember,C5.arithmetic,ih]

theorem accept_calls {m d} (B : Mat m d) (x : List (Coeff d)) (k : Scored d) : (acceptKey B x k).calls=[] := by
  unfold acceptKey; split <;> simp [Bind.bind,Pure.pure,paid,member_calls]
theorem accept_size {m d} (B : Mat m d) (x : List (Coeff d)) (k : Scored d) : (acceptKey B x k).out.length≤x.length+1 := by
  unfold acceptKey; split
  · simp [Pure.pure,paid]
  · change (if _ then k.2::x else x).length≤_; split <;> simp

theorem scan_spec {m d} (B : Mat m d) (ls : List (Scored d)) (seed : List (Coeff d)) :
    (ls.foldlM (acceptKey B) seed).calls=[] ∧ (ls.foldlM (acceptKey B) seed).out.length ≤ seed.length+ls.length := by
  induction ls generalizing seed with
  | nil => exact ⟨rfl,by simp [Pure.pure,paid]⟩
  | cons x xs ih =>
    rw [List.foldlM_cons]
    have tail := ih (acceptKey B seed x).out
    have one := accept_size B seed x
    exact ⟨by simpa [Bind.bind,accept_calls] using tail.1,by change (xs.foldlM (acceptKey B) (acceptKey B seed x).out).out.length≤_; simp; omega⟩

def keyedList {m d} (B : Mat m d) (L : List (Coeff d)) := (signedList L).map (keyed B)
def scanRun {m d} (B : Mat m d) (L : List (Coeff d)) := ((keyedList B L).mergeSort order).foldlM (acceptKey B) []

theorem filter_model {m d} (B : Mat m d) (L : List (Coeff d)) :
    let keys := keyedList B L
    let pay := widths B (signedList L)
    let out := scanRun B L
    C5.filterFacets B L=⟨out.out,(pay.map arithmeticFee).sum+sortingFee keys.length (maxBits keys) d+out.localOps,[],
      max (pay.foldr max 0) out.peak⟩ := by
  intro keys pay out
  change ((signedList L).mapM (keyof B) >>= fun ks => C5.paid (sortingFee ks.length (maxBits ks) d) () >>= fun _ =>
    (ks.mergeSort order).foldlM (acceptKey B) [])=_
  rw [make_run]
  have calls := (scan_spec B (keys.mergeSort order) []).1
  change out.calls=[] at calls
  change (⟨out.out,(pay.map arithmeticFee).sum+(sortingFee keys.length (maxBits keys) d+out.localOps),[]++([]++out.calls),max (pay.foldr max 0) (max 0 out.peak)⟩ : Run (List (Coeff d)))=_
  simp [calls,Nat.add_assoc]

theorem filter_size {m d} (B : Mat m d) (L : List (Coeff d)) : (C5.filterFacets B L).out.length≤2*L.length := by
  rw [filter_model]
  simpa [scanRun,keyedList] using (scan_spec B ((keyedList B L).mergeSort order) []).2
theorem key_nonnegative {m d} (B : Mat m d) (z : Coeff d) : 0≤(keyed B z).1 := by
  change 0 ≤ ∑ i : Fin m, ((0 : Point m)+position B z) i ^ 2
  exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
