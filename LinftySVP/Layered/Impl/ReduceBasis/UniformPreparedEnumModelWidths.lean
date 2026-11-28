import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedCoordinateWidths

/-! Model bounds for the same enumeration used by the physical program.
Facet magnitude and walk monotonicity use the established Voronoi proof.
Only the dimension factors in the coefficient and residual estimates change. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
open Kit C5 SlideGramSize FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open private C5.Scan C5.Scan.pure C5.Scan.paid C5.Scan.charge C5.Scan.mono C5.Scan.bind C5.Scan.widen C5.Scan.work C5.Scan.peak C5.fold_scan C5.face_scan C5.walk_nonincrease C5.facet_norm C5.target_norm C5.face_level_bound C5.digits_width C5.vectorWidth C5.Digits C5.BoundedTable C5.table_weaken C5.table_write C5.table_empty C5.values_size C5.table_values C5.pop_charge from LinftySVP.Layered.Proofs.C5.Cost
open private C5.face_spec C5.position_zero C5.view_value C5.walk_output C5.slot C5.pop_spec C5.PopSpec from LinftySVP.Layered.Proofs.C5.Voronoi

def walkResidual (m d s : ℕ) :=
  MV.scoreWidth m d (s+C5.vectorWidth d (digitBound m d s (3*s+1)))

def walkData (m d s : ℕ) :=
  s+walkResidual m d s+8*(s+1)+2*C5.vectorWidth d (digitBound m d s (3*s+1))+10

def enumData (m d s : ℕ) :=
  walkData m d s+2*s+3*C5.vectorWidth d (d+1+digitBound m d s (3*s+1))+10

private theorem position_norm_of_residual {m s} {t x : Point m}
    (residual : FasterSVP.GDD26.norm (t+x) ≤ (2:ℝ)^(2*s))
    (target : FasterSVP.GDD26.norm t ≤ (2:ℝ)^(2*s)) :
    FasterSVP.GDD26.norm x ≤ (2:ℝ)^(3*s+1) := by
  have sub : toE x = toE (t+x)-toE t := by rw [← toE_sub]; congr 1; abel
  rw [← norm_toE,sub]
  apply (norm_sub_le _ _).trans
  rw [norm_toE,norm_toE]
  calc
    _ ≤ 2^(2*s)+2^(2*s) := add_le_add residual target
    _ = (2:ℝ)^(2*s+1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

private theorem walk_scan_linear {m d s} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d)) (hv : Facets B V)
    (t : Point m) (ws : width B ≤ s) (ts : pwidth t ≤ s) (k : ℕ) (ks : k.size ≤ 8*(s+1)+1)
    (f : ℕ) (z : Coeff d) (mag : FasterSVP.GDD26.norm (t+position B z) ≤ (2:ℝ)^(2*s)) :
    let r := walk B V t k f z
    FasterSVP.GDD26.norm (t+position B r.out) ≤ (2:ℝ)^(2*s) ∧ C5.Scan r (walkData m d s) (f*(V.length+1)+1) := by
  induction f generalizing z with
  | zero => exact ⟨mag,by simpa only [walk,Nat.zero_mul,Nat.zero_add] using C5.Scan.paid z (walkData m d s) 1⟩
  | succ f ih =>
    let x := t+position B z
    let p := (face B x V).out
    let v := p.2
    let K := C5.vectorWidth d (digitBound m d s (3*s+1))
    have zn := position_norm_of_residual mag (C5.target_norm t ts (by dsimp [width] at ws; omega))
    have zw : zwidth z ≤ K := coeff_of_norm B h ws z zn
    have normF (a) (ha : a ∈ V) : zwidth a ≤ K := coeff_of_norm B h ws a
      ((C5.facet_norm B ws a ((hv.2 a).mp ha)).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    have vw : zwidth v ≤ K := by
      rcases (C5.face_spec B x V).2.2 with e | ⟨mem,_⟩
      · change _ ≤ C5.vectorWidth d _
        have zero : v = 0 := congrArg Prod.snd e
        rw [zero]
        apply C5.digits_width _ le_rfl
        simp
      · exact normF _ mem
    have xx : pwidth x ≤ walkResidual m d s := residual_words B t z (ws.trans (Nat.le_add_right ..)) (ts.trans (Nat.le_add_right ..)) (zw.trans (Nat.le_add_left ..))
    have fw := C5.face_scan B x V (w := walkData m d s) (fun a ha => by
      have := normF a ha
      change _ ≤ s+walkResidual m d s+8*(s+1)+2*K+10
      omega)
    let words := width B+pwidth x+k.size+zwidth z+zwidth v
    have bw : words ≤ walkData m d s := by
      change _ ≤ s+walkResidual m d s+8*(s+1)+2*K+10
      dsimp only [words]; omega
    let rest (q : ℚ × Coeff d) : Run (Coeff d) :=
      if (k:ℚ)<q.1 then walk B V t k f (z-(k:ℤ) • q.2) else pure z
    have tail : FasterSVP.GDD26.norm (t+position B (rest p).out) ≤ (2:ℝ)^(2*s) ∧
        C5.Scan (rest p) (walkData m d s) (f*(V.length+1)+1) := by
      by_cases move : (k:ℚ)<p.1
      · rw [show rest p = walk B V t k f (z-(k:ℤ) • v) from ite_eq_left move]
        exact ih (z-(k:ℤ) • v) ((C5.walk_nonincrease B h V hv t z k move).trans mag)
      · rw [show rest p = (pure z : Run (Coeff d)) from ite_eq_right move]
        exact ⟨mag,C5.Scan.mono (C5.Scan.pure z _) (Nat.zero_le _)⟩
    have charged : C5.Scan (arithmetic words () >>= fun _ => rest p) (walkData m d s) (1+(f*(V.length+1)+1)) :=
      C5.Scan.bind (C5.Scan.charge () bw) tail.2
    have run := C5.Scan.bind (r := face B x V) (n := V.length) (k := 1+(f*(V.length+1)+1))
      (f := fun q => arithmetic (width B+pwidth x+k.size+zwidth z+zwidth q.2) () >>= fun _ => rest q) fw charged
    refine ⟨?_,?_⟩
    · rw [C5.walk_output]
      change FasterSVP.GDD26.norm (t+position B (if (k:ℚ)<p.1 then (walk B V t k f (z-(k:ℤ) • v)).out else z)) ≤ _
      by_cases move : (k:ℚ)<p.1 <;>
        simpa only [rest,move,ite_true,ite_false,Pure.pure,paid] using tail.1
    · rw [walk]
      simp only [C5.view_value]
      exact C5.Scan.mono run (by rw [Nat.succ_mul]; omega)

private theorem cvp_scan_linear {m d s} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d)) (hv : Facets B V)
    (t : Point m) (ws : width B ≤ s) (ts : pwidth t ≤ s) :
    C5.Scan (cvp B V t) (walkData m d s) (4^d*(64*(s+1))) ∧
    FasterSVP.GDD26.norm (t+position B (cvp B V t).out) ≤ (2:ℝ)^(2*s) := by
  let levels := (⌈(face B t V).out.1⌉₊).size+1
  let indices := (List.range levels).reverse
  let P := fun z => FasterSVP.GDD26.norm (t+position B z) ≤ (2:ℝ)^(2*s)
  let N := 2^d*(V.length+1)+1
  have nl := C5.face_level_bound B h V hv t ws ts
  have tn := C5.target_norm t ts (by dsimp [width] at ws; omega : m ≤ s)
  have ss := C5.fold_scan indices (fun z i => walk B V t (2^i) (2^d) z) P
    (w := walkData m d s) (n := N) (fun i hi z hz => by
      have le := List.mem_range.mp (List.mem_reverse.mp hi)
      have bs : ((2:ℕ)^i).size ≤ 8*(s+1)+1 := by
        apply Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) ?_)
        omega
      exact walk_scan_linear B h V hv t ws ts _ bs _ z hz) 0 (by simpa only [P,C5.position_zero,add_zero] using tn)
  have fc := C5.face_scan B t V (w := walkData m d s) (fun v hm => by
    have len := coeff_of_norm B h ws v ((C5.facet_norm B ws v ((hv.2 v).mp hm)).trans
      (pow_le_pow_right₀ (by norm_num) (show 3*s ≤ 3*s+1 by omega)))
    dsimp only [walkData,C5.vectorWidth]; omega)
  have run : C5.Scan (cvp B V t) (walkData m d s) (V.length+indices.length*N) := by
    unfold cvp
    exact C5.Scan.bind fc ss.2
  refine ⟨C5.Scan.mono run ?_,ss.1⟩
  have c := facet_count h hv
  have pos : 1 ≤ 2^d := Nat.one_le_two_pow
  have small : V.length ≤ 2*2^d := by omega
  have len : indices.length ≤ 8*(s+1) := by simpa [indices,levels] using nl
  have N_le : N ≤ 4*(2^d*2^d) := by
    have := Nat.mul_le_mul_left (2^d) (Nat.add_le_add_right small 1)
    dsimp [N]
    nlinarith [Nat.mul_le_mul pos pos,Nat.mul_le_mul_left (2^d) pos]
  rw [show (4:ℕ)^d = 2^d*2^d by rw [← mul_pow]; rfl]
  nlinarith [Nat.mul_le_mul_left (2^d) pos, mul_nonneg (Nat.zero_le s) (Nat.zero_le (2^d*2^d))]

private theorem enum_output_width {m d s k} (z : Coeff d)
    (b : C5.Digits z (k*2^digitBound m d s (3*s+1))) (hk : k ≤ 2^d+1) :
    zwidth z ≤ C5.vectorWidth d (d+1+digitBound m d s (3*s+1)) := by
  apply C5.digits_width z le_rfl
  intro i
  rw [pow_add]
  apply (b i).trans (Nat.mul_le_mul_right _ ?_)
  rw [pow_succ]
  have := Nat.one_le_two_pow (n:=d)
  omega

private theorem table_scan_linear {m d s} (B : Mat m d) (V : List (Coeff d)) (t : Point m)
    (ws : width B ≤ s) (ts : pwidth t ≤ s) (fac : ∀ v ∈ V, C5.Digits v ((2^digitBound m d s (3*s+1))))
    (n k : ℕ) (room : k+n ≤ 2^d+1) (A : Table d) (valid : C5.BoundedTable A (fun z => C5.Digits z (k*(2^digitBound m d s (3*s+1))))) :
    let r := enumerateLoop B V t n A
    C5.BoundedTable r.out (fun z => C5.Digits z ((k+n)*(2^digitBound m d s (3*s+1)))) ∧
      C5.Scan r (enumData m d s) (n*(2*(2^d)+V.length)+1) := by
  let W := C5.vectorWidth d (d+1+digitBound m d s (3*s+1))
  induction n generalizing k A with
  | zero => exact ⟨by simpa only [enumerateLoop,Nat.add_zero,paid] using valid,
      by simpa only [enumerateLoop,Nat.zero_mul,Nat.zero_add] using C5.Scan.paid A (enumData m d s) 1⟩
  | succ n ih =>
    have getW (j z b) (e : C5.slot A j = some (z,b)) : zwidth z ≤ W :=
      enum_output_width z (valid.2 _ _ _ e) (by omega)
    have pop := C5.pop_charge B t A (w := enumData m d s) (fun j z b e => by
      have := getW j z b e
      change _ ≤ walkData m d s+2*s+3*W+10
      omega)
    have spec := C5.pop_spec B t A
    let data := popIndex B t A
    let body : Option (ℕ × ℚ × Coeff d) → Run (Table d) := fun v => match v with
      | none => pure A
      | some (j,q,z) => do
        let T ← V.foldlM (relax B t z q) (A.setIfInBounds j (some (z,false)))
        enumerateLoop B V t n T
    change C5.BoundedTable (body data.out).out _ ∧ C5.Scan (data >>= body) _ _
    cases e : data.out with
    | none =>
      refine ⟨C5.table_weaken valid (fun z b i => (b i).trans (Nat.mul_le_mul_right _ (by omega))),?_⟩
      apply C5.Scan.mono (C5.Scan.bind pop (by (rw [e]; exact C5.Scan.pure A _)))
      rw [valid.1,Nat.succ_mul]; omega
    | some p =>
      obtain ⟨j,q,u⟩ := p
      rw [e] at spec
      have src := valid.2 j u true spec.1
      have uw := getW j u true spec.1
      let Q := fun z : Coeff d => C5.Digits z ((k+1)*(2^digitBound m d s (3*s+1)))
      have start : C5.BoundedTable (A.setIfInBounds j (some (u,false))) Q :=
        C5.table_weaken (C5.table_write valid j u false src) (fun z b i => (b i).trans (Nat.mul_le_mul_right _ (by omega)))
      have scan (v) (mem : v ∈ V) (T : Table d) (ok : C5.BoundedTable T Q) :
          C5.BoundedTable (relax B t u q T v).out Q ∧ C5.Scan (relax B t u q T v) (enumData m d s) 1 := by
        have small := fac v mem
        have vw : zwidth v ≤ W := enum_output_width (m:=m) (s:=s) (k := 1) v (by simpa using small) (by omega)
        have add : Q (u+v) := by
          intro i
          exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add (src i) (small i)).trans_eq
            (by rw [Nat.add_mul,one_mul]))
        have oldW : ((C5.slot T (parity (u+v))).map (fun p => zwidth p.1)).getD 0 ≤ W := by
          cases old : C5.slot T (parity (u+v)) with
          | none => exact Nat.zero_le _
          | some p => exact enum_output_width p.1 (ok.2 _ _ _ old) (by omega)
        unfold relax
        rw [C5.view_value]
        refine ⟨?_, C5.Scan.charge _ ?_⟩
        · change C5.BoundedTable (if _ then T.setIfInBounds _ (some (u+v,true)) else T) Q
          generalize (_ && _) = tag
          cases tag
          · exact ok
          · exact C5.table_write ok _ _ _ add
        · change width B+pwidth t+zwidth u+zwidth v+
            ((C5.slot T (parity (u+v))).map (fun p => zwidth p.1)).getD 0 ≤ walkData m d s+2*s+3*W+10
          omega
      have swe := C5.fold_scan V (relax B t u q) (fun T => C5.BoundedTable T Q) scan _ start
      obtain ⟨rv,rs⟩ := ih (k+1) (by omega) _ swe.1
      have tr := C5.Scan.bind swe.2 (f := fun T => enumerateLoop B V t n T) rs
      have bt : C5.Scan (body data.out) (enumData m d s) (V.length*1+(n*(2*2^d+V.length)+1)) := by rw [e]; exact tr
      refine ⟨by simpa only [body,Bind.bind,show k+n.succ=k+1+n by omega] using rv,C5.Scan.mono (C5.Scan.bind pop bt) ?_⟩
      rw [valid.1,Nat.mul_one]; nlinarith only

private theorem enum_scan_linear {m d s} (B : Mat m d) (h : FullColRank B) (V : List (Coeff d))
    (hv : Facets B V) (t : Point m) (ws : width B ≤ s) (ts : pwidth t ≤ s) :
    let r := enumerate B V t
    C5.Scan r (enumData m d s) (4^d*(80*(s+1))) ∧ r.out.length ≤ 2^d ∧
    ∀ z ∈ r.out, zwidth z ≤ C5.vectorWidth d (d+1+digitBound m d s (3*s+1)) := by
  let z := (cvp B V t).out
  let A : Table d := Array.replicate (2^d) none
  have seed := cvp_scan_linear B h V hv t ws ts
  have dim : d ≤ s := by dsimp [width] at ws; omega
  have mag := position_norm_of_residual seed.2 (C5.target_norm t ts (by dsimp [width] at ws; omega : m ≤ s))
  have fac (v) (hm : v ∈ V) : C5.Digits v ((2^digitBound m d s (3*s+1))) :=
    digits_of_norm B h ws v ((C5.facet_norm B ws v ((hv.2 _).mp hm)).trans
      (pow_le_pow_right₀ (by norm_num) (show 3*s ≤ 3*s+1 by omega)))
  have init : C5.BoundedTable (A.setIfInBounds (parity z) (some (z,true))) (fun v => C5.Digits v (1*(2^digitBound m d s (3*s+1)))) :=
    C5.table_write (C5.table_empty _) _ _ _ (by simpa only [one_mul,C5.Digits] using digits_of_norm B h ws z mag)
  obtain ⟨valid,scan⟩ := table_scan_linear B V t ws ts fac (2^d) 1 (by omega) _ init
  let T := (enumerateLoop B V t (2^d) (A.setIfInBounds (parity z) (some (z,true)))).out
  have done := C5.Scan.bind scan (f := fun T => (pure (tableValues T) : Run _)) (C5.Scan.pure _ (enumData m d s))
  have body : C5.Scan (enumerateFrom B V t z) (enumData m d s) _ :=
    C5.Scan.bind (C5.Scan.paid () (enumData m d s) (4*2^d+d+1))
      (f := fun _ => do
        let T ← enumerateLoop B V t (2^d) (A.setIfInBounds (parity z) (some (z,true)))
        pure (tableValues T)) done
  have wide : walkData m d s ≤ enumData m d s := by dsimp only [enumData]; omega
  refine ⟨C5.Scan.mono (C5.Scan.bind (C5.Scan.widen seed.1 wide) body) ?_,(C5.values_size T).trans valid.1.le,?_⟩
  · have len : V.length ≤ 2*2^d := by have := facet_count h hv; omega
    rw [show (4:ℕ)^d=2^d*2^d by rw [← mul_pow]; rfl]
    have hp : 1 ≤ 2^d := Nat.one_le_two_pow
    nlinarith [Nat.mul_le_mul_left (2^d) hp,Nat.mul_le_mul_left s (Nat.mul_le_mul hp hp)]
  · intro v mem
    exact enum_output_width v (C5.table_values valid v mem) (by omega)

theorem enum_model_bounds {m d s} (B : Mat m d) (rk : FullColRank B) (V : List (Coeff d))
    (facets : Facets B V) (t : Point m) (wb : width B ≤ s) (wt : pwidth t ≤ s) :
    let r := C5.enumerate B V t
    r.peak ≤ enumData m d s ∧ r.work ≤ (4^d*(80*(s+1)))*arithmeticFee (enumData m d s) ∧
      ∀ z∈r.out, zwidth z ≤ 1+d*(d+1+digitBound m d s (3*s+1)+2) := by
  obtain ⟨scan,_,vectors⟩ := enum_scan_linear B rk V facets t wb wt
  exact ⟨C5.Scan.peak scan,C5.Scan.work scan,vectors⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
