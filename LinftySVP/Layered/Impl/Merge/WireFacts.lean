import LinftySVP.Layered.Impl.Merge.Geometry
import LinftySVP.Layered.Impl.Merge.Buckets

/-! The unreduced radius words used by the machine have a bound on every
callable merge request, including roots reached after a composite acceptance.
The constructor also exposes the real row fields of the original wire packet. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.WireFacts
open Algorithm Structured Model Kit
open scoped Classical

def radius (a : Input) (ell : ℚ) (j : ℕ) : Key.Radius :=
  ⟨ell.num.natAbs*(a.n^3+1)*20^j,ell.den*a.n^3*19^j,
    Nat.mul_pos (Nat.mul_pos ell.den_pos (pow_pos a.valid.1 _)) (by positivity)⟩

theorem radius_value (a : Input) (ell : ℚ) (pos : 0 ≤ ell) (j : ℕ) :
    (radius a ell j).value = rationalWidth a.n ell j := by
  have dn : (a.n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt a.valid.1)
  have dx : (ell.den:ℚ) ≠ 0 := by exact_mod_cast ell.den_ne_zero
  have mag : (ell.num.natAbs : ℚ) = (ell.num : ℚ) := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg (show (0:ℚ) ≤ ell.num by exact_mod_cast Rat.num_nonneg.mpr pos)]
  simp only [radius,Key.Radius.value,rationalWidth,rationalEta,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat,mag,← Rat.mul_den_eq_num,div_pow]
  field_simp

theorem radius_next (a : Input) (ell : ℚ) (j : ℕ) :
    (radius a ell (j+1)).num = (radius a ell j).num*20 ∧
      (radius a ell (j+1)).den = (radius a ell j).den*19 := by simp [radius,pow_succ,Nat.mul_assoc]

theorem scale {r a d j xs ys} (call : MergeAt r a d j xs ys) :
    0 < d.ell ∧ j ≤ depthSearchBound a.n := by
  obtain ⟨k,c,_,node,_,rfl,_,_⟩ := call
  obtain ⟨ell,member,z,g,_,root⟩ := node.active
  have same := congrArg GridData.ell (root_return root).1
  have positive := scaleGrid_positive a.B a.valid.1 a.valid.2 member
  exact ⟨same ▸ positive,(Nat.sub_le ..).trans ((treeDepth_eq a.n) ▸ computedDepth_le_searchBound a.n)⟩

def B (a : Input) := payloadBits a+3*a.n+5*(depthSearchBound a.n+1)+8

theorem wide (a : Input) {w : Window} {levels xs} (sz : sized w a levels xs) :
    4*B a+5 ≤ (w.env 0).width := by
  let t := a.n+a.S+payloadBits a+2
  have depth : depthSearchBound a.n+1 ≤ payloadBits a := by
    have one : 0 < 4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B := by omega
    have under := Nat.le_mul_of_pos_right (depthSearchBound a.n+1) one
    unfold payloadBits meshBits
    omega
  have hpow : t ≤ t^6 := Nat.le_self_pow (by decide) t
  have compare : 4*B a+5 ≤ 100*t := by dsimp [B,t]; omega
  have wd := sz.2
  change 100*t^6 ≤ w.width at wd
  exact (compare.trans (Nat.mul_le_mul_left 100 hpow)).trans (wd.trans (by simp [Window.env]; omega))

theorem size_bounds (a : Input) {w : Window} {levels xs} (nonzero : 0 < levels) (sz : sized w a levels xs) :
    a.S ≤ w.hi ∧ a.S ≤ (w.env 0).width := by
  have large := Nat.le_self_pow (by decide : 2048 ≠ 0) (a.n+a.S+2)
  have factor : (a.n+a.S+2)^2048 ≤ page a.n a.S :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^a.n))
  have many := Nat.le_mul_of_pos_left (page a.n a.S) nonzero
  have limit := sz.1
  have swidth := sz.2
  have hpow := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
  unfold stdWidth at swidth
  exact ⟨by omega,by simp [Window.env]; omega⟩

theorem radius_size (a : Input) (ell : ℚ) (j : ℕ) (depth : j ≤ depthSearchBound a.n+1)
    (xn : bits ell.num ≤ payloadBits a) (xd : ell.den.size ≤ payloadBits a) :
    (radius a ell j).num.size ≤ B a ∧ (radius a ell j).den.size ≤ B a := by
  have nw : addressBits a.n ≤ a.n := Implementation.MatrixParsing.addressBits_le_value _
  have h3 := Implementation.addressBits_pow_le a.n 3
  have hs := Implementation.MatrixParsing.addressBits_add_le (a.n^3) 1
  have p1 := Implementation.addressBits_mul_le ell.num.natAbs (a.n^3+1)
  have p2 := Implementation.addressBits_mul_le (ell.num.natAbs*(a.n^3+1)) (20^j)
  have d1 := Implementation.addressBits_mul_le ell.den (a.n^3)
  have d2 := Implementation.addressBits_mul_le (ell.den*a.n^3) (19^j)
  have w20 := Implementation.addressBits_pow_le 20 j
  have w19 := Implementation.addressBits_pow_le 19 j
  have wone : addressBits 1 = 1 := rfl
  have wt : addressBits 20 = 5 := rfl
  have ws : addressBits 19 = 5 := rfl
  change addressBits ell.num.natAbs ≤ _ at xn
  change addressBits ell.den ≤ _ at xd
  change addressBits (ell.num.natAbs*(a.n^3+1)*20^j) ≤ B a ∧ addressBits (ell.den*a.n^3*19^j) ≤ B a
  rw [wt] at w20
  rw [ws] at w19
  unfold B
  omega

theorem payload_width {a : Input} {d : GridData a.n} {j xs ys}
    (bound : (Request.merge (a := a) d j xs ys).widthOK) :
    (bits d.ell.num ≤ payloadBits a ∧ d.ell.den.size ≤ payloadBits a) ∧
      ∀ x ∈ xs ++ ys, ∀ i, Coordinates.Width (x i) (B a) := by
  have each {x : Vec a.n} (hx : x ∈ xs ++ ys) (i : Fin a.n) {z : ℤ} (hz : z ∈ wordsQ (x i)) :
      bits z ≤ payloadBits a := by
    have co : z ∈ wordsV x := List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hz⟩
    apply bound z
    rcases List.mem_append.mp hx with h|h
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,h,co⟩)))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,h,co⟩))
  have ell {z : ℤ} (hz : z ∈ wordsQ d.ell) := bound z (by
    simp only [Request.payload,gridWords,List.mem_append]
    tauto)
  refine ⟨⟨ell (z := d.ell.num) (by simp [wordsQ]),ell (z := (d.ell.den:ℤ)) (by simp [wordsQ])⟩,?_⟩
  intro x hx i
  have le : payloadBits a ≤ B a := by unfold B; omega
  exact ⟨(each hx i (z := (x i).num) (by simp [wordsQ])).trans le,(each hx i (z := ((x i).den:ℤ)) (by simp [wordsQ])).trans le⟩

structure Header (w : Window) (a : Input) (d : GridData a.n) (j : ℕ) (m : Memory) : Prop where
  num : m (w.ptr+4*(a.n*a.n)+a.n+4) = d.ell.num
  den : m (w.ptr+4*(a.n*a.n)+a.n+5) = d.ell.den
  level : m (w.ptr+4*(a.n*a.n)+a.n+8) = j

theorem header {w a d j xs ys m} (packet : PacketData w (Request.merge (a := a) d j xs ys).payload m) :
    Header w a d j m := by
  let prior := wordsB a.B ++ gammaWords d.gamma
  let rest := listWords xs ++ listWords ys
  have base (b : RationalBasis a.n) : (wordsB b).length = 1+2*a.n*a.n := by
    have v (x : Vec a.n) : (wordsV x).length = 2*a.n := by
      simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
    simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,v,Nat.mul_comm,Nat.add_comm]
  have offset : prior.length = 4*(a.n*a.n)+a.n+3 := by simp [prior,gammaWords,base]; ring
  have eqn : (Request.merge (a := a) d j xs ys).payload =
      prior ++ [d.ell.num,(d.ell.den:ℤ),d.delta.num,(d.delta.den:ℤ),(j:ℤ)] ++ rest := by
    simp [Request.payload,prior,rest,gridWords,wordsQ,List.append_assoc]
  let tail := [d.ell.num,(d.ell.den:ℤ),d.delta.num,(d.delta.den:ℤ),(j:ℤ)]
  have seen : Frame.Stored m (w.ptr+1) ((prior++tail)++rest) := by rw [← eqn]; exact packet.word
  have raw (i : ℕ) (hi : i < 5) : m (w.ptr+1+prior.length+i) = tail[i]'(by simpa [tail] using hi) := by
    have pr := seen (prior.length+i) (by simp [tail]; omega)
    rw [List.getElem_append_left (by simp [tail]; omega),List.getElem_append_right (by omega)] at pr
    simpa [Nat.add_assoc] using pr
  have first := raw 0 (by decide)
  have second := raw 1 (by decide)
  have fourth := raw 4 (by decide)
  rw [offset] at first second fourth
  constructor
  · change m (_+0) = d.ell.num at first
    convert first using 2 <;> omega
  · change m (_+1) = (d.ell.den:ℤ) at second
    convert second using 2 <;> omega
  · change m (_+4) = (j:ℤ) at fourth
    convert fourth using 2 <;> omega

end LinftySVP.Layered.Main.Impl.Merge.WireFacts
