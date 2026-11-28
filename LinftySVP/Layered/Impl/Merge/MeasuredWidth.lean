import LinftySVP.Layered.Impl.Merge.InputSize
import LinftySVP.Layered.Impl.Merge.Coordinates
import LinftySVP.Layered.Proofs.ListWordsBound

/-! A numerical bound for the Euclidean divisions in one retained
difference. The frozen loose payload envelope suffices for operand safety.
The actual coordinate width in reachable lists also fits the per-report fee. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.MeasuredWidth
open Algorithm Model Preprocessing FasterSVP.GDD26
open private magExp EntryOk node_ctx meshDen_bits mesh_den_eq from LinftySVP.Layered.Proofs.ListWords
open private listDen listDen_pos list_context build_entries from LinftySVP.Layered.Proofs.ListWordsBound

def amount (a : Input) := magExp a+meshBits a+a.S+primeBits a+1

private theorem denominator {a : Input} {r d k c} (spec : ReductionSpec r) (hn : NodeAt r a d k c) :
    (listDen d).size ≤ meshBits a+a.S+primeBits a+1 := by
  obtain ⟨ell,g,A,md,_,scale,gamma,rfl,sel,valid,pos,_,rfl,_,_,_⟩ := node_ctx r a hn
  have prime : PrimeAt a ell g.p := by
    obtain ⟨p,t,h⟩ := gamma
    rwa [gamma_prime_tag h]
  have md := meshDen_bits a g.p ell scale prime pos
  obtain ⟨D,hD,hsize,dvd⟩ := C5.reachable_denominator a ell scale g gamma
  have den : (denLcm A).size ≤ a.S+primeBits a+1 := by
    rw [denLcm_eq_of_sameLattice (sel ▸ (spec g.basis valid).1)]
    exact (Nat.size_le_size (Nat.le_of_dvd hD dvd)).trans hsize
  change ((mesh a.B g.p ell).den * denLcm A).size ≤ _
  rw [mesh_den_eq a g.p ell pos]
  exact (Encoding.natSize_mul_le _ _).trans (by omega)

private theorem coordinate {D E : ℕ} (x : ℚ) (dp : 0 < D) (hd : x.den ∣ D)
    (hm : |(x:ℝ)| ≤ (2:ℝ)^E) : Coordinates.Width x (E+D.size) := by
  have den := Nat.le_of_dvd dp hd
  have num : (x.num:ℝ) = (x:ℝ)*x.den := by exact_mod_cast (Rat.mul_den_eq_num x).symm
  have lt : (x.num.natAbs:ℝ) < (2:ℝ)^(E+D.size) := by
    rw [Nat.cast_natAbs,Int.cast_abs,num,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ x.den),pow_add]
    have small : (D:ℝ) < (2:ℝ)^D.size := by exact_mod_cast Nat.lt_size_self D
    exact (mul_le_mul hm (by exact_mod_cast den) (Nat.cast_nonneg _) (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left small (by positivity))
  exact ⟨Nat.size_le.mpr (by exact_mod_cast lt),(Nat.size_le_size den).trans (Nat.le_add_left ..)⟩

theorem reachable {r : Reduction} {a : Input} {d j xs ys} (spec : ReductionSpec r)
    (call : MergeAt r a d j xs ys) : ∀ x ∈ xs ++ ys, ∀ i, Coordinates.Width (x i) (amount a) := by
  obtain ⟨k,c,o,node,shift,_,lx,ry⟩ := call
  have hleft := node.left shift
  obtain ⟨scope,_⟩ := list_context spec hleft
  have size := denominator spec hleft
  intro x member i
  have ok : EntryOk (listDen d) ((2:ℝ)^magExp a/2) x := by
    rcases List.mem_append.mp member with hx|hy
    · exact (build_entries scope hleft xs lx).2 x hx
    · exact (build_entries scope (node.right shift) ys ry).2 x hy
  have h := coordinate (x i) (listDen_pos d) (ok.1 i) ((ok.2 i).trans (div_le_self (by positivity) (by norm_num)))
  exact ⟨h.num.trans (by unfold amount; omega),h.den.trans (by unfold amount; omega)⟩

private theorem dim (a : Input) : a.n+2 ≤ a.X := by
  have := InputSize.value a; unfold Input.X; omega

theorem polynomial (a : Input) : amount a ≤ 10^27*a.X^94 := by
  let X := a.X
  have positive : 0 < X := a.positive
  have d : a.n+2 ≤ X := dim a
  have s : a.S+1 ≤ X := by dsimp [X,Input.X]; omega
  have up (e f : ℕ) (le : e ≤ f) : X^e ≤ X^f := Nat.pow_le_pow_right positive le
  have min (e : ℕ) : 1 ≤ X^e := Nat.one_le_pow _ _ positive
  have dimP (e : ℕ) : a.n^e ≤ X^e := Nat.pow_le_pow_left (by omega) e
  have sP (e : ℕ) : a.S^e ≤ X^e := Nat.pow_le_pow_left (by omega) e
  have dP (e : ℕ) : (a.n+1)^e ≤ X^e := Nat.pow_le_pow_left (by omega) e
  have hmajor : hMajor a.n ≤ 10^22*X^94 := Nat.mul_le_mul (by decide : 8*32^14 ≤ 10^22) (Nat.pow_le_pow_left d _)
  have d1 : a.n ≤ X := by omega
  have s1 : a.S ≤ X := by omega
  have x1 (e : ℕ) (h : 0 < e) : X ≤ X^e := Nat.le_self_pow h.ne' _
  have sizeB : FasterSVP.GDD26.size a.B = a.S := rfl
  have price : candidateEncodingBound a.B ≤ 1200*X^10 := by
    have hp : 4*a.n^3+12 ≤ 16*X^3 := by have := dimP 3; have := min 3; omega
    have hmul := Nat.mul_le_mul_left (54*X^7) hp
    have eq : (54*X^7)*(16*X^3) = 864*X^10 := by ring
    rw [eq] at hmul
    have d' := d1.trans (x1 10 (by decide)); have q' := (sP 4).trans (up 4 10 (by decide)); have one := min 10
    unfold candidateEncodingBound
    rw [sizeB]
    change 2*a.n+312*a.S^4+14+54*X^7*(4*a.n^3+12) ≤ _; omega
  have det : determinantEncodingBound a.B ≤ 16*X^2 := by
    have nn := Nat.mul_le_mul d1 d1
    have ns := Nat.mul_le_mul d1 s1
    have ns' := Nat.mul_le_mul d1 s
    have one := min 2
    unfold determinantEncodingBound
    rw [sizeB]; rw [show X^2=X*X by ring] at *; omega
  have prime : primeBits a ≤ 10^24*X^94 := by
    have product := Nat.mul_le_mul d1 price
    rw [show X*(1200*X^10)=1200*X^11 by ring] at product
    have x2 := up 2 94 (by decide); have x11 := up 11 94 (by decide); have one := min 94
    have small := d1.trans (x1 94 (by decide))
    unfold primeBits; omega
  have depth : depthSearchBound a.n ≤ 304*X^6 := Nat.mul_le_mul_left _ (dP 6)
  have mag : magExp a ≤ 10000*X^10 := by
    have three := (dimP 3).trans (up 3 10 (by decide)); have six := up 6 10 (by decide); have one := min 10
    change 4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B ≤ _
    omega
  have mesh : meshBits a ≤ 10^26*X^94 := by
    have accum : 4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B ≤ 10000*X^10 := mag
    have dep : depthSearchBound a.n+1 ≤ 305*X^6 := by have := min 6; omega
    have product := Nat.mul_le_mul dep accum
    rw [show 305*X^6*(10000*X^10)=3050000*X^16 by ring] at product
    have x16 := up 16 94 (by decide); have x10 := up 10 94 (by decide); have min' := min 94
    have linear := x1 94 (by decide)
    unfold meshBits; omega
  have x10 := up 10 94 (by decide); have one := min 94; have sz := s1.trans (x1 94 (by decide))
  change magExp a+meshBits a+a.S+primeBits a+1 ≤ 10^27*X^94
  omega

/-- The cost of the full gcd-and-store loop on a report fits a fraction of
the original report price, even at the smallest valid dimension. -/
theorem append_price (a : Input) : (33+24*amount a)*a.n+9 ≤ 10^30*a.X^95 := by
  have d : a.n ≤ a.X := (Nat.le_add_right _ 2).trans (dim a)
  have m := Nat.mul_le_mul (polynomial a) d
  rw [Nat.mul_assoc,← pow_succ] at m
  change amount a*a.n ≤ 10^27*a.X^95 at m
  have one := Nat.one_le_pow 95 a.X a.positive
  have linear := d.trans (Nat.le_self_pow (by decide : 95 ≠ 0) a.X)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end LinftySVP.Layered.Main.Impl.Merge.MeasuredWidth
