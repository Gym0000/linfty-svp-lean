import LinftySVP.Layered.Impl.Terminal.DifferenceLoop
import LinftySVP.Layered.Proofs.ListWordsBound

/-! Reachable occurrence widths small enough to pay for the normalized
subtraction loop, both C2/C11 calls and marshalling inside two report fees. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Model Preprocessing ReduceBasis FasterSVP.GDD26
open private magExp meshDen mesh_den_eq meshDen_bits node_ctx EntryOk from LinftySVP.Layered.Proofs.ListWords
open private listDen listDen_pos list_context build_entries from LinftySVP.Layered.Proofs.ListWordsBound

def rowBits (a : Input) (d : GridData a.n) := magExp a + (listDen d).size
def rowBound (a : Input) := magExp a + meshBits a + a.S + primeBits a + 1

theorem rowBits_le {r : Reduction} (spec : ReductionSpec r) {a : Input} {d : GridData a.n}
    {k c} (hn : NodeAt r a d k c) : rowBits a d ≤ rowBound a := by
  obtain ⟨ell,g,A,md,_,he,hg,rfl,hsel,hvalid,hp,_,rfl,_,_,_⟩ := node_ctx r a hn
  have dm := meshDen_bits a g.p ell he (by (obtain ⟨p,acc,gen⟩ := hg; rwa [gamma_prime_tag gen])) hp
  obtain ⟨D,hD,hs,hd⟩ := C5.reachable_denominator a ell he g hg
  have basis : (denLcm A).size ≤ a.S+primeBits a+1 := by
    rw [denLcm_eq_of_sameLattice (hsel ▸ (spec g.basis hvalid).1)]
    exact (Nat.size_le_size (Nat.le_of_dvd hD hd)).trans hs
  change magExp a + ((mesh a.B g.p ell).den * denLcm A).size ≤ rowBound a
  rw [mesh_den_eq a g.p ell hp]
  have mult := Encoding.natSize_mul_le (meshDen a g.p ell) (denLcm A)
  unfold rowBound
  omega

private theorem coordinateWidth {D e : ℕ} (pos : 0 < D) (q : ℚ) (div : q.den ∣ D)
    (mag : |(q : ℝ)| ≤ (2 : ℝ)^e) : Rational.Width q (e+D.size) := by
  have den := Nat.le_of_dvd pos div
  have num : (q.num : ℝ) = (q : ℝ)*q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
  have lt : (q.num.natAbs : ℝ) < (2 : ℝ)^(e+D.size) := by
    rw [Nat.cast_natAbs,Int.cast_abs,num,abs_mul,abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den),pow_add]
    exact (mul_le_mul mag (Nat.cast_le.mpr den) (Nat.cast_nonneg _) (by positivity)).trans_lt
      (mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_size_self D) (by positivity))
  exact ⟨Nat.size_le.mpr (by exact_mod_cast lt),(Nat.size_le_size den).trans (by omega)⟩

theorem row_width {r : Reduction} (spec : ReductionSpec r) {a : Input} {d : GridData a.n}
    {k c} (hn : NodeAt r a d k c) (xs : List (Vec a.n))
    (built : Except.ok xs ∈ (build a.S d k c).value.support) {v} (hv : v ∈ xs) :
    ∀ i, Rational.Width (v i) (rowBits a d) := by
  obtain ⟨den,mag⟩ := (build_entries (list_context spec hn).1 hn xs built).2 v hv
  intro i
  exact coordinateWidth (listDen_pos d) _ (den i)
    ((mag i).trans (div_le_self (by positivity) (by norm_num)))

theorem row_machine_width {r : Reduction} (spec : ReductionSpec r) {a : Input} {d : GridData a.n}
    {k c} (hn : NodeAt r a d k c) {w : Window} {levels bytes} (sz : sized w a levels bytes) :
    2*rowBits a d+1 ≤ (w.env 0).width := by
  have maxRow : rowBits a d ≤ payloadBits a := (list_context spec hn).2
  have big := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
  have enough := sz.2
  unfold stdWidth at enough
  change _ ≤ w.width+addressBits (max w.hi 0)+2
  omega

private theorem rowBound_price (a : Input) : rowBound a ≤ 10^54*a.X^94 := by
  let x := a.X
  have x1 : 1 ≤ x := a.positive
  have n : a.n ≤ x := by dsimp [x,Input.X]; omega
  have s : a.S ≤ x := by dsimp [x,Input.X]; omega
  have n1 : a.n+1 ≤ x := by dsimp [x,Input.X]; omega
  have n2 : a.n+2 ≤ 2*x := by dsimp [x,Input.X]; omega
  let cand := 2*x+312*x^4+14+54*x^7*(4*x^3+12)
  have candLe : candidateEncodingBound a.B ≤ cand := by
    change 2*a.n+312*a.S^4+14+54*x^7*(4*a.n^3+12) ≤ _
    dsimp [cand]; gcongr
  let det := 2*(x*x+x*x)+4*(x*(x+1)+1)+3
  have detLe : determinantEncodingBound a.B ≤ det := by
    change 2*(a.n*a.n+a.n*a.S)+4*(a.n*(a.S+1)+1)+3 ≤ _
    dsimp [det]; gcongr
  let pr := det+19*x+x*cand+36*(8*32^14*(2*x)^94)+24
  have prLe : primeBits a ≤ pr := by
    unfold primeBits hMajor
    dsimp only [pr]
    gcongr
  let dep := 304*x^6
  have depLe : depthSearchBound a.n ≤ dep := by unfold depthSearchBound dep; gcongr
  let meshMax := 2*(pr+x+cand+(dep+1)*(4*x^3+19+23*dep+cand)+10*x)+17
  have meshLe : meshBits a ≤ meshMax := by unfold meshBits meshMax; gcongr
  have magLe : magExp a ≤ 4*x^3+19+23*dep+cand := by unfold magExp dep; gcongr
  have upper : rowBound a ≤ (4*x^3+19+23*dep+cand)+meshMax+x+pr+1 := by unfold rowBound; gcongr
  apply upper.trans
  change _ ≤ 10^54*x^94
  dsimp only [meshMax,pr,dep,cand,det]
  have powers (k : ℕ) (hk : k ≤ 94) := Nat.pow_le_pow_right x1 hk
  have const := Nat.one_le_pow 94 x x1
  have lin : x ≤ x^94 := by simpa using powers 1 (by decide)
  have h2 := powers 2 (by decide)
  have h3 := powers 3 (by decide)
  have h4 := powers 4 (by decide)
  have h5 := powers 5 (by decide)
  have h6 := powers 6 (by decide)
  have h7 := powers 7 (by decide)
  have h8 := powers 8 (by decide)
  have h9 := powers 9 (by decide)
  have h10 := powers 10 (by decide)
  have h11 := powers 11 (by decide)
  have h12 := powers 12 (by decide)
  have h13 := powers 13 (by decide)
  have h16 := powers 16 (by decide)
  ring_nf
  omega

/-- Includes the difference walk, a matrix copy, both directions of update
marshalling, all guard/adapter charges and the frozen candidate fee. -/
theorem report_price {r : Reduction} (spec : ReductionSpec r) {a : Input} {d : GridData a.n}
    {c xs ys} (reached : TerminalAt r a d c xs ys) :
    overhead a.n a.S + ((84+60*rowBits a d)*a.n+3) + 100*(a.n+1)^2 + 1000 ≤ 2*overhead a.n a.S := by
  obtain ⟨⟨_,he,hr⟩,_,_⟩ := reached
  have row := (rowBits_le spec (NodeAt.root he hr)).trans (rowBound_price a)
  let x := a.X
  have pos : 1 ≤ x := a.positive
  have n : a.n ≤ x := by dsimp [x,Input.X]; omega
  have n1 : a.n+1 ≤ x := by dsimp [x,Input.X]; omega
  have u : (84+60*rowBits a d)*a.n + 3 + 100*(a.n+1)^2 + 1000 ≤
      (84+60*(10^54*x^94))*x + 3 + 100*x^2 + 1000 := by gcongr
  have v : (84+60*(10^54*x^94))*x + 3 + 100*x^2 + 1000 ≤ 10^60*x^128 := by
    have const := Nat.one_le_pow 128 x pos
    have lin := Nat.le_self_pow (by decide : 128 ≠ 0) x
    have sqr := Nat.pow_le_pow_right pos (by decide : 2 ≤ 128)
    have pow := Nat.pow_le_pow_right pos (by decide : 95 ≤ 128)
    ring_nf
    omega
  have affordable : (84+60*rowBits a d)*a.n+3 + 100*(a.n+1)^2 + 1000 ≤ overhead a.n a.S := u.trans v
  rw [two_mul]
  omega

end LinftySVP.Layered.Main.Impl.Terminal
