import LinftySVP.Layered.Enumeration.Proofs.Resources.CoordBits
import LinftySVP.Layered.Enumeration.Proofs.Resources.Layout
import LinftySVP.Layered.Enumeration.Assembly.Base

/-! # The resources export

* `layout` (closed monomials, `Layout.lean`), valid for every callback/basic price;
* `coord_bits` by Cramer's rule (`CoordBits.lean`);
* `write_fits`: the written list is `ordered a j.active`, a list of the stored
  ambient rational vectors; their words are bounded by the `WordBound` stored in
  `journalRep`, and the list length is at most `j.rows.length ≤ p.slots a`;
* `basic_cover`: `(C, k)` from the public `commonCost base`, and for each callback a
  (noncomputable) monomial `basicFor callback` covering `basicWork` after removing
  its single `3^n` factor. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Resources

open Algorithm LinftySVP.Layered.Main LinftySVP.Layered.Main.Model FasterSVP.GDD26
open Preprocessing.ClosureB07Polynomial

/-! ## Write fits -/

theorem ordered_length_le (a : Input) (j : Journal a.n) :
    (ordered a j.active).length ≤ j.rows.length := by
  unfold ordered Journal.active
  simp only [List.length_map, Finset.length_sort]
  calc
    _ ≤ (j.rows.drop j.first).toFinset.card := Finset.card_image_le
    _ ≤ (j.rows.drop j.first).length := List.toFinset_card_le _
    _ ≤ j.rows.length := by simp

theorem ordered_coordinateWords_bound (p : Prices) (a : Input) (j : Journal a.n)
    (h : Layered.Heap) (hj : journalRep p a j h) :
    ∀ z ∈ Write.coordinateWords (Write.coordinates (ordered a j.active)), bits z ≤ payloadBits a := by
  have hsub : ∀ v ∈ j.active, v ∈ j.rows := by
    intro v hv
    exact List.mem_of_mem_drop (List.mem_toFinset.mp hv)
  have hord := (ordered_correct a j.active (fun v hv => (hj.2.2.1 v (hsub v hv)).1)).2
  intro z hz
  simp only [Write.coordinateWords, Write.coordinates, List.mem_flatMap] at hz
  obtain ⟨q, ⟨v, hv_ord, hq⟩, hz_q⟩ := hz
  have hz_v : z ∈ Model.wordsV v := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    simp only [Model.wordsV, List.mem_flatten]
    exact ⟨Model.wordsQ (v i), List.mem_ofFn.mpr ⟨i, rfl⟩, hz_q⟩
  exact (hj.2.2.1 v (hsub v ((hord v).mp hv_ord))).2.2.1 z hz_v

theorem encRat_length_le_of_words (q : ℚ) (P : ℕ) (hnum : bits q.num ≤ P)
    (hden : bits (q.den : ℤ) ≤ P) : (encRat q).length ≤ 4 * P + 3 := by
  rw [Preprocessing.Encoding.encRat_length]
  simp only [bits, FasterSVP.RAM.bits, Int.natAbs_natCast] at hnum hden
  omega

theorem coordinateBits_length_le (qs : List ℚ) (P : ℕ)
    (hq : ∀ q ∈ qs, (encRat q).length ≤ 4 * P + 3) :
    (Write.coordinateBits qs).length ≤ qs.length * (4 * P + 3) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have h1 := hq q List.mem_cons_self
    have h2 := ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))
    simp only [Write.coordinateBits, List.flatMap_cons, List.length_append,
      List.length_cons] at h2 ⊢
    rw [Nat.succ_mul]
    omega

theorem encodeVectorList_length_le (a : Input) (vs : List (Vec a.n))
    (hw : ∀ z ∈ Write.coordinateWords (Write.coordinates vs), bits z ≤ payloadBits a) :
    (encodeVectorList vs).length ≤
      (2 * a.n + 1) + (2 * vs.length + 1) + vs.length * a.n * (4 * payloadBits a + 3) := by
  rw [Write.encodeVectorList_eq]
  simp only [List.length_append]
  have h1 := Preprocessing.Encoding.encNat_length_le_value a.n
  have h2 := Preprocessing.Encoding.encNat_length_le_value vs.length
  have h3 := coordinateBits_length_le (Write.coordinates vs) (payloadBits a) (by
    intro q hq
    apply encRat_length_le_of_words
    · exact hw _ (List.mem_flatMap.mpr ⟨q, hq, by simp [Model.wordsQ]⟩)
    · exact hw _ (List.mem_flatMap.mpr ⟨q, hq, by simp [Model.wordsQ]⟩))
  rw [Write.coordinates_length] at h3
  omega

theorem encode_le_outputRoom (p : Prices) (hv : p.Valid) (a : Input) (L : ℕ)
    (hL : L ≤ p.slots a) :
    (2 * a.n + 1) + (2 * L + 1) + L * a.n * (4 * payloadBits a + 3) ≤ p.outputRoom a := by
  have hcov := hv.output_cover a
  have hP : payloadBits a ≤ stdWidth a := payload_fits_word a
  generalize payloadBits a = P at hP ⊢
  generalize stdWidth a = W at hP hcov ⊢
  generalize p.coordinate.atInput a = H at hcov ⊢
  generalize p.slots a = s at hL hcov ⊢
  generalize p.outputRoom a = O at hcov ⊢
  generalize a.n = n at hcov ⊢
  have e1 : n * (4 * P + 3) + 2 ≤ (n + 2) * (W + H + 64) * 16 := by
    have : n * P ≤ n * W := Nat.mul_le_mul_left n hP
    nlinarith
  have e2 : L * (n * (4 * P + 3) + 2) ≤ s * ((n + 2) * (W + H + 64) * 16) :=
    Nat.mul_le_mul hL e1
  have e3 : 2 * n + 2 ≤ (n + 2) * (W + H + 64) * 16 := by nlinarith
  have e4 : (2 * n + 1) + (2 * L + 1) + L * n * (4 * P + 3) =
      (2 * n + 2) + L * (n * (4 * P + 3) + 2) := by ring
  have e5 : (s + 1) * ((n + 2) * (W + H + 64) * 16) =
      s * ((n + 2) * (W + H + 64) * 16) + (n + 2) * (W + H + 64) * 16 := by ring
  omega

theorem cap_ge (a : Input) : 258 ≤ cap a.n a.S := by unfold cap; omega

theorem write_fits_of_valid (p : Prices) (hv : p.Valid) (a : Input) (j : Journal a.n)
    (h : Layered.Heap) (hj : journalRep p a j h) :
    Write.Fits (p.window a) (p.vectors a) a.n (ordered a j.active) ∧
      (encodeVectorList (ordered a j.active)).length ≤ p.outputRoom a := by
  set vs := ordered a j.active with hvs
  have hL : vs.length ≤ p.slots a := (ordered_length_le a j).trans hj.1
  have hw := ordered_coordinateWords_bound p a j h hj
  have henc : (encodeVectorList vs).length ≤ p.outputRoom a :=
    (encodeVectorList_length_le a vs hw).trans (encode_le_outputRoom p hv a vs.length hL)
  have hlt := p.handle_addresses_lt a
  have hcap := cap_ge a
  have hhi : (p.window a).hi = p.vectors a + 2 + p.slots a * (2 * a.n) := rfl
  have hwidth : payloadBits a ≤ ((p.window a).env 0).width :=
    (payload_fits_word a).trans (by simp [Window.env, Prices.window]; omega)
  refine ⟨⟨⟨?_, hlt.2.2.2.1.le⟩, ?_, ?_, ?_, ?_⟩, henc⟩
  · have hroom : p.outputRoom a + 13 + 258 ≤ p.vectors a := by
      unfold Prices.vectors Prices.indexB Prices.indexA Prices.logBase
      omega
    rcases le_total ((encodeVectorList vs).length + 1) 257 with hm | hm
    · rw [max_eq_right hm]; omega
    · rw [max_eq_left hm]; omega
  · rw [hhi]
    have : vs.length * a.n * 2 ≤ p.slots a * a.n * 2 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right a.n hL)
    have e1 : 2 * (vs.length * a.n) = vs.length * a.n * 2 := Nat.mul_comm _ _
    have e2 : p.slots a * (2 * a.n) = p.slots a * a.n * 2 := by ring
    omega
  · exact p.handle_bits_zero a (z := (a.n : ℤ)) (by simp [Prices.handle])
  · exact Write.addrWidth (p.window a) (hL.trans hlt.2.2.2.2.le)
  · exact fun z hz => (hw z hz).trans hwidth

/-! ## Basic cover -/

/-- The common `(C, k)` envelope of the base. -/
def commonC (base : Main.Obligations) : ℕ := (Enumeration.commonCost base).choose
def commonK (base : Main.Obligations) : ℕ := (Enumeration.commonCost base).choose_spec.choose

theorem common_spec (base : Main.Obligations) : ∀ (a : Input) (ell : ℚ),
    ell ∈ scaleGrid a.B a.valid.1 → ∀ j : Job a, j.reached base.image.reduction a ell →
      j.fits base.image.reduction a (exponentialPolyBound (commonC base) (commonK base) a.n a.S) :=
  (Enumeration.commonCost base).choose_spec.choose_spec

/-- `basicWork` reads only the callback price. -/
def work (callback : Polynomial) (C k : ℕ) (a : Input) : ℕ :=
  Prices.basicWork ⟨layout.coordinate, layout.slotPoly, callback, ⟨0, 0⟩⟩ a
    (exponentialPolyBound C k a.n a.S)

theorem work_exp (callback : Polynomial) (C k : ℕ) :
    Exp Input.n Input.X (work callback C k) := by
  have pos := Input.positive
  have cbp : Poly Input.X (fun a => callback.atInput a) :=
    (Poly.constant (callback.coefficient + 1)).mul (Poly.argument.pow callback.degree)
  have hK : Exp Input.n Input.X (fun a => exponentialPolyBound C k a.n a.S) :=
    ⟨C, k, fun _ => le_rfl⟩
  have h7K : Exp Input.n Input.X (fun a => 7 * exponentialPolyBound C k a.n a.S) :=
    (hK.mulPoly (Poly.constant 7)).mono (fun a => (Nat.mul_comm _ _).le)
  have lin : Poly Input.X (fun a => 4 * a.n + 16) :=
    ((Poly.constant 4).mul PhaseCosts.dim_poly).add pos (Poly.constant 16)
  have hglue : Exp Input.n Input.X (fun a => 2 * packetGlue a.n a.S) :=
    (((Exp.ofPoly PhaseCosts.fee_poly).add pos
      ((PhaseCosts.list_cap_exp.mulPoly lin).mulPoly PhaseCosts.fee_poly)).mulPoly
        (Poly.constant 2)).mono (fun a => le_of_eq (by unfold packetGlue; ring))
  have hW : Exp Input.n Input.X (fun a => (1 + Wcap a.n a.S) * (3 * callback.atInput a)) :=
    ((Exp.ofPoly (Poly.constant 1)).add pos PhaseCosts.work_cap_exp).mulPoly
      ((Poly.constant 3).mul cbp)
  have hE : Exp Input.n Input.X (fun _ => 7 * (enterOps + leaveOps)) :=
    Exp.ofPoly (Poly.constant _)
  have inner := ((((h7K.add pos hglue).add pos hW).add pos hE).add pos (Exp.ofPoly cbp))
  have outer := (Exp.ofPoly cbp).add pos
    ((inner.mulPoly scaleCount_poly).mono (fun a => (Nat.mul_comm (scaleCountBound a.n a.S) _).le))
  exact outer.mono (fun a => le_rfl)

theorem exists_basic (callback : Polynomial) (C k : ℕ) :
    ∃ q : Polynomial, ∀ a : Input, work callback C k a ≤ 3 ^ a.n * q.atInput a := by
  obtain ⟨D, e, hD⟩ := work_exp callback C k
  refine ⟨⟨D, e⟩, fun a => (hD a).trans ?_⟩
  rw [Polynomial.atInput]
  calc
    D * 3 ^ a.n * a.X ^ e = 3 ^ a.n * (D * a.X ^ e) := by
      rw [Nat.mul_comm D, Nat.mul_assoc]
    _ ≤ 3 ^ a.n * ((D + 1) * a.X ^ e) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- The basic price for a callback (noncomputable; never enters program text). -/
def basicFor (base : Main.Obligations) (callback : Polynomial) : Polynomial :=
  (exists_basic callback (commonC base) (commonK base)).choose

theorem basicFor_spec (base : Main.Obligations) (callback : Polynomial) (a : Input) :
    work callback (commonC base) (commonK base) a ≤ 3 ^ a.n * (basicFor base callback).atInput a :=
  (exists_basic callback (commonC base) (commonK base)).choose_spec a

/-! ## The export -/

theorem bounds (base : Main.Obligations) (callback : Polynomial) :
    ResourceBounds (layout.prices callback (basicFor base callback)) base where
  valid := layout_valid callback (basicFor base callback)
  coord_bits a x hx hw i :=
    (coord_bits_le_stdWidth a x hx hw i).trans (stdWidth_le_coordinate a)
  write_fits a j h hj :=
    write_fits_of_valid _ (layout_valid callback (basicFor base callback)) a j h hj
  basic_cover := ⟨commonC base, commonK base, fun a =>
    ⟨fun ell hell j hj => common_spec base a ell hell j hj, basicFor_spec base callback a⟩⟩

/-- The resources lane export. -/
def resourcesExport (base : Main.Obligations) : ResourcesExport base where
  layout := layout
  basicFor := basicFor base
  bounds := bounds base

end LinftySVP.Layered.Enumeration.Resources
