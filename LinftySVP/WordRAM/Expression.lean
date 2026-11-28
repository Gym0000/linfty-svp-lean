import LinftySVP.WordRAM.Trace

/-! # Fixed multiword expression bodies

Expressions are finite source syntax. Variables denote runtime magnitude
descriptors; only literals and the source expression shape enter generated
instruction text. A private descriptor stack preserves left operands while
right operands reuse the common arithmetic bank.
-/

noncomputable section

namespace LinftySVP.WordRAM.Multiword

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile Block

inductive Expr where
  | input (index : ℕ)
  | literal (value : ℕ)
  | binary (op : Operation) (left right : Expr)
  deriving DecidableEq

namespace Expr

def eval (env : ℕ → ℕ) : Expr → ℕ
  | .input i => env i
  | .literal n => n
  | .binary op a b => op.eval (a.eval env) (b.eval env)

def height : Expr → ℕ
  | .input _ | .literal _ => 0
  | .binary _ a b => max a.height (b.height + 1) + 1

def nodes : Expr → ℕ
  | .input _ | .literal _ => 1
  | .binary _ a b => a.nodes + b.nodes + 1

def code (sourceBase : ℕ) : Expr → ℕ → Block
  | .input i, _ => assign 2 (sourceBase + i)
  | .literal n, _ => FasterSVP.GDD26.WordRAM.LibWordSize.Compile.literal 2 n
  | .binary op a b, depth =>
      a.code sourceBase depth ⋙ assign (100 + depth) 2 ⋙
        b.code sourceBase (depth + 1) ⋙ assign 1 2 ⋙ assign 0 (100 + depth) ⋙ op.block

/-- A bound on every intermediate expression value. It is a source-level
width condition; consumers never prove a physical carry/borrow invariant. -/
def Width (env : ℕ → ℕ) (L : ℕ) : Expr → Prop
  | .input i => (env i).bits.length ≤ L
  | .literal n => n.bits.length ≤ L
  | .binary op a b => a.Width env L ∧ b.Width env L ∧
      (op.eval (a.eval env) (b.eval env)).bits.length ≤ L

theorem Width.result {env : ℕ → ℕ} {L : ℕ} {e : Expr} (h : e.Width env L) :
    (e.eval env).bits.length ≤ L := by cases e <;> exact (by first | exact h | exact h.2.2)

end Expr

/-- The environment is a descriptor table. Its entries point to existing digit
arrays. Reads of those entries are runtime operations in `Expr.code`. -/
def Environment (sourceBase : ℕ) (env : ℕ → ℕ) (frontier : ℕ) (m : Memory) : Prop :=
  ∀ i, ∃ p, m (ar (ptr (sourceBase + i))) = p ∧
    m (ar (len (sourceBase + i))) = (env i).bits.length ∧
    DigitsAt 1 (env i).bits p m ∧ p + (env i).bits.length ≤ frontier

def expressionWrites (depth maxDepth start finish : ℕ) : Finset ℕ :=
  (Finset.range 345).image ar ∪
    (Finset.Ico (400 + 2 * depth) (400 + 2 * maxDepth)).image ar ∪
    (Finset.Ico start finish).image (laneAddr 1)

theorem expressionWrites_low (depth maxDepth start finish j : ℕ) (hj : j < 345) :
    ar j ∈ expressionWrites depth maxDepth start finish :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))

theorem expressionWrites_temp (depth maxDepth start finish j : ℕ)
    (hj : 400 + 2 * depth ≤ j ∧ j < 400 + 2 * maxDepth) :
    ar j ∈ expressionWrites depth maxDepth start finish :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr hj, rfl⟩))

theorem expressionWrites_digit (depth maxDepth start finish j : ℕ)
    (hj : start ≤ j ∧ j < finish) : laneAddr 1 j ∈ expressionWrites depth maxDepth start finish :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr hj, rfl⟩)

theorem expressionWrites_mono {d D f F d' D' f' F' : ℕ}
    (hd : d' ≤ d) (hD : D ≤ D') (hf : f' ≤ f) (hF : F ≤ F') :
    expressionWrites d D f F ⊆ expressionWrites d' D' f' F' := by
  intro a ha
  simp only [expressionWrites, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico] at ha
  rcases ha with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact expressionWrites_low _ _ _ _ _ hj
  · exact expressionWrites_temp _ _ _ _ _ (by omega)
  · exact expressionWrites_digit _ _ _ _ _ (by omega)

private theorem expressionWrites_off_ar {d D f F j : ℕ}
    (hj : 345 ≤ j ∧ (j < 400 + 2 * d ∨ 400 + 2 * D ≤ j)) : ar j ∉ expressionWrites d D f F := by
  simp only [expressionWrites, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico, not_or]
  refine ⟨⟨?_, ?_⟩, fun ⟨k, _, he⟩ => ar_ne_lane _ 1 _ (by decide) he.symm⟩
  · rintro ⟨k, hk, he⟩; have := (ar_eq_ar _ _).mp he; omega
  · rintro ⟨k, hk, he⟩; have := (ar_eq_ar _ _).mp he; omega

theorem expressionWrites_off_high {d D f F j : ℕ} (hj : 400 + 2 * D ≤ j) :
    ar j ∉ expressionWrites d D f F := expressionWrites_off_ar ⟨by omega, Or.inr hj⟩

theorem expressionWrites_off_saved {d D f F j : ℕ}
    (hj : 345 ≤ j ∧ j < 400 + 2 * d) : ar j ∉ expressionWrites d D f F :=
  expressionWrites_off_ar ⟨hj.1, Or.inl hj.2⟩

theorem expressionWrites_off_below {d D f F j : ℕ} (hj : j < f) :
    laneAddr 1 j ∉ expressionWrites d D f F := by
  simp only [expressionWrites, Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or]
  refine ⟨⟨fun ⟨k, _, he⟩ => ar_ne_lane k 1 j (by decide) he,
    fun ⟨k, _, he⟩ => ar_ne_lane k 1 j (by decide) he⟩, ?_⟩
  rintro ⟨k, hk, he⟩; dsimp [laneAddr] at he; omega

theorem Environment.frame {S env f m out d D F f' : _} (h : Environment S env f m)
    (hs : 100 + D ≤ S) (hf : f ≤ f')
    (hout : Outside (expressionWrites d D f F) m out) : Environment S env f' out := fun i => by
  obtain ⟨p, hp, hn, hd, hspan⟩ := h i
  exact ⟨p, (hout _ (expressionWrites_off_high (by dsimp [ptr]; omega))).trans hp,
    (hout _ (expressionWrites_off_high (by dsimp [len]; omega))).trans hn,
    fun j hj => (hout _ (expressionWrites_off_below (by omega))).trans (hd j hj), hspan.trans hf⟩

theorem literalFrame_expression {d D f F n : ℕ} (hf : f + n ≤ F) :
    literalFrame 2 f n ⊆ expressionWrites d D f F := by
  intro a ha
  simp only [literalFrame, literalWrites, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image] at ha
  rcases ha with ((rfl | rfl) | ⟨i, hi, rfl⟩) | (rfl | rfl)
  all_goals first
  | exact expressionWrites_low _ _ _ _ _ (by norm_num [ptr, len]; try omega)
  | exact expressionWrites_digit _ _ _ _ _ (by have := Finset.mem_Ico.mp hi; omega)

theorem longFrame_expression {d D f F n : ℕ} (hf : f + longAllocation n ≤ F) :
    longFrame f n ⊆ expressionWrites d D f F := by
  refine Finset.union_subset (Finset.union_subset (literalFrame_expression hf) ?_) ?_
  · intro a ha; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact expressionWrites_low _ _ _ _ _ (by have := Finset.mem_Icc.mp hj; omega)
  · intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> exact expressionWrites_low _ _ _ _ _ (by decide)

theorem expressionWrites_off_one (d D f F : ℕ) : oneReg ∉ expressionWrites d D f F := by
  simp only [expressionWrites, Finset.mem_union, Finset.mem_image, not_or]
  exact ⟨⟨fun ⟨j, _, he⟩ => one_ne_ar j he.symm, fun ⟨j, _, he⟩ => one_ne_ar j he.symm⟩,
    fun ⟨j, _, he⟩ => by dsimp [oneReg, laneAddr] at he; omega⟩

theorem assign_trace_frame (w capacity p q dst src : ℕ) (C : Program)
    (hc : CallCodeAt C p ((assign dst src).code p q)) (m : Memory) (W : Finset ℕ)
    (hp : ar (ptr dst) ∈ W) (hn : ar (len dst) ∈ W)
    (hcap : ar (len dst) < capacity) (hm : usedCells m ≤ capacity) (ho : m oneReg = 1) :
    let out := (m.update (ar (ptr dst)) (m (ar (ptr src)))).update
      (ar (len dst)) (m (ar (len src)))
    Trace w C capacity W p m 4 q out ∧
      out (ar (ptr dst)) = m (ar (ptr src)) ∧
      out (ar (len dst)) = m (ar (len src)) :=
  ⟨assign_trace w p q capacity dst src C hc W m hp hn (by dsimp [ar, ptr, len, laneAddr] at hcap ⊢; omega) hcap hm ho,
    by simp [Finsupp.update_apply, ar_eq_ar, ptr, len], by simp⟩

theorem assign_preserves (m : Memory) (dst src r : ℕ)
    (hr : r ≠ ptr dst ∧ r ≠ len dst) :
    ((m.update (ar (ptr dst)) (m (ar (ptr src)))).update
      (ar (len dst)) (m (ar (len src)))) (ar r) = m (ar r) := by
  simp [Finsupp.update_apply, ar_eq_ar, hr.1, hr.2]

private theorem assign_preserves_lane (m : Memory) (dst src k : ℕ) :
    ((m.update (ar (ptr dst)) (m (ar (ptr src)))).update
      (ar (len dst)) (m (ar (len src)))) (laneAddr 1 k) = m (laneAddr 1 k) := by
  simp [Finsupp.update_apply, Ne.symm (ar_ne_lane _ 1 _ (by decide))]

def Expr.allowance (L : ℕ) : ℕ := allocation (2 * L + 1)
def Expr.timeAllowance (L : ℕ) : ℕ := work (2 * L + 1) + 32

private theorem allowance_mono (a b : ℕ) (h : a ≤ b) : allocation a ≤ allocation b := by
  dsimp [allocation, longAllocation]; nlinarith [Nat.mul_le_mul h h]

private theorem work_mono (a b : ℕ) (h : a ≤ b) : work a ≤ work b :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)) _

theorem expression_trace (e : Expr) (env : ℕ → ℕ) (L S D : ℕ)
    (hwidth : e.Width env L) (hsource : 100 + D ≤ S) :
    ∀ (d w capacity f p q : ℕ) (C : Program) (m : Memory),
      d + e.height ≤ D →
      CallCodeAt C p ((e.code S d).code p q) →
      Environment S env f m → m (ar 112) = f → m (ar 137) = 2 → m oneReg = 1 →
      usedCells m ≤ capacity → ar (401 + 2 * D) < capacity →
      3 * (f + e.nodes * Expr.allowance L) ≤ capacity → capacity < 2 ^ w →
      ∃ steps out result,
        steps ≤ e.nodes * Expr.timeAllowance L ∧
        Trace w C capacity (expressionWrites d D f (f + e.nodes * Expr.allowance L))
          p m steps q out ∧
        out (ar (ptr 2)) = result ∧ out (ar (len 2)) = (e.eval env).bits.length ∧
        DigitsAt 1 (e.eval env).bits result out ∧ result + (e.eval env).bits.length ≤ out (ar 112) ∧
        f ≤ out (ar 112) ∧ out (ar 112) ≤ f + e.nodes * Expr.allowance L ∧
        out (ar 137) = 2 ∧ out oneReg = 1 ∧ Environment S env (out (ar 112)) out := by
  induction e with
  | input i =>
    intro d w capacity f p q C m hdepth hc henv hf htwo ho hm hbank harena hw
    obtain ⟨vp, hp, hn, hd, hvp⟩ := henv i
    obtain ⟨tr, hout, hlen⟩ := assign_trace_frame w capacity p q 2 (S + i) C hc m
      (expressionWrites d D f (f + Expr.allowance L))
      (expressionWrites_low _ _ _ _ _ (by decide)) (expressionWrites_low _ _ _ _ _ (by decide))
      (by dsimp [ar, len, laneAddr] at hbank ⊢; omega) hm ho
    have hfront : ((m.update (ar (ptr 2)) (m (ar (ptr (S + i))))).update
        (ar (len 2)) (m (ar (len (S + i))))) (ar 112) = f :=
      (assign_preserves m 2 (S + i) 112 (by decide)).trans hf
    refine ⟨4, _, vp, by dsimp [Expr.nodes, Expr.timeAllowance]; omega,
      by simpa only [Expr.nodes, Nat.one_mul] using tr, hout.trans hp, hlen.trans hn,
      fun j hj => (assign_preserves_lane ..).trans (hd j hj),
      hfront.symm ▸ hvp, hfront.symm ▸ le_rfl, by rw [hfront]; omega,
      (assign_preserves m 2 (S + i) 137 (by decide)).trans htwo,
      (tr.outside oneReg (expressionWrites_off_one _ _ _ _)).trans ho,
      henv.frame hsource (by rw [hfront]) tr.outside⟩
  | literal value =>
    intro d w capacity f p q C m hdepth hc henv hf htwo ho hm hbank harena hw
    dsimp [Expr.Width] at hwidth
    have hlen : value.bits.length ≤ Expr.allowance L := by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (2 * L + 1)
      dsimp [Expr.allowance, allocation, longAllocation]; omega
    have har : 3 * (f + Expr.allowance L) ≤ capacity := by simpa [Expr.nodes] using harena
    obtain ⟨out, tr, hp, hn, houtf, hd⟩ := literal_trace w p q capacity 2 f value C hc m
      (by decide) hf ho (by omega) hm (by dsimp [ar, laneAddr] at hbank ⊢; omega) (by omega)
    have tr' := tr.weaken (literalFrame_expression (d := d) (D := D) (by omega : f + value.bits.length ≤ f + Expr.allowance L))
    refine ⟨6 * value.bits.length + 5, out, f, ?_, by simpa [Expr.nodes] using tr', hp, hn, hd,
      by simp only [Expr.eval, houtf]; omega, by rw [houtf]; omega,
      by simpa only [Expr.nodes, Nat.one_mul, houtf] using Nat.add_le_add_left hlen f,
      (tr.outside _ (literalFrame_off_register 2 f _ 137 (by decide))).trans htwo,
      (tr.outside oneReg (literalFrame_off_one 2 f value.bits.length)).trans ho,
      henv.frame hsource (by rw [houtf]; omega) tr'.outside⟩
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (2 * L + 1)
    dsimp [Expr.nodes, Expr.timeAllowance, work]; omega
  | binary op a b iha ihb =>
    intro d w capacity f p q C m hdepth hc henv hf htwo ho hm hbank harena hw
    let A := Expr.allowance L
    let endAll := f + (a.nodes + b.nodes + 1) * A
    let W := expressionWrites d D f endAll
    have hendAll : endAll = f + a.nodes * Expr.allowance L + b.nodes * Expr.allowance L + Expr.allowance L := by
      dsimp [endAll, A]; ring
    dsimp [Expr.height] at hdepth
    obtain ⟨na, ma, va, hna, tra, hap, han, had, haspan, halo, hahi, ha2, hao, haenv⟩ :=
      iha hwidth.1 d w capacity f p _ C m (by omega) (Block.codeAt_left hc) henv hf htwo ho hm hbank
        (by have : 3 * endAll ≤ capacity := harena; omega) hw
    have htail := Block.codeAt_right (a := a.code S d) hc
    let saveSlot := 100 + d
    let Ws := expressionWrites d D (ma (ar 112)) endAll
    obtain ⟨trs, hsp, hsn⟩ := assign_trace_frame w capacity _ _ saveSlot 2 C
      (Block.codeAt_left htail) ma Ws
      (expressionWrites_temp _ _ _ _ _ (by dsimp [ptr, saveSlot]; omega))
      (expressionWrites_temp _ _ _ _ _ (by dsimp [len, saveSlot]; omega))
      (by dsimp [ar, len, saveSlot, laneAddr] at hbank ⊢; omega) (tra.bound hm) hao
    let ms := (ma.update (ar (ptr saveSlot)) (ma (ar (ptr 2)))).update (ar (len saveSlot)) (ma (ar (len 2)))
    have hsF : ms (ar 112) = ma (ar 112) := assign_preserves ma saveSlot 2 112 (by dsimp [ptr, len, saveSlot]; omega)
    have hs2 : ms (ar 137) = 2 := (assign_preserves ma saveSlot 2 137 (by dsimp [ptr, len, saveSlot]; omega)).trans ha2
    have hso : ms oneReg = 1 := (trs.outside oneReg (expressionWrites_off_one _ _ _ _)).trans hao
    have hsEnv : Environment S env (ms (ar 112)) ms := haenv.frame hsource (by rw [hsF]) trs.outside
    have htail2 := Block.codeAt_right (a := assign saveSlot 2) htail
    obtain ⟨nb, mb, vb, hnb, trb, hbp, hbn, hbd, hbspan, hblo, hbhi, hb2, hbo, hbenv⟩ :=
      ihb hwidth.2.1 (d + 1) w capacity (ms (ar 112)) _ _ C ms (by omega)
        (Block.codeAt_left htail2) hsEnv rfl hs2 hso (trs.bound (tra.bound hm)) hbank
        (by rw [hsF]; have : 3 * endAll ≤ capacity := harena; omega) hw
    have hsavedP : mb (ar (ptr saveSlot)) = va :=
      (trb.outside _ (expressionWrites_off_saved (by dsimp [ptr, saveSlot]; omega))).trans (hsp.trans hap)
    have hsavedN : mb (ar (len saveSlot)) = (a.eval env).bits.length :=
      (trb.outside _ (expressionWrites_off_saved (by dsimp [len, saveSlot]; omega))).trans (hsn.trans han)
    have htail3 := Block.codeAt_right (a := b.code S (d + 1)) htail2
    have hlowCap (slot : ℕ) (h : slot ≤ 2) : ar (len slot) < capacity := by
      dsimp [ar, len, laneAddr] at hbank ⊢; omega
    obtain ⟨trr, hrp, hrn⟩ := assign_trace_frame w capacity _ _ 1 2 C (Block.codeAt_left htail3) mb W
      (expressionWrites_low _ _ _ _ _ (by decide)) (expressionWrites_low _ _ _ _ _ (by decide))
      (hlowCap 1 (by decide)) (trb.bound (trs.bound (tra.bound hm))) hbo
    let mr := (mb.update (ar (ptr 1)) (mb (ar (ptr 2)))).update (ar (len 1)) (mb (ar (len 2)))
    have hro : mr oneReg = 1 := (trr.outside oneReg (expressionWrites_off_one _ _ _ _)).trans hbo
    have htail4 := Block.codeAt_right (a := assign 1 2) htail3
    obtain ⟨trl, hlp, hln⟩ := assign_trace_frame w capacity _ _ 0 saveSlot C (Block.codeAt_left htail4) mr W
      (expressionWrites_low _ _ _ _ _ (by decide)) (expressionWrites_low _ _ _ _ _ (by decide))
      (hlowCap 0 (by decide)) (trr.bound (trb.bound (trs.bound (tra.bound hm)))) hro
    let ml := (mr.update (ar (ptr 0)) (mr (ar (ptr saveSlot)))).update (ar (len 0)) (mr (ar (len saveSlot)))
    have hlf : ml (ar 112) = mb (ar 112) :=
      (assign_preserves mr 0 saveSlot 112 (by decide)).trans (assign_preserves mb 1 2 112 (by decide))
    have hlocal : (a.eval env).bits.length + (b.eval env).bits.length + 1 ≤ 2 * L + 1 := by
      have := hwidth.1.result; have := hwidth.2.1.result; omega
    have halloc : allocation ((a.eval env).bits.length + (b.eval env).bits.length + 1) ≤ Expr.allowance L :=
      allowance_mono _ _ hlocal
    rw [hsF] at hblo hbhi
    have hmlHi : ml (ar 112) + allocation ((a.eval env).bits.length + (b.eval env).bits.length + 1) ≤ endAll := by
      rw [hlf]; omega
    have hi : Inputs w capacity (ml (ar 112)) (a.eval env).bits (b.eval env).bits ml :=
      ⟨by simp [normalizeDigits_eq_bits, bitsToNat_bits], by simp [normalizeDigits_eq_bits, bitsToNat_bits],
        ⟨va, by rw [hlp, assign_preserves mb 1 2 (ptr saveSlot) (by dsimp [ptr, len, saveSlot]; omega), hsavedP],
          by rw [hln, assign_preserves mb 1 2 (len saveSlot) (by dsimp [ptr, len, saveSlot]; omega), hsavedN],
          fun j hj => by
            rw [assign_preserves_lane, assign_preserves_lane,
              trb.outside _ (expressionWrites_off_below (by rw [hsF]; omega)), assign_preserves_lane]
            exact had j hj,
          by rw [hlf]; omega⟩,
        ⟨vb, by rw [assign_preserves mr 0 saveSlot (ptr 1) (by decide), hrp, hbp],
          by rw [assign_preserves mr 0 saveSlot (len 1) (by decide), hrn, hbn],
          fun j hj => by rw [assign_preserves_lane, assign_preserves_lane]; exact hbd j hj,
          by rw [hlf]; exact hbspan⟩,
        rfl, (assign_preserves mr 0 saveSlot 137 (by decide)).trans
          ((assign_preserves mb 1 2 137 (by decide)).trans hb2),
        (trl.outside oneReg (expressionWrites_off_one _ _ _ _)).trans hro,
        trl.bound (trr.bound (trb.bound (trs.bound (tra.bound hm)))),
        by dsimp [ar, laneAddr] at hbank ⊢; omega, by have : 3 * endAll ≤ capacity := harena; omega, hw⟩
    obtain ⟨nc, out, result, hnc, trc, hcp, hcn, hcd, hcspan, hclo, hchi, _⟩ :=
      operation_trace op w capacity (ml (ar 112)) _ q C (Block.codeAt_right htail4)
        (a.eval env).bits (b.eval env).bits ml hi
    have trAll := (((((tra.weaken (expressionWrites_mono le_rfl le_rfl le_rfl (by omega))).trans
      (trs.weaken (expressionWrites_mono le_rfl le_rfl halo le_rfl))).trans
      (trb.weaken (expressionWrites_mono (by omega) le_rfl (by rw [hsF]; exact halo) (by rw [hsF]; omega)))).trans
      trr).trans trl).trans
      (trc.weaken ((longFrame_expression hmlHi).trans (expressionWrites_mono le_rfl le_rfl (by rw [hlf]; omega) le_rfl)))
    have htotal : na + 4 + nb + 4 + 4 + nc ≤ (a.nodes + b.nodes + 1) * Expr.timeAllowance L := by
      have := hnc.trans (work_mono _ _ hlocal)
      dsimp only [Expr.timeAllowance] at hna hnb ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
    have hloOut : f ≤ out (ar 112) := by rw [hlf] at hclo; omega
    exact ⟨na + 4 + nb + 4 + 4 + nc, out, result, htotal, trAll, hcp,
      by simpa only [Expr.eval, bitsToNat_bits] using hcn,
      by simpa only [Expr.eval, bitsToNat_bits] using hcd,
      by simpa only [Expr.eval, bitsToNat_bits] using hcspan,
      hloOut, by change out (ar 112) ≤ endAll; exact hchi.trans hmlHi,
      (trc.outside _ (longFrame_off_register (by decide))).trans hi.two,
      (trc.outside oneReg (longFrame_off_one (ml (ar 112)) _)).trans hi.one,
      henv.frame hsource hloOut trAll.outside⟩

end LinftySVP.WordRAM.Multiword
