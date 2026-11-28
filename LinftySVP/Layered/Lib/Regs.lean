import LinftySVP.Layered.Lib.Arrays

/-! Register footprints, updates, and register-level primitive rules. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors.Resources

theorem regs_transfer {V : Type} (bank : Named.Allocation V) (base : ℕ)
    (holes : Finset ℕ) (v : V → ℤ) : AllowsTransfer (RegsExcept bank base holes v) (bank.limit base) := by
  rintro h ⟨⟨w,rfl⟩, read⟩
  refine ⟨⟨w (bank.limit base), by simp [Heap.slice]⟩, ⟨Function.update w (bank.limit base) 1, ?_⟩, ?_⟩
  · funext a
    by_cases ha : a = bank.limit base <;> simp [Heap.slice,ha]
  · intro r hr
    simpa only [Function.update_of_ne (bank.address_ne_limit base r)] using read r hr

theorem transfer_frame {P F : HProp} {ctl : ℕ} (tr : AllowsTransfer P ctl) :
    AllowsTransfer (P ∗ F) ctl := by
  rintro h ⟨l,f,hl,hf,hd,rfl⟩
  obtain ⟨⟨v,hv⟩,write⟩ := tr l hl
  refine ⟨⟨v,by simp [hv]⟩, _, _, write, hf, ?_, funext fun a => ?_⟩
  · intro a
    by_cases ha : a = ctl
    · subst a
      exact Or.inr ((hd ctl).resolve_left (by simp [hv]))
    · simpa [Function.update_of_ne ha] using hd a
  · by_cases ha : a = ctl <;> simp [ha]

theorem cast_bits_le {n top : ℕ} (h : n ≤ top) : bits (n : ℤ) ≤ addressBits top :=
  Nat.size_le_size h

theorem address_bound (top L : ℕ) : top ≤ 2 ^ addressBits (max top L) :=
  (le_max_left top L).trans (Nat.size_le.mp (le_refl (addressBits (max top L)))).le

theorem fairBit_le_price {d A W : ℕ} (cap : d < 2^A) : 1 + addressBits d ≤ price A W := by
  have bound : addressBits d ≤ A := Nat.size_le.mpr cap
  unfold price
  omega

theorem nonneg_bits_le {z : ℤ} {cap : ℕ} (lo : 0 ≤ z) (hi : z ≤ cap) :
    bits z ≤ addressBits cap := by
  apply Nat.size_le_size
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_of_nonneg lo]
  exact hi

/-- A guard in a named register uses the bank's control cell and the same word envelope. -/
theorem branch_price_reg {V : Type} (bank : Named.Allocation V) (base : ℕ) (r : V) (L : ℕ)
    {P : HProp} {e : Envelope} (ctl : ∀ h, P h → bank.limit base < e.cells)
    (word : ∀ h, P h → ∃ z, h (bank.address base r) = some z ∧ bits z ≤ e.width)
    (one : 1 ≤ e.width) :
    BranchPrice P (bank.limit base) (bank.address base r) L (addressBits (max e.cells L)) e.width e := by
  have reg := (bank.address_bounds base r).2
  refine ⟨reg.ne', ?_, one, word, ?_, one⟩
  · intro h hh
    rw [max_eq_left reg.le]
    exact (max_le_max le_rfl (ctl h hh).le).trans_lt
      (by rw [max_comm L e.cells]; exact Nat.size_le.mp le_rfl)
  · intro h hh
    simpa only [max_eq_left reg.le] using ctl h hh

theorem regs_extract {V : Type} (bank : Named.Allocation V) (base : ℕ) (holes : Finset ℕ)
    (v : V → ℤ) (d : V) (owned : bank.address base d ∉ holes) :
    RegsExcept bank base holes v =
      (bank.address base d ↦ₕ v d) ∗ RegsExcept bank base (insert (bank.address base d) holes) v := by
  let a := bank.address base d
  let original := insert (bank.limit base) (bank.cells base \ holes)
  let rest := insert (bank.limit base) (bank.cells base \ insert a holes)
  have split : {a} ∪ rest = original := by
    ext x
    have ha : a ∈ bank.cells base := bank.address_mem base d
    simp only [original,rest,Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,Finset.mem_sdiff]
    by_cases hx : x = a <;> grind
  have apart : Disjoint {a} rest := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    have hx' : x = a := Finset.mem_singleton.mp hx
    subst x
    simp [rest,a,bank.address_ne_limit base d] at hr
  funext h
  apply propext
  constructor
  · rintro ⟨⟨w,rfl⟩, read⟩
    change (_ ∗ _) (Heap.slice original w)
    rw [← split]
    apply slice_sep apart
    · have hw : w a = v d := by simpa [original,Heap.slice,a,bank.address_mem,owned] using read d owned
      change Heap.slice {a} w = Heap.slice {a} (fun _ => v d)
      funext x
      by_cases hx : x = a <;> simp [Heap.slice,hx,hw]
    · refine ⟨⟨w,rfl⟩,?_⟩
      intro r hr
      have hr' : bank.address base r ∉ holes := fun hh => hr (Finset.mem_insert_of_mem hh)
      have inRest : bank.address base r ∈ rest :=
        Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨bank.address_mem base r,hr⟩)
      change Heap.slice rest w (bank.address base r) = some (v r)
      simpa [original,Heap.slice,inRest,bank.address_mem,hr'] using read r hr'
  · rintro ⟨l,f,(hl : l = _),⟨⟨w,hf⟩,read⟩,hd,rfl⟩
    refine ⟨⟨fun x => if x = a then v d else w x, ?_⟩,?_⟩
    · change _ = Heap.slice original _
      change l = Heap.slice {a} (fun _ => v d) at hl
      change f = Heap.slice rest w at hf
      rw [← split,hl,hf]
      funext x
      by_cases hx : x = a <;> simp [Heap.slice,hx]
    · intro r hr
      by_cases hr' : r = d
      · subst r
        simp [hl,Heap.slice]
      · have addr : bank.address base r ≠ a := fun he => hr' (bank.address_injective base he)
        have keep : bank.address base r ∉ insert a holes := by simp [addr,hr]
        simpa [hl,Heap.slice,hr'] using read r keep

theorem regs_update_hidden {V : Type} [DecidableEq V] (bank : Named.Allocation V)
    (base : ℕ) (holes : Finset ℕ) (v : V → ℤ) (d : V) (z : ℤ) (hidden : bank.address base d ∈ holes) :
    RegsExcept bank base holes (Function.update v d z) = RegsExcept bank base holes v := by
  funext h
  have keep (r : V) (hr : bank.address base r ∉ holes) : r ≠ d := by
    rintro rfl
    exact hr hidden
  exact propext ⟨fun ⟨hs,read⟩ => ⟨hs,fun r hr => by simpa [keep r hr] using read r hr⟩,
    fun ⟨hs,read⟩ => ⟨hs,fun r hr => by simpa [keep r hr] using read r hr⟩⟩

theorem regs_extract_written {V : Type} [DecidableEq V] (bank : Named.Allocation V)
    (base : ℕ) (holes : Finset ℕ) (v : V → ℤ) (d : V) (z : ℤ)
    (owned : bank.address base d ∉ holes) :
    RegsExcept bank base holes (Function.update v d z) =
      (bank.address base d ↦ₕ z) ∗ RegsExcept bank base (insert (bank.address base d) holes) v := by
  rw [regs_extract bank base holes (Function.update v d z) d owned, Function.update_self,
    regs_update_hidden bank base _ v d z (Finset.mem_insert_self ..)]

theorem regs_read {V : Type} {bank : Named.Allocation V} {base : ℕ} {holes : Finset ℕ}
    {v : V → ℤ} {m : Memory} (h : holds (RegsExcept bank base holes v) m)
    (r : V) (owned : bank.address base r ∉ holes) : m (bank.address base r) = v r :=
  holds_read h (fun _ hr => hr.2 r owned)

theorem regs_write {V : Type} [DecidableEq V] {bank : Named.Allocation V} {base : ℕ}
    {holes : Finset ℕ} {v : V → ℤ} {m : Memory} {F : HProp}
    (h : holds (RegsExcept bank base holes v ∗ F) m) (d : V)
    (owned : bank.address base d ∉ holes) (z : ℤ) :
    holds (RegsExcept bank base holes (Function.update v d z) ∗ F)
      (m.update (bank.address base d) z) := by
  rw [regs_extract bank base holes v d owned, sep_assoc] at h
  rw [regs_extract_written bank base holes v d z owned, sep_assoc]
  exact write_point h z

private theorem const_cell (ctl d A L : ℕ) (old z : ℤ) (e : Envelope)
    (cells : d < e.cells) (addr : e.cells ≤ 2^A) (width : bits z ≤ e.width) :
    Triple (Returning.atom ctl (.const d z)) (d ↦ₕ old) (d ↦ₕ z) (price A e.width) L e := by
  let m : Memory := Finsupp.single d old
  have fits : FitsPrice A e.width m (.const d z) := by
    simpa [FitsPrice,pricedAddresses,memoryAddresses,operands] using And.intro (cells.trans_le addr) width
  apply (Triple.atom ctl L (.const d z) m e ⟨cells,width⟩ fits.2).consequence
  · intro h hh
    change h = Heap.slice {d} m
    rw [show h = Heap.slice {d} (fun _ => old) from hh]
    funext a
    by_cases ha : a = d <;> simp [Heap.slice,ha,m]
  · rintro h ⟨_, hh⟩
    change h = Heap.slice {d} (m.update d z) at hh
    change h = Heap.slice {d} (fun _ => z)
    rw [hh]
    funext a
    by_cases ha : a = d <;> simp [Heap.slice,ha]
  · exact cost_le_price fits

theorem const_reg {V : Type} [DecidableEq V] (bank : Named.Allocation V)
    (base A L : ℕ) (holes : Finset ℕ) (v : V → ℤ) (d : V) (z : ℤ) (e : Envelope)
    (owned : bank.address base d ∉ holes) (cells : bank.limit base ≤ e.cells)
    (addr : e.cells ≤ 2^A) (width : bits z ≤ e.width) :
    Triple (Returning.atom (bank.limit base) (.const (bank.address base d) z))
      (RegsExcept bank base holes v) (RegsExcept bank base holes (Function.update v d z)) (price A e.width) L e := by
  rw [regs_extract bank base holes v d owned, regs_extract_written bank base holes v d z owned]
  exact (const_cell _ _ A L _ _ e ((bank.address_bounds base d).2.trans_le cells) addr width).frame _

/-- Load a word justified by a separate heap assertion using the actual pointer register. -/
theorem load_reg_at {V : Type} [DecidableEq V] (bank : Named.Allocation V) (base A L : ℕ)
    (holes : Finset ℕ) (v : V → ℤ) (d ptr : V) (p : ℕ) (z : ℤ) (e : Envelope)
    {P : HProp} (hd : bank.address base d ∉ holes) (hp : bank.address base ptr ∉ holes)
    (pointer : v ptr = (p : ℤ)) (cells : bank.limit base ≤ e.cells) (data : p < e.cells)
    (addr : e.cells ≤ 2^A) (pw : bits (p : ℤ) ≤ e.width)
    (word : ∀ m, holds P m → m p = z ∧ bits z ≤ e.width) :
    Triple (Returning.atom (bank.limit base) (.load (bank.address base d) (bank.address base ptr)))
      (RegsExcept bank base holes v ∗ P)
      (RegsExcept bank base holes (Function.update v d z) ∗ P) (price A e.width) L e := by
  have readPtr m (h : holds (RegsExcept bank base holes v ∗ P) m) :
      m (bank.address base ptr) = (p : ℤ) := (regs_read (holds_left h) ptr hp).trans pointer
  have bound (r : V) := (bank.address_bounds base r).2.trans_le cells
  apply atom_rule
  · intro m h
    simp only [Op.instruction, WordRAM.Compiler.InstructionBounds, readPtr m h, Int.toNat_natCast]
    exact ⟨bound d, bound ptr, data, pw⟩
  · intro m h
    obtain ⟨readWord, width⟩ := word m (holds_right h)
    apply cost_le_price
    simp only [Op.instruction, FitsPrice, pricedAddresses, memoryAddresses, operands, readPtr m h,
      Int.toNat_natCast, readWord, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨(bound d).trans_le addr, (bound ptr).trans_le addr, data.trans_le addr⟩, pw, width⟩
  · intro m F h _
    have input := holds_left h
    simp only [Op.eval, readPtr m input, Int.toNat_natCast, (word m (holds_right input)).1]
    rw [sep_assoc] at h ⊢
    exact regs_write h d hd z

/-- Store through a named pointer register while preserving the entire register footprint. -/
theorem store_reg_at {V : Type} (bank : Named.Allocation V) (base A L : ℕ)
    (holes : Finset ℕ) (v : V → ℤ) (ptr src : V) (p : ℕ) (e : Envelope)
    {P Q : HProp} (hp : bank.address base ptr ∉ holes) (hs : bank.address base src ∉ holes)
    (pointer : v ptr = (p : ℤ)) (cells : bank.limit base ≤ e.cells) (data : p < e.cells)
    (addr : e.cells ≤ 2^A) (pw : bits (p : ℤ) ≤ e.width) (width : bits (v src) ≤ e.width)
    (write : ∀ m F, holds (P ∗ F) m → holds (Q ∗ F) (m.update p (v src))) :
    Triple (Returning.atom (bank.limit base) (.store (bank.address base ptr) (bank.address base src)))
      (RegsExcept bank base holes v ∗ P) (RegsExcept bank base holes v ∗ Q) (price A e.width) L e := by
  have readPtr m (h : holds (RegsExcept bank base holes v ∗ P) m) :
      m (bank.address base ptr) = (p : ℤ) := (regs_read (holds_left h) ptr hp).trans pointer
  have bound (r : V) := (bank.address_bounds base r).2.trans_le cells
  apply atom_rule
  · intro m h
    simp only [Op.instruction, WordRAM.Compiler.InstructionBounds, readPtr m h, Int.toNat_natCast]
    exact ⟨bound ptr, bound src, data, pw⟩
  · intro m h
    apply cost_le_price
    simp only [Op.instruction, FitsPrice, pricedAddresses, memoryAddresses, operands, readPtr m h,
      Int.toNat_natCast, regs_read (holds_left h) src hs, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨⟨(bound ptr).trans_le addr, (bound src).trans_le addr, data.trans_le addr⟩, pw, width⟩
  · intro m F h _
    have input := holds_left h
    simp only [Op.eval, readPtr m input, Int.toNat_natCast, regs_read (holds_left input) src hs]
    rw [sep_comm (RegsExcept bank base holes v) P, sep_assoc] at h
    rw [sep_comm (RegsExcept bank base holes v) Q, sep_assoc]
    exact write m _ h

theorem slice_regs {V : Type} {bank : Named.Allocation V} {base : ℕ} {holes : Finset ℕ}
    {v : V → ℤ} {m : Memory}
    (hv : ∀ r, bank.address base r ∉ holes → m (bank.address base r) = v r) :
    RegsExcept bank base holes v (Heap.slice (insert (bank.limit base) (bank.cells base \ holes)) m) := by
  refine ⟨⟨m,rfl⟩,fun r hr => ?_⟩
  simp [Heap.slice,bank.address_mem,hr,hv r hr]

end LinftySVP.Layered
