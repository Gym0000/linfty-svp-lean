import LinftySVP.Layered.Enumeration.Impl.Radix.Journal

namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (bank ctl Input)
open Main.Impl.Kit

theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

scoped macro "ram_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
      evalBlock, safeBlock, safeOp, writesIn, Named.Op.lower, bankAddr,
      Op.instruction, Op.eval, Op.writeAddress, operands, memoryAddresses, Finsupp.update_apply,
      List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, Int.toNat_natCast,
      Finset.mem_union, Finset.mem_Ico, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      eq_self, true_or, or_true, true_and, and_true, ite_true, ite_false, Int.add_zero,
      not_false_eq_true, implies_true,
      *] <;>
  (repeat' apply And.intro) <;>
  first | assumption | trivial | (intro d h; cases h) | omega | skip)

scoped macro "ram_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
      evalBlock, safeBlock, safeOp, writesIn, Named.Op.lower, bankAddr,
      Op.instruction, Op.eval, Op.writeAddress, operands, memoryAddresses, Finsupp.update_apply,
      List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, Int.toNat_natCast,
      Finset.mem_union, Finset.mem_Ico, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      eq_self, true_or, or_true, true_and, and_true, ite_true, ite_false, Int.add_zero,
      not_false_eq_true, implies_true, $args,*])

scoped macro "ram_step" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (ram_simp [$args,*]; repeat' apply And.intro;
   all_goals first | (intro d hh; cases hh) | omega | exact rfl | assumption | skip))

theorem bank_in_window (p : Prices) (a : Input) :
    Finset.range 257 ⊆ Finset.range (p.window a).hi := by
  have hi := window_low p a
  intro i; simp only [Finset.mem_range]; omega

structure DescriptorBank (p : Prices) (a : Input) (m : Memory) : Prop where
  two : m 4 = 2
  zero : m 5 = 0
  one : m 6 = 1
  three : m 7 = 3
  four : m 8 = 4
  pad : m 9 = 64
  dimension : m 10 = a.n
  height : m 11 = p.coordinate.atInput a
  log : m 12 = p.logBase a
  slots : m 13 = p.slots a
  vectors : m 14 = p.vectors a

structure JournalBank (p : Prices) (a : Input) (j : Journal a.n) (m : Memory) : Prop where
  descriptor : DescriptorBank p a m
  rows : m 15 = rowsBase p a
  first : m 21 = j.first
  live : m 22 = liveCount j
  vectorWords : m 23 = ((2*a.n : ℕ) : ℤ)
  stride : m 24 = ((3*a.n : ℕ) : ℤ)

theorem DescriptorBank.keep {p : Prices} {a : Input} {m u : Memory}
    (d : DescriptorBank p a m) (f : ∀ i, 4 ≤ i → i ≤ 14 → u i = m i) :
    DescriptorBank p a u := by
  obtain ⟨h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := d
  constructor <;> rw [f _ (by decide) (by decide)] <;> assumption

theorem JournalBank.keep {p : Prices} {a : Input} {j : Journal a.n} {m u : Memory}
    (d : JournalBank p a j m)
    (f : ∀ i, (4 ≤ i ∧ i ≤ 15) ∨ (21 ≤ i ∧ i ≤ 24) → u i = m i) :
    JournalBank p a j u := by
  obtain ⟨d,h15,h21,h22,h23,h24⟩ := d
  exact ⟨d.keep (fun i hlo hi => f i (Or.inl ⟨hlo,by omega⟩)),
    (f 15 (by decide)).trans h15, (f 21 (by decide)).trans h21,
    (f 22 (by decide)).trans h22, (f 23 (by decide)).trans h23,
    (f 24 (by decide)).trans h24⟩

set_option linter.unusedSimpArgs false

theorem descriptor_path {p : Prices} {a : Input} {m : Memory} (d : Descriptor p a m) :
    let u := evalBlock descriptorOps m
    Steps (p.window a) (block descriptorOps) m u 16 ∧
    SameOutside (Finset.range 25) m u ∧ DescriptorBank p a u := by
  have hi := window_low p a
  have width (z : ℤ) (hz : z ∈ p.handle a) := p.handle_bits_zero a hz
  have wn := width a.n (by simp [Prices.handle])
  have wh := width (p.coordinate.atInput a) (by simp [Prices.handle])
  have wl := width (p.logBase a) (by simp [Prices.handle])
  have ws := width (p.slots a) (by simp [Prices.handle])
  have wv := width (p.vectors a) (by simp [Prices.handle])
  have at259 : (259 : ℤ).toNat = 259 := rfl
  have at261 : (261 : ℤ).toNat = 261 := rfl
  have at262 : (262 : ℤ).toNat = 262 := rfl
  have at263 : (263 : ℤ).toNat = 263 := rfl
  have at264 : (264 : ℤ).toNat = 264 := rfl
  obtain ⟨hn,hH,hl,hs,hv⟩ := d
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := descriptorOps) ?_,?_⟩
  · have valid {w : Main.Window} (bound : 264 < w.hi)
        (nWord : bits (a.n : ℤ) ≤ (w.env 0).width)
        (heightWord : bits (p.coordinate.atInput a : ℤ) ≤ (w.env 0).width)
        (logWord : bits (p.logBase a : ℤ) ≤ (w.env 0).width)
        (slotsWord : bits (p.slots a : ℤ) ≤ (w.env 0).width)
        (vectorsWord : bits (p.vectors a : ℤ) ≤ (w.env 0).width) :
        safeBlock w descriptorOps m := by
      have lit (i : ℕ) (h : i ≤ 264) : bits (i : ℤ) ≤ (w.env 0).width := Write.addrWidth w (h.trans bound.le)
      ram_simp [descriptorOps,nWord,heightWord,logWord,slotsWord,vectorsWord,
        at259,at261,at262,at263,at264,hn,hH,hl,hs,hv]
      repeat' apply And.intro
      all_goals first | (intro d hh; cases hh) | (apply lit; decide) | omega
    exact valid hi wn wh wl ws wv
  · unfold descriptorOps; ram_eval
  · constructor <;> unfold descriptorOps <;> ram_eval

theorem journal_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (d : DescriptorBank p a m) (lg : LogData p a j m) :
    let u := evalBlock journalOps m
    Steps (p.window a) (block journalOps) m u 7 ∧
    SameOutside (Finset.range 25) m u ∧ JournalBank p a j u := by
  have low := log_low p a; have hi := window_low p a
  have ai := (p.handle_addresses_lt a).2.1
  have bi := log_index p a; unfold rowsBase at bi
  have wlog := Write.addrWidth (p.window a) (show p.logBase a ≤ (p.window a).hi by omega)
  have wusedAddr := Write.addrWidth (p.window a) (show p.logBase a+1 ≤ (p.window a).hi by omega)
  have wfirst := slots_width p a (lg.first_lt.le.trans lg.room)
  have wused := slots_width p a lg.room
  have wn := p.handle_bits_zero a (z := a.n) (by simp [Prices.handle])
  have w1 := literal_width p a (i := 1) (by decide); have w2 := literal_width p a (i := 2) (by decide)
  have w3 := literal_width p a (i := 3) (by decide); have w4 := literal_width p a (i := 4) (by decide)
  have add1 : (p.logBase a : ℤ) + 1 = (p.logBase a+1 : ℕ) := (Int.natCast_add _ 1).symm
  have addr1 : ((p.logBase a : ℤ) + 1).toNat = p.logBase a+1 := (congrArg Int.toNat add1).trans (Int.toNat_natCast _)
  have wa : bits ((p.logBase a : ℤ)+1) ≤ ((p.window a).env 0).width := by rw [add1]; exact wusedAddr
  have high : 264 < p.logBase a+1 := low.trans (Nat.lt_succ_self _)
  have no15 : p.logBase a ≠ 15 := (Nat.lt_of_le_of_lt (by decide : 15 ≤ 264) low).ne'
  have no22 : p.logBase a+1 ≠ 22 := (Nat.lt_of_le_of_lt (by decide : 22 ≤ 264) high).ne'
  have no21 : p.logBase a+1 ≠ 21 := (Nat.lt_of_le_of_lt (by decide : 21 ≤ 264) high).ne'
  have no15' : p.logBase a+1 ≠ 15 := (Nat.lt_of_le_of_lt (by decide : 15 ≤ 264) high).ne'
  have dec : (j.rows.length : ℤ)-(j.first : ℤ) = (liveCount j : ℤ) := (Int.ofNat_sub lg.first_lt.le).symm
  have rd4 := d.two; have rd6 := d.one; have rd7 := d.three
  have rd8 := d.four; have rd10 := d.dimension; have rd12 := d.log
  have fst := lg.first; have used := lg.used
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := journalOps) ?_,?_⟩
  · generalize hW : p.window a = w at *
    ram_step [journalOps,addr1,no15,no22,no21,no15',rd4,rd6,rd7,rd8,rd10,rd12,fst,used,
      wlog,wfirst,wused,wn,wa,w1,w2,w3,w4]
  · unfold journalOps; ram_eval
  · refine ⟨d.keep (fun i il ih => ?_),?_,?_,?_,?_,?_⟩
    · have ne15 : i ≠ 15 := by omega
      have ne21 : i ≠ 21 := by omega
      have ne22 : i ≠ 22 := by omega
      have ne23 : i ≠ 23 := by omega
      have ne24 : i ≠ 24 := by omega
      unfold journalOps; ram_eval
    all_goals ram_simp [journalOps,rowsBase,addr1,no15,no22,no21,no15',rd4,rd6,rd7,rd8,rd10,rd12,fst,used,dec]
    all_goals exact rfl

end LinftySVP.Layered.Enumeration.Impl.Radix
