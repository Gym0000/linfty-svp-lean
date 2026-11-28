import LinftySVP.Layered.Enumeration.Impl.Dispatch.LayoutPowers

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Merge

set_option linter.unusedSimpArgs false

private def valueTrace (p : Prices) (a : Input) : List Words.Instruction :=
  let H := p.coordinate.atInput a
  let slots := p.slots a
  let cap' := cap a.n a.S
  let out := p.outputRoom a
  let base := p.logBase a
  let A := p.indexA a
  let B := p.indexB a
  let slot := p.slotPoly.atInput a
  let slab := (a.n+2)*(2*H+64)
  let rows := slots*(3*a.n)
  [.mul 49 49 48 (a.X^p.coordinate.degree) (p.coordinate.coefficient+1),
    .mul 52 52 51 (a.X^p.slotPoly.degree) (p.slotPoly.coefficient+1),
    .mul 52 52 53 slot (3^a.n), .add 52 52 14 (slot*3^a.n) 2,
    .add 54 52 13 slots 1, .add 55 40 14 a.n 2, .mul 56 49 14 H 2, .lit 57 64,
    .add 56 56 57 (H*2) 64, .mul 55 55 56 (a.n+2) (2*H+64), .lit 58 16,
    .mul 55 55 58 slab 16, .mul 55 54 55 (slots+1) (slab*16), .add 55 2 55 cap' out,
    .mul 54 40 15 a.n 3, .mul 54 52 54 slots (3*a.n), .add 54 55 54 base rows,
    .lit 58 4, .add 54 54 58 (base+rows) 4, .mul 56 52 14 slots 2,
    .add 54 54 57 A 64, .add 54 54 56 (A+64) (2*slots),
    .add 57 54 57 B 64, .add 57 57 56 (B+64) (2*slots), .lit 58 12,
    .add 57 57 58 (B+64+2*slots) 12]

private theorem value_bounds (p : Prices) (a : Input) :
    let hi := (p.window a).hi
    let H := p.coordinate.atInput a
    let slots := p.slots a
    let slab := (a.n+2)*(2*H+64)
    let rows := slots*(3*a.n)
    let A := p.indexA a
    let B := p.indexB a
    (slots+1 ≤ hi) ∧ (a.n+2 ≤ hi) ∧ (2*H+64 ≤ hi) ∧
      (slab ≤ hi) ∧ (slab*16 ≤ hi) ∧ (3*a.n ≤ hi) ∧
      (p.logBase a+rows ≤ hi) ∧ (A+64 ≤ hi) ∧ (2*slots ≤ hi) ∧
      (B+64+2*slots ≤ hi) := by
  have pos := room_pos p a
  have b := layout_bounds p a
  have df := p.handle_addresses_lt a
  let H := p.coordinate.atInput a
  let slots := p.slots a
  let slab := (a.n+2)*(2*H+64)
  let rows := slots*(3*a.n)
  have he : 2*H+64 ≤ slab := Nat.le_mul_of_pos_left _ (by omega)
  have hn : a.n+2 ≤ slab := Nat.le_mul_of_pos_right _ (by omega)
  have h16 : slab ≤ slab*16 := Nat.le_mul_of_pos_right _ (by decide)
  have h16' : slab*16 ≤ p.outputRoom a := Nat.le_mul_of_pos_left _ (by omega)
  have p16 : 0 < slab*16 := Nat.mul_pos (lt_of_lt_of_le (by omega : 0 < a.n+2) hn) (by decide)
  have hs : slots+1 ≤ p.outputRoom a := Nat.le_mul_of_pos_right _ p16
  have hr : 3*a.n ≤ rows := Nat.le_mul_of_pos_left _ pos.2.2
  have beforeA : p.logBase a+rows ≤ p.indexA a := by unfold rows slots Prices.indexA; omega
  have beforeB : p.indexA a+64 ≤ p.indexB a := by unfold Prices.indexB; omega
  have twice : 2*slots ≤ p.indexB a := by unfold slots Prices.indexB; omega
  have last : p.indexB a+64+2*slots ≤ p.vectors a := by unfold slots Prices.vectors; omega
  exact ⟨hs.trans b.2.2.2.1,hn.trans (h16.trans (h16'.trans b.2.2.2.1)),
    he.trans (h16.trans (h16'.trans b.2.2.2.1)),h16.trans (h16'.trans b.2.2.2.1),
    h16'.trans b.2.2.2.1,hr.trans ((Nat.le_add_left _ _).trans (beforeA.trans df.2.1.le)),
    beforeA.trans df.2.1.le,beforeB.trans df.2.2.1.le,twice.trans df.2.2.1.le,
    last.trans df.2.2.2.1.le⟩

structure DescriptorRegs (p : Prices) (a : Input) (m : Memory) : Prop where
  dimension : m 40 = a.n
  size : m 80 = a.S
  coord : m 49 = p.coordinate.atInput a
  base : m 55 = p.logBase a
  slots : m 52 = p.slots a
  vectors : m 57 = p.vectors a

private theorem trace_values (p : Prices) (a : Input) {m : Memory}
    (t : PowerResult p a m) (top : m 2 = cap a.n a.S) :
    Words.valid (p.window a) layoutScratch (valueTrace p a) m := by
  let W := p.window a
  have bb := layout_bounds p a
  have bank : 256 < W.hi := bb.2.1
  have HH : p.coordinate.atInput a ≤ W.hi := bb.2.2.1.trans bb.2.2.2.1
  have Slt := p.handle_addresses_lt a
  have PP : p.slotPoly.atInput a ≤ W.hi := bb.2.2.2.2.1.trans Slt.2.2.2.2.le
  have p3 : 3^a.n ≤ W.hi := bb.2.2.2.2.2.trans Slt.2.2.2.2.le
  have cp : a.X^p.coordinate.degree ≤ W.hi :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans HH
  have cL : p.coordinate.coefficient+1 ≤ W.hi :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos a.positive)).trans HH
  have sp : a.X^p.slotPoly.degree ≤ W.hi :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans PP
  have sL : p.slotPoly.coefficient+1 ≤ W.hi :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos a.positive)).trans PP
  obtain ⟨hs,h2,hH,slab,slab16,hs3,hr,hA,hss,hB⟩ := value_bounds p a
  have eH : a.X^p.coordinate.degree*(p.coordinate.coefficient+1) = p.coordinate.atInput a :=
    Nat.mul_comm ..
  have eP : a.X^p.slotPoly.degree*(p.slotPoly.coefficient+1) = p.slotPoly.atInput a :=
    Nat.mul_comm ..
  have eS : p.slotPoly.atInput a*3^a.n+2 = p.slots a := by
    unfold Prices.slots
    rw [Nat.mul_comm (p.slotPoly.atInput a),Nat.add_comm]
  have eO : (p.slots a+1)*((a.n+2)*(2*p.coordinate.atInput a+64)*16) = p.outputRoom a := rfl
  have eA : p.logBase a+p.slots a*(3*a.n)+4 = p.indexA a := by unfold Prices.indexA; omega
  have sr : p.slotPoly.atInput a*3^a.n ≤ W.hi := by rw [Nat.mul_comm]; exact (Nat.le_add_left ..).trans Slt.2.2.2.2.le
  have n3 : a.n*3 = 3*a.n := Nat.mul_comm ..
  have H2 : p.coordinate.atInput a*2 = 2*p.coordinate.atInput a := Nat.mul_comm ..
  have S2 : p.slots a*2 = 2*p.slots a := Nat.mul_comm ..
  simp only [valueTrace,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
    Words.Instruction.value,Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,layoutScratch,
    Finset.mem_Ico,Nat.reduceEqDiff,ite_false,ite_true,eH,eP,eS,eO,eA,n3,H2,S2,
    t.coord,t.slots,t.exponential,t.args.cc,t.args.sc,t.args.scan.one,t.args.scan.two,
    t.args.scan.three,t.args.scan.dimension,top,Nat.cast_inj]
  have hIA : p.indexA a ≤ (p.window a).hi := Slt.2.1.le
  have hIB : p.indexB a ≤ (p.window a).hi := Slt.2.2.1.le
  have hSlots : p.slots a ≤ (p.window a).hi := Slt.2.2.2.2.le
  have hOut : p.outputRoom a ≤ (p.window a).hi := bb.2.2.2.1
  have hHw : p.coordinate.atInput a ≤ (p.window a).hi := HH
  have partH : 2*p.coordinate.atInput a ≤ (p.window a).hi := Nat.le_trans (Nat.le_add_right ..) hH
  have c64 : 64 ≤ (p.window a).hi := Nat.le_trans (by decide) bank.le
  have lb : p.logBase a = cap a.n a.S + p.outputRoom a := rfl
  have ib : p.indexB a = p.indexA a+64+2*p.slots a := rfl
  have hrows : p.slots a*(3*a.n) ≤ (p.window a).hi := (Nat.le_add_left ..).trans hr
  have hIB64 : p.indexB a+64 ≤ (p.window a).hi := (Nat.le_add_right ..).trans hB
  have c1 : 1 ≤ (p.window a).hi := Nat.le_trans (by decide) bank.le
  have c2 : 2 ≤ (p.window a).hi := Nat.le_trans (by decide) bank.le
  have c3 : 3 ≤ (p.window a).hi := Nat.le_trans (by decide) bank.le
  have c4 : 4 ≤ (p.window a).hi := Nat.le_trans (by decide) bank.le
  have c12 : 12 ≤ (p.window a).hi := Nat.le_trans (by decide) bank.le
  have c16 : 16 ≤ (p.window a).hi := Nat.le_trans (by decide) bank.le
  have nw : a.n ≤ (p.window a).hi := (show a.n ≤ a.X by change a.n ≤ a.n+a.S+1; omega).trans bb.1
  have cw : cap a.n a.S ≤ (p.window a).hi := (Image.windowBounds p a).1
  simp only [hs,h2,hH,slab,slab16,hs3,hr,hA,hss,hB,Slt.1.le,hIA,hIB,hSlots,hOut,hHw,partH,
    c64,cp,cL,sp,sL,sr,p3,cw,nw,c1,c2,c3,c4,c12,c16,← lb,← ib,hrows,hIB64,
    and_true,true_and,eq_self]
  have cb : p.coordinate.coefficient < (p.window a).hi := cL
  have sb : p.slotPoly.coefficient < (p.window a).hi := sL
  norm_num
  exact ⟨⟨cp,cb⟩,⟨sp,sb⟩,⟨PP,p3⟩,sr⟩

theorem layout_values (p : Prices) (a : Input) {m : Memory}
    (t : PowerResult p a m) (top : m 2 = cap a.n a.S) :
    let u := evalBlock layoutValues m
    Steps (p.window a) (block layoutValues) m u 26 ∧
      SameOutside layoutScratch m u ∧ DescriptorRegs p a u := by
  obtain ⟨safe,writes,eval⟩ := Words.trace (layout_bounds p a).2.1 (trace_values p a t top)
  change evalBlock layoutValues m = _ at eval
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_⟩
  rw [eval]
  have eqH : a.X^p.coordinate.degree*(p.coordinate.coefficient+1) = p.coordinate.atInput a :=
    Nat.mul_comm ..
  have eqS : p.slotPoly.atInput a*3^a.n+2 = p.slots a := by
    unfold Prices.slots
    rw [Nat.mul_comm (p.slotPoly.atInput a),Nat.add_comm]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [valueTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,
      eqH,eqS,t.args.scan.dimension,t.args.scan.size,Prices.vectors] <;> rfl

end LinftySVP.Layered.Enumeration.Impl.Dispatch
