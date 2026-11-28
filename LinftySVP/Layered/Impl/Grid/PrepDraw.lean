import LinftySVP.Layered.Impl.Grid.Bounds
import LinftySVP.Layered.Impl.Grid.Initial

/-! From the physical row-major coefficient array to the same-call sampler
precondition. This deterministic prefix costs at most one window unit on
all exits, including draws that eventually time out. -/
namespace LinftySVP.Layered.Main.Impl.Grid.PrepDraw
open Algorithm Structured Model Kit

def reset : Ops := [Machine.move 5 178,Machine.move 68 174]
def code : Text := .seq Period.code (.seq (block reset) (.seq SampleRange.code (block Sampler.setup)))
def writes : Finset ℕ := Period.writes ∪ ({5,68} ∪ (SampleRange.writes ∪ Sampler.writes))

theorem charged_mono {w b c t m u k} (path : Gamma.Charge.Steps w b t m u k) (le : b ≤ c) :
    Gamma.Charge.Steps w c t m u k := by
  intro s hs
  obtain ⟨z,mem,pc,live,run⟩ := path s hs
  refine ⟨z,mem,pc,live,?_⟩
  intro prog active place L bound
  obtain ⟨path,prefixB,paid⟩ := run prog active place L bound
  have price : Gamma.Charge.unit w b L ≤ Gamma.Charge.unit w c L :=
    Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.succ_le_succ le) 2) _
  exact ⟨path,prefixB,paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k price) _)⟩

def setupFuel (n T : ℕ) := (12*Bounds.budget n T+10)*(n*n)+5+2+
  (5*n+5*Bounds.budget n T+11)+20

private theorem fuel_le (a : Input) :
    setupFuel a.n (payloadBits a) ≤ 1000*(Gamma.Preparation.scale a)^2 := by
  let X := Gamma.Preparation.scale a
  have major : 100*(a.n+2)^10 ≤ payloadBits a := by
    have p := (Nat.pow_le_pow_left (show a.n+2 ≤ a.n+a.S+2 by omega) 10).trans
      (Nat.pow_le_pow_right (show 0 < a.n+a.S+2 by omega) (by decide : 10 ≤ 256))
    have h := Nat.mul_le_mul (by decide : 100 ≤ 10^20) p
    unfold payloadBits; omega
  have small (n T : ℕ) : setupFuel n T ≤ 1000*((100*(n+2)^10)*(T+1)) := by
    unfold setupFuel Bounds.budget; ring_nf; omega
  apply (small ..).trans
  apply Nat.mul_le_mul_left
  rw [pow_two]
  exact Nat.mul_le_mul (major.trans (by unfold Gamma.Preparation.scale; omega)) (by unfold Gamma.Preparation.scale; omega)

theorem paid (a : Input) {w : Window} (hw : stdWidth a ≤ w.width) (L : ℕ) :
    Gamma.Charge.unit w (Gamma.Preparation.width a) L * setupFuel a.n (payloadBits a) ≤ w.unit L :=
  Gamma.Billing.body_fee a hw (fuel_le a) L

structure Entry (a : Input) (d : GridData a.n) (f : IntegerForm d) (p : ℕ) (m : Memory) : Prop where
  base : m 150=p
  count : m 151=(flat f.coeff).length
  denominator : m 153=f.divisor
  dim : m 178=a.n
  tries : m 174=attempts a.n a.S
  zero175 : m 175=0
  one : m 9=1
  zero : m 10=0
  source : Layout.Read m p (flat f.coeff)

private theorem reset_run {w : Window} {b n R : ℕ} {m : Memory} (room : 256 < w.hi)
    (dim : m 178=n) (tries : m 174=R) (zero : m 175=0)
    (nw : n.size ≤ (w.env 0).width) (rw' : R.size ≤ (w.env 0).width) :
    let z := evalBlock reset m
    Gamma.Charge.Steps w b (block reset) m z 2 ∧ SameOutside {5,68} m z ∧ z 5=n ∧ z 68=R := by
  have addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
  have nW : addressBits n ≤ (w.env 0).width := nw
  have rW : addressBits R ≤ (w.env 0).width := rw'
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_,evalBlock_frame ?_,?_,?_⟩
  all_goals simp [reset,Machine.move,safeBlock,safeOp,Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,
    writesIn,evalBlock,Named.Op.lower,addr,Op.instruction,Op.writeAddress,Op.eval,Finsupp.update_apply,
    operands,memoryAddresses,dim,tries,zero,nW,rW,show bits (0:ℤ)=0 from rfl] <;> omega

theorem prepared (a : Input) (d : GridData a.n) (nz : d.gamma.basis.det ≠ 0)
    (bounds : Bounds.Inputs d (payloadBits a)) (w : Window) (hw : stdWidth a ≤ w.width)
    (p : ℕ) (m : Memory) (above : 256 < p) (cap : p+a.n*a.n ≤ w.hi)
    (entry : Entry a d (Gram.form d a.valid.1 nz) p m) :
    let f := Gram.form d a.valid.1 nz
    let c := Sampler.config ((period d)^a.n) (attempts a.n a.S) (pow_pos f.radix_pos _)
    ∃ u k, Gamma.Charge.Steps w (Gamma.Preparation.width a) code m u k ∧
      k ≤ setupFuel a.n (payloadBits a) ∧ SameOutside writes m u ∧
      (Leaf.Draw.port c).pre () (Heap.slice Sampler.footprint u) ∧ u 6=(period d:ℤ) := by
  let f := Gram.form d a.valid.1 nz
  let B := Bounds.budget a.n (payloadBits a)
  let W := Gamma.Preparation.width a
  have len : (flat f.coeff).length=a.n*a.n := by
    simp [flat,List.length_flatten,List.map_ofFn,Function.comp_def]
  obtain ⟨dw,coeff,rank⟩ := Bounds.data_fits a.valid.1 nz bounds
  have enough : B ≤ W := by
    have sq := Bounds.budget_fits a
    exact sq.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  have fit := Gamma.Preparation.width_fits a hw
  have nw : a.n.size ≤ B := by
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by (unfold B Bounds.budget; ring_nf; omega))
  have two : 2 ≤ B := by unfold B Bounds.budget; ring_nf; omega
  have radix : (period d).size ≤ B := by
    rw [period_eq f]; exact (Nat.size_le_size (Nat.div_le_self ..)).trans dw
  have tw : (attempts a.n a.S).size ≤ (w.env 0).width := by
    have b := Implementation.ClosureThreshold.attempts_value a.n a.S
    have c := (Gamma.Preparation.scalar_bounds a).2.2.1
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((b.trans (by omega)).trans fit)
  have room : 256 < w.hi := by omega
  obtain ⟨v,i,period,pi,fp,rad⟩ := Period.radix (n := a.n) (w := w) (p := p) (m := m) (B := B) (d := d)
    f above (by (rw [len]; exact cap)) dw (enough.trans fit) coeff
    entry.base entry.count entry.denominator entry.one entry.zero entry.source
  obtain ⟨init,fr,dim,tries⟩ := reset_run (b := B) room ((fp 178 (by decide)).trans entry.dim)
    ((fp 174 (by decide)).trans entry.tries) ((fp 175 (by decide)).trans entry.zero175)
    (nw.trans (enough.trans fit)) tw
  have one := (fr 9 (by decide)).trans ((fp 9 (by decide)).trans entry.one)
  have zero := (fr 10 (by decide)).trans ((fp 10 (by decide)).trans entry.zero)
  have sample := SampleRange.run a.n (Model.period d) B f.radix_pos room two (enough.trans fit) nw radix rank
    dim ((fr 6 (by decide)).trans rad) one zero
  obtain ⟨t,range,fk,modulus,kVal⟩ := sample
  obtain ⟨setup,fs,pre⟩ := Sampler.setup_run (B := B) (pow_pos f.radix_pos a.n) room ((fk 10 (by decide)).trans zero)
    modulus kVal ((fk 68 (by decide)).trans tries) (rank.trans (enough.trans fit)) tw
  have clog : Nat.clog 2 ((Model.period d)^a.n) ≤ B :=
    (Nat.clog_le_of_le_pow (Nat.lt_size_self _).le).trans rank
  refine ⟨_,_,charged_mono (period.seq (init.seq (range.seq setup))) enough,?_,
    (fp.mono Finset.subset_union_left).trans ((fr.mono (by decide)).trans
      ((fk.mono (by decide)).trans (fs.mono (by decide)))),pre,?_⟩
  · rw [len] at pi; change _ ≤ (12*B+10)*(a.n*a.n)+5+2+(5*a.n+5*B+11)+20; omega
  · exact (fs 6 (by decide)).trans ((fk 6 (by decide)).trans ((fr 6 (by decide)).trans rad))

end LinftySVP.Layered.Main.Impl.Grid.PrepDraw
