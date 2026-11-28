import LinftySVP.Layered.Impl.Grid.MatrixCore
import LinftySVP.Layered.Impl.Grid.Sampled

namespace LinftySVP.Layered.Main.Impl.Grid.Stage
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def init : Ops := [Machine.move 150 199,Machine.move 151 179,Machine.move 153 191]
def code : Text := .seq Machine.coefficients (block init)
def fuel (n : ℕ) := (9*n+10)*n+9

def call {r a} (j : Call r a) (w : Window) (hw : sized w a j.levels j.payload) (nz : j.data.gamma.basis.det≠0) :
    Sampled.Call where
  a := a
  d := j.data
  valid := nz
  input := j.width
  w := w
  fit := hw.2
  p := (j.arrays w).coeff
  above := by obtain ⟨b,c,d,e,f,g⟩ := (j.space w hw).1; omega
  room := by obtain ⟨b,c,d,e,f,g⟩ := (j.space w hw).1; omega

structure Ready {r a} (j : Call r a) (w : Window) (hw : sized w a j.levels j.payload)
    (nz : j.data.gamma.basis.det≠0) (m : Memory) : Prop where
  sampling : (call j w hw nz).pre m
  continuation : ∀ u, SameOutside Sampled.Call.writes m u → u 6=(period j.data:ℤ) →
    Success.Entry (a := a) (mode := j.mode) (Gram.form j.data a.valid.1 nz) (j.arrays w) w u

private theorem addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
private theorem start {w : Window} {m : Memory} {B n p D : ℕ}
    (p0 : 256 < p) (cap : p+n*n ≤ w.hi) (kw : D.size ≤ (w.env 0).width)
    (ptr : m 199=p) (dim : m 179=(n*n:ℕ)) (den : m 191=D) (zero : m 175=0) :
    let u := evalBlock init m
    Gamma.Charge.Steps w B (block init) m u 3 ∧ SameOutside {150,151,153} m u ∧
      u 150=p ∧ u 151=(n*n:ℕ) ∧ u 153=D := by
  have pW : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have nW : bits ((n:ℤ)*n) ≤ (w.env 0).width := by rw [← Nat.cast_mul]; exact addressWidth (by omega)
  have dW : addressBits D ≤ (w.env 0).width := kw
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_,evalBlock_frame ?_,?_,?_,?_⟩
  all_goals simp [init,Machine.move,safeBlock,safeOp,writesIn,Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,
    evalBlock,Named.Op.lower,addr,Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,
    Finsupp.update_apply,ptr,dim,den,zero,pW,nW,dW,show bits 0=0 from rfl] <;> omega

theorem run {r a} (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload) (nz : j.data.gamma.basis.det≠0)
    (m : Memory) (c : MatrixCore.Result j w m) :
    ∃ u, Gamma.Charge.Steps w (Gamma.Preparation.width a) code m u (fuel a.n) ∧
      SameOutside (footprint w) m u ∧ Ready j w fit nz u := by
  let f := Gram.form j.data a.valid.1 nz
  let v := j.arrays w
  let b := j.base w
  have endp : w.ptr+j.payload.length+1=b := rfl
  have high := w.above
  have bpos : 257 < b := by omega
  have ⟨room,_⟩ := j.space w fit
  have bv : v.basis=b := rfl
  obtain ⟨lo,bc,cd,df,fs,cap⟩ := room
  change 257 ≤ v.basis at lo; change v.basis+a.n*a.n ≤ v.coeff at bc; change v.coeff+a.n*a.n ≤ v.digits at cd
  change v.digits+a.n ≤ v.floors at df; change v.floors+a.n ≤ v.sums at fs; change v.sums+a.n ≤ w.hi at cap
  have gp : GramRun.gramAddr b a.n=b+a.n*a.n+a.n := rfl
  have op : v.coeff=b+3*(a.n*a.n)+2*a.n := rfl
  let B := Bounds.budget a.n (payloadBits a)
  have sm : B ≤ Gamma.Preparation.width a := (Bounds.budget_fits a).trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))
  have wide := sm.trans (Gamma.Preparation.width_fits a fit.2)
  obtain ⟨z,transpose,fr,read,coeff⟩ := Coefficients.transpose a.valid.1 nz j.width
    (show 256 < GramRun.gramAddr b a.n by omega) (show GramRun.gramAddr b a.n+a.n*a.n ≤ v.coeff by omega)
    (show v.coeff+a.n*a.n+a.n ≤ w.hi by omega) wide c.fields.one c.fields.zero c.fields.dim c.factor c.table c.gram c.coeff
  have low (k : ℕ) (h : k ≤ 199) := fr k (by simp [Transpose.writes,Transpose.regs,show ctl=256 from rfl]; omega)
  have dW := (Bounds.data_fits a.valid.1 nz j.width).1
  obtain ⟨set,ff,ptr,len,den⟩ := start (B := B) (show 256 < v.coeff by omega) (show v.coeff+a.n*a.n ≤ w.hi by omega)
    (dW.trans wide) ((low 199 (by decide)).trans c.coeff) ((low 179 (by decide)).trans c.fields.square)
    ((low 191 (by decide)).trans c.divisor) ((low 175 (by decide)).trans c.fields.zero)
  let t := evalBlock init z
  let D := Transpose.writes v.coeff a.n ∪ {150,151,153}
  have frame : SameOutside D m t := (fr.mono Finset.subset_union_left).trans (ff.mono Finset.subset_union_right)
  have owned : D ⊆ footprint w := by
    intro i hi; simp [D,Transpose.writes,Transpose.regs,footprint,show ctl=256 from rfl] at hi ⊢; omega
  have reg (k : ℕ) (h : 160 ≤ k) (h2 : k ≤ 199) := (ff k (by simp; omega)).trans (low k h2)
  have bank (k : ℕ) (h : k ≤ 10) := (ff k (by simp; omega)).trans (low k (by omega))
  have length : (flat f.coeff).length=a.n*a.n := by simp [flat,List.length_flatten,List.map_ofFn,Function.comp_def]
  have rdy : (call j w fit nz).pre t := by
    refine ⟨ptr,length ▸ len,den,(reg 178 (by decide) (by decide)).trans c.fields.dim,
      (reg 174 (by decide) (by decide)).trans c.fields.attempts,(reg 175 (by decide) (by decide)).trans c.fields.zero,
      (bank 9 (by decide)).trans c.one,(bank 10 (by decide)).trans c.zero,?_⟩
    intro i hi
    change t (v.coeff+i)=_
    exact (ff (v.coeff+i) (by simp; omega)).trans (read i hi)
  refine ⟨t,?_,frame.mono owned,rdy,?_⟩
  · unfold fuel
    rw [show (9*a.n+10)*a.n+9=(9*a.n+10)*a.n+6+3 by omega]
    exact PrepDraw.charged_mono (transpose.seq set) sm
  · intro u draw radix
    have mask : Sampled.Call.writes ⊆ Finset.range 257 := by decide
    have off (i : ℕ) (h : 256 < i) := draw i (fun hit => by have := Finset.mem_range.mp (mask hit); omega)
    have persistent (i : ℕ) (h : 174 ≤ i) (h2 : i ≤ 199) := (draw i (by
      simp [Sampled.Call.writes,PrepDraw.writes,Period.writes,SampleRange.writes,Sampler.writes,Sampler.footprint,
        show ctl=256 from rfl]; omega)).trans (reg i (by omega) h2)
    have heap (i : ℕ) (h : 256 < i) (bound : i < v.coeff) : u i=m i := (off i h).trans (frame i (by
      simp [D,Transpose.writes,Transpose.regs,show ctl=256 from rfl]; omega))
    have loReg (i : ℕ) (h : i∉Sampled.Call.writes) (l : i ≤ 10) := (draw i h).trans (bank i l)
    have old := c.packet
    have data : PacketData w j.payload u :=
      ⟨(loReg 0 (by decide) (by decide)).trans old.base,(loReg 1 (by decide) (by decide)).trans old.brkReg,
        (loReg 2 (by decide) (by decide)).trans old.top,(heap 257 (by decide) (by omega)).trans old.brk,
        old.room,(heap w.ptr (by omega) (by omega)).trans old.head,fun i hi => (heap _ (by omega) (by omega)).trans (old.word i hi)⟩
    refine ⟨⟨data,(persistent 180 (by decide) (by decide)).trans c.fields.modeWord,
      (persistent 182 (by decide) (by decide)).trans c.fields.modulus,(persistent 184 (by decide) (by decide)).trans c.fields.scale,
      (persistent 175 (by decide) (by decide)).trans c.fields.zero,(persistent 176 (by decide) (by decide)).trans c.fields.one,
      (persistent 177 (by decide) (by decide)).trans c.fields.two,(persistent 186 (by decide) (by decide)).trans c.num,
      (persistent 185 (by decide) (by decide)).trans c.den⟩,
      ⟨(persistent 176 (by decide) (by decide)).trans c.fields.one,(persistent 175 (by decide) (by decide)).trans c.fields.zero,
        (persistent 178 (by decide) (by decide)).trans c.fields.dim,(persistent 191 (by decide) (by decide)).trans c.divisor,
        (persistent 193 (by decide) (by decide)).trans c.digits,(persistent 194 (by decide) (by decide)).trans c.floors,
        (persistent 195 (by decide) (by decide)).trans c.sums,(persistent 196 (by decide) (by decide)).trans c.basis,
        (persistent 199 (by decide) (by decide)).trans c.coeff⟩,
      (loReg 9 (by decide) (by decide)).trans c.one,(loReg 10 (by decide) (by decide)).trans c.zero,radix,
      (persistent 188 (by decide) (by decide)).trans c.clear,?_,?_⟩
    · intro i j
      have h := Nat.mul_le_mul_right a.n (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at h; have := j.isLt
      exact (heap (v.basis+i.val*a.n+j.val) (by omega) (by omega)).trans (c.original i j)
    · intro i j
      exact (off (v.coeff+i.val*a.n+j.val) (by omega)).trans ((ff _ (by simp; omega)).trans (coeff i j))

theorem paid (a : Main.Input) {w : Window} (fit : stdWidth a ≤ w.width) (L : ℕ) :
    Gamma.Charge.unit w (Gamma.Preparation.width a) L * fuel a.n ≤ w.unit L := by
  apply Gamma.Billing.body_fee a fit
  have large := Gamma.Preparation.scale_ge a
  have le : a.n ≤ Gamma.Preparation.scale a := by unfold Gamma.Preparation.scale; omega
  have square := Nat.pow_le_pow_left le 2
  have xle := Nat.le_self_pow (by decide : 2≠0) (Gamma.Preparation.scale a)
  unfold fuel; ring_nf at square xle ⊢; omega

end LinftySVP.Layered.Main.Impl.Grid.Stage
