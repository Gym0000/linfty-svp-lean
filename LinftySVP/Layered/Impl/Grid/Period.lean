import LinftySVP.Layered.Impl.Grid.Integer
import LinftySVP.Layered.Impl.Gamma.Charge
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibArithmeticGCD

/-! A period is computed by reading each signed coefficient once. Register 153
holds the fixed common denominator and 152 the running positive gcd. The final
division returns the least common denominator of the inverse entries. -/

namespace LinftySVP.Layered.Main.Impl.Grid.Period
open Algorithm Structured Model Kit
open FasterSVP.GDD26.Lib.Binary (gcdIterations gcdIterations_zero gcdIterations_step gcdIterations_le_size)

def remainder : Ops := [.emod 156 152 154,.add 152 154 10,.add 154 156 10]
def euclid : Text := .whilePos 154 (block remainder)
def read : Ops := [.load 154 150,.emod 154 154 152]
def advance : Ops := [.add 150 150 9,.sub 151 151 9]
def body : Text := .seq (block read) (.seq euclid (block advance))
def scan : Text := .whilePos 151 body
def start : Ops := [.add 152 153 10]
def finish : Ops := [.ediv 6 153 152]
def code : Text := .seq (block start) (.seq scan (block finish))

def scratch : Finset ℕ := {152,154,156,ctl}
def writes : Finset ℕ := {6,150,151,152,154,156,ctl}

private theorem address {w : Window} {i : ℕ} (h : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

private theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
private theorem ctl_eq : ctl = 256 := rfl
local macro "run_block" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,Gamma.Charge.smallBlock,
    Gamma.Charge.arithmeticFits,writesIn,evalBlock,Named.Op.lower,regAddr,Op.instruction,
    Op.writeAddress,Op.eval,Finsupp.update_apply,memoryAddresses,operands,scratch,writes,ctl_eq,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

theorem euclid_run {w : Window} {B : ℕ} (room : 256 < w.hi) (fit : B ≤ (w.env 0).width)
    (a b : ℕ) (m : Memory) (zero : m 10 = 0) (lhs : m 152 = a) (rhs : m 154 = b)
    (aw : a.size ≤ B) (bw : b.size ≤ B) :
    ∃ u, Gamma.Charge.Steps w B euclid m u (6*gcdIterations a b+3) ∧
      SameOutside scratch m u ∧ u 152 = (a.gcd b : ℕ) := by
  induction b using Nat.strong_induction_on generalizing a m with
  | h b ih =>
    have guardW : bits (m 154) ≤ (w.env 0).width := rhs ▸ bw.trans fit
    by_cases h0 : b = 0
    · subst b
      have off : ¬0 < m 154 := by omega
      exact ⟨_,by simpa only [euclid,gcdIterations_zero,Nat.mul_zero,Nat.zero_add] using
          (Gamma.Charge.Steps.whileDone (w := w) (b := B) (body := block remainder) (r := 154) off room guardW),
        (SameOutside.refl scratch m).update (by decide) 1,
        by simp [Finsupp.update_apply,ctl_eq,lhs]⟩
    have lt := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
    have modw := (Nat.size_le_size lt.le).trans bw
    have av : addressBits a ≤ (w.env 0).width := aw.trans fit
    have bv : addressBits b ≤ (w.env 0).width := bw.trans fit
    have am : addressBits a ≤ B := aw
    have bm : addressBits b ≤ B := bw
    have cw : bits ((a:ℤ) % (b:ℤ)) ≤ (w.env 0).width := modw.trans fit
    have cv : addressBits (a%b) ≤ (w.env 0).width := modw.trans fit
    let u := evalBlock remainder m
    have step : Gamma.Charge.Steps w B (block remainder) m u 3 := by
      apply Gamma.Charge.Steps.block <;> unfold remainder <;> run_block
    have fr : SameOutside scratch m u :=
      evalBlock_frame (ops := remainder) (by unfold remainder; run_block)
    let t := u.update ctl 1
    have frame : SameOutside scratch m t := fr.update (by decide) 1
    have next : t 152 = b ∧ t 154 = ((a%b : ℕ) : ℤ) := by unfold t u remainder; run_block
    obtain ⟨v,path,keep,gcd⟩ := ih (a%b) lt b t ((frame 10 (by decide)).trans zero)
      next.1 next.2 bw modw
    have on : 0 < m 154 := by omega
    refine ⟨v,?_,frame.trans keep,?_⟩
    · rw [gcdIterations_step _ _ h0]
      rw [show 6*(gcdIterations b (a%b)+1)+3 = 1+3+2+(6*gcdIterations b (a%b)+3) by omega]
      exact Gamma.Charge.Steps.whileMore (r := 154) on room guardW step path
    · rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm (a%b) b]
      exact gcd

private theorem gcd_remainder (z : ℤ) {g : ℕ} (hg : 0 < g) :
    g.gcd (z % (g : ℤ)).toNat = g.gcd z.natAbs := by
  have hz := Int.emod_nonneg z (show (g : ℤ) ≠ 0 by exact_mod_cast hg.ne')
  have eq : (z % (g : ℤ)).natAbs = (z % (g : ℤ)).toNat := by have := Int.natAbs_of_nonneg hz; omega
  have e := Int.gcd_emod z (g : ℤ)
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, eq] at e
  simpa only [Nat.gcd_comm g] using e

structure Cursor (m : Memory) (p g : ℕ) (xs : List ℤ) : Prop where
  ptr : m 150 = p
  count : m 151 = xs.length
  acc : m 152 = g
  one : m 9 = 1
  zero : m 10 = 0
  source : ∀ i (hi : i < xs.length), m (p+i) = xs[i]

private theorem scan_run {w : Window} {B : ℕ} (fit : B ≤ (w.env 0).width)
    (xs : List ℤ) (p g : ℕ) (m : Memory) (lo : 256 < p) (endp : p+xs.length ≤ w.hi)
    (hg : 0 < g) (gw : g.size ≤ B) (narrow : ∀ x ∈ xs, bits x ≤ B) (c : Cursor m p g xs) :
    ∃ u k, Gamma.Charge.Steps w B scan m u k ∧ k ≤ (12*B+10)*xs.length+3 ∧
      SameOutside writes m u ∧ u 152 = (commonFactor xs g : ℕ) := by
  have room : 256 < w.hi := by omega
  have sub : scratch ⊆ writes := by decide
  induction xs generalizing p g m with
  | nil =>
    have off : m 151 = 0 := c.count
    have zeroW : bits (m 151) ≤ (w.env 0).width := off ▸ Nat.zero_le _
    have quit := Gamma.Charge.Steps.whileDone (w := w) (b := B) (r := 151) (body := body) (by change ¬0 < m 151; omega) room zeroW
    exact ⟨_,3,quit,by simp,(SameOutside.refl writes m).update (by decide) 1,
      by simpa [commonFactor,Finsupp.update_apply,ctl_eq] using c.acc⟩
  | cons x xs ih =>
    have room' : p+(xs.length+1) ≤ w.hi := endp
    have cnt : m 151 = (xs.length : ℤ)+1 := by simpa using c.count
    have val : m p = x := c.source 0 (by simp)
    have pw : addressBits p ≤ (w.env 0).width := address (by omega)
    have nw : bits ((xs.length : ℤ)+1) ≤ (w.env 0).width := by
      rw [← Nat.cast_succ]; exact address (by omega)
    have ow : bits (1 : ℤ) ≤ (w.env 0).width := address (show 1 ≤ w.hi by omega)
    have wG : addressBits g ≤ B := gw
    have wg : addressBits g ≤ (w.env 0).width := gw.trans fit
    have wx := narrow x (by simp)
    have valW := wx.trans fit
    obtain ⟨ptr,cnt',acc,one,zero,stored⟩ := c
    let u := evalBlock read m
    have load : Gamma.Charge.Steps w B (block read) m u 2 := by
      apply Gamma.Charge.Steps.block <;> unfold read <;> run_block
    have rf : SameOutside ({154}:Finset ℕ) m u := evalBlock_frame (ops := read) (by unfold read; run_block)
    let r := (x % (g:ℤ)).toNat
    have rp : (0:ℤ) < g := by exact_mod_cast hg
    have nonneg := Int.emod_nonneg x rp.ne'
    have lt : r < g := by have := Int.emod_lt_of_pos x rp; dsimp [r]; omega
    have rem : u 154 = (r:ℤ) := by unfold u read r; run_block
    obtain ⟨v,reduce,vf,res⟩ := euclid_run room fit g r u
      ((rf 10 (by decide)).trans zero) ((rf 152 (by decide)).trans acc) rem gw
      ((Nat.size_le_size lt.le).trans gw)
    have fr := (rf.mono (by decide : ({154}:Finset ℕ) ⊆ scratch)).trans vf
    have ptr' := (fr 150 (by decide)).trans ptr
    have count' := (fr 151 (by decide)).trans cnt
    have one' := (fr 9 (by decide)).trans one
    let z := evalBlock advance v
    have bump : Gamma.Charge.Steps w B (block advance) v z 2 := by
      apply Gamma.Charge.Steps.block <;> unfold advance <;> run_block
    have zf : SameOutside ({150,151}:Finset ℕ) v z :=
      evalBlock_frame (ops := advance) (by unfold advance; run_block)
    let t := z.update ctl 1
    have frame : SameOutside writes m t := ((fr.mono sub).trans (zf.mono (by decide))).update (by decide) 1
    have geq : g.gcd r = g.gcd x.natAbs := gcd_remainder x hg
    have ta : t 152 = (g.gcd x.natAbs : ℕ) := by unfold t z advance; rw [← geq]; run_block
    have next : Cursor t (p+1) (g.gcd x.natAbs) xs := by
      refine ⟨?_,?_,ta,(frame 9 (by decide)).trans one,(frame 10 (by decide)).trans zero,?_⟩
      · unfold t z advance; push_cast; run_block
      · unfold t z advance; run_block
      · intro i hi
        have was := stored (i+1) (by simpa using hi)
        simpa only [Nat.add_assoc,Nat.add_comm 1 i,List.getElem_cons_succ] using
          (frame (p+(i+1)) (by simp [writes,ctl_eq]; omega)).trans was
    obtain ⟨endState,k,rest,hk,ef,last⟩ := ih (p+1) (g.gcd x.natAbs) t (by omega) (by omega)
      (Nat.gcd_pos_of_pos_left _ hg) ((Nat.size_le_size (Nat.gcd_le_left _ hg)).trans gw)
      (fun a ha => narrow a (by simp [ha])) next
    have on : 0 < m 151 := by omega
    have loop := Gamma.Charge.Steps.whileMore (r := (151 : Fin 256)) on room (cnt ▸ nw)
      (load.seq (reduce.seq bump)) rest
    refine ⟨endState,_,loop,?_,frame.trans ef,last⟩
    have limit := (gcdIterations_le_size g r).trans (Nat.mul_le_mul_left 2 ((Nat.size_le_size lt.le).trans gw))
    simp only [List.length_cons,Nat.mul_succ]
    omega

theorem run {w : Window} {B : ℕ} {p : ℕ} {m : Memory} {xs : List ℤ} {D : ℕ}
    (lo : 256 < p) (endp : p+xs.length ≤ w.hi) (hD : 0 < D) (dw : D.size ≤ B)
    (fit : B ≤ (w.env 0).width) (narrow : ∀ z ∈ xs, bits z ≤ B)
    (ptr : m 150 = p) (count : m 151 = xs.length) (divisor : m 153 = D)
    (one : m 9 = 1) (zero : m 10 = 0) (source : ∀ i (hi : i < xs.length), m (p+i) = xs[i]) :
    ∃ u k, Gamma.Charge.Steps w B code m u k ∧ k ≤ (12*B+10)*xs.length+5 ∧
      SameOutside writes m u ∧ u 6 = ((D / commonFactor xs D : ℕ) : ℤ) := by
  have room : 256 < w.hi := by omega
  have wb : addressBits D ≤ B := dw
  have wd : addressBits D ≤ (w.env 0).width := dw.trans fit
  let v := evalBlock start m
  have init : Gamma.Charge.Steps w B (block start) m v 1 := by
    apply Gamma.Charge.Steps.block <;> unfold start <;> run_block
  have f : SameOutside ({152}:Finset ℕ) m v := evalBlock_frame (ops := start) (by unfold start; run_block)
  have c : Cursor v p D xs := by
    refine ⟨(f 150 (by decide)).trans ptr,(f 151 (by decide)).trans count,?_,
      (f 9 (by decide)).trans one,(f 10 (by decide)).trans zero,fun i hi => ?_⟩
    · unfold v start; run_block
    · exact (f (p+i) (by simp; omega)).trans (source i hi)
  obtain ⟨t,k,path,hk,fr,val⟩ := scan_run fit xs p D v lo endp hD dw narrow c
  have frame := (f.mono (by decide : ({152}:Finset ℕ) ⊆ writes)).trans fr
  have dt := (frame 153 (by decide)).trans divisor
  have gwd : addressBits (commonFactor xs D) ≤ B :=
    (Nat.size_le_size (Nat.le_of_dvd hD (commonFactor_dvd ..))).trans dw
  have gw := gwd.trans fit
  have fin : Gamma.Charge.Steps w B (block finish) t (evalBlock finish t) 1 := by
    apply Gamma.Charge.Steps.block <;> unfold finish <;> run_block
  refine ⟨_,_,init.seq (path.seq fin),by omega,frame.trans (evalBlock_frame (ops := finish) ?_),?_⟩
  · unfold finish; run_block
  · unfold finish
    simp [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,dt,val,Int.natCast_ediv]

theorem radix {n B p : ℕ} {w : Window} {m : Memory} {d : GridData n} (f : IntegerForm d)
    (lo : 256 < p) (cap : p+(flat f.coeff).length ≤ w.hi)
    (dw : f.divisor.size ≤ B) (fit : B ≤ (w.env 0).width) (narrow : ∀ z ∈ flat f.coeff, bits z ≤ B)
    (ptr : m 150 = p) (count : m 151 = (flat f.coeff).length) (divisor : m 153 = f.divisor)
    (one : m 9 = 1) (zero : m 10 = 0)
    (source : ∀ i (hi : i < (flat f.coeff).length), m (p+i) = (flat f.coeff)[i]) :
    ∃ u k, Gamma.Charge.Steps w B code m u k ∧ k ≤ (12*B+10)*(flat f.coeff).length+5 ∧
      SameOutside writes m u ∧ u 6 = (period d : ℕ) := by
  rw [period_eq f]
  exact run lo cap f.divisor_pos dw fit narrow ptr count divisor one zero source

end LinftySVP.Layered.Main.Impl.Grid.Period
