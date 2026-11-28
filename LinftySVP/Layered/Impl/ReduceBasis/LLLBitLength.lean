import LinftySVP.Layered.Impl.ReduceBasis.ArrayRegister
import LinftySVP.Layered.Impl.Gamma.Range

/-! Count the bits of a signed RAM operand without using register 9, which
belongs to the caller of these matrix routines. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLBits
open Algorithm Structured Kit ArrayKernel

def bitOps : Ops := [.ediv 70 70 73, .add 72 72 74]
def bitCount : Text := .whilePos 70 (block bitOps)
def bitWrites : Finset ℕ := {70,72,ctl}

/-! The accumulator may already contain part of a length sum. -/
theorem bitCount_run {w : Window} {m : Memory} (x c : ℕ)
    (value : m 70 = x) (count : m 72 = c) (one : m 74 = 1) (two : m 73 = 2)
    (room : ctl < w.hi) (literal : bits (2 : ℤ) ≤ (w.env 0).width)
    (width : addressBits x ≤ (w.env 0).width)
    (countWidth : addressBits (c+x.size) ≤ (w.env 0).width) :
    ∃ u, Steps w bitCount m u (5*x.size+3) ∧
      SameOutside bitWrites m u ∧ u 70 = 0 ∧ u 72 = ((c+x.size : ℕ) : ℤ) := by
  induction x using Nat.strong_induction_on generalizing m c with
  | h x ih =>
    have f : ctl ∈ bitWrites := by simp [bitWrites]
    by_cases h : x = 0
    · subst x
      have off : ¬0 < m 70 := by simp [value]
      have guard : bits (m 70) ≤ (w.env 0).width := value ▸ width
      refine ⟨_, Steps.whileDone off room guard, (SameOutside.refl _ _).update f 1, ?_, ?_⟩
      all_goals simp [Finsupp.update_apply, show ctl = 256 from rfl, value, count]
    · have hx : 0 < x := Nat.pos_of_ne_zero h
      have pos : 0 < m 70 := by rw [value]; exact_mod_cast hx
      let u := (evalBlock bitOps m).update ctl 1
      have guard : bits (m 70) ≤ (w.env 0).width := value ▸ width
      have countBits : addressBits c ≤ (w.env 0).width :=
        (Nat.size_le_size (Nat.le_add_right ..)).trans countWidth
      have safe : safeBlock w bitOps m := by
        simp [bitOps, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
          Finsupp.update_apply, operands, memoryAddresses, value, one, two, count,
          ((by decide : bits (1 : ℤ) ≤ bits (2 : ℤ)).trans literal), literal, width, countBits]
        change 256 < w.hi at room
        omega
      have touched : writesIn bitWrites bitOps m := by
        simp [bitOps, bitWrites, writesIn, Named.Op.lower, bank, Op.writeAddress]
      have same := (evalBlock_frame touched).update f 1
      have q : u 70 = ((x/2 : ℕ) : ℤ) := by
        simp [u, bitOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
          value, two, show ctl = 256 from rfl]
      have j : u 72 = ((c+1 : ℕ) : ℤ) := by
        simp [u, bitOps, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
          one, count, show ctl = 256 from rfl]
      have eq : c+1+(x/2).size = c+x.size := by rw [Gamma.Range.size_halve hx]; omega
      obtain ⟨v, rest, after, zero, answer⟩ := ih (x/2) (Nat.div_lt_self hx (by decide))
        (c+1) q j ((same 74 (by decide)).trans one) ((same 73 (by decide)).trans two)
        ((Nat.size_le_size (Nat.div_le_self ..)).trans width) (eq ▸ countWidth)
      refine ⟨v, ?_, same.trans after, zero, eq ▸ answer⟩
      rw [bitCount, show 5*x.size+3 = 1+2+2+(5*(x/2).size+3) by rw [Gamma.Range.size_halve hx, Nat.mul_add]; omega]
      exact Steps.whileMore (r := (70 : Fin 256)) pos room guard (Steps.block bitOps safe) rest

def setup (src : Port) (positive : Bool) : Ops :=
  [.const 71 0,if positive then .add 70 src.reg 71 else .sub 70 71 src.reg,.const 72 0,.const 73 2,.const 74 1]
def start (src : Port) : Text := .ifPos src.reg (block (setup src true)) (block (setup src false))
def code (src dst : Port) : Text := .seq (start src) (.seq bitCount (block (moveTo 72 dst)))

private def prepared (s : Store) (n : ℕ) :=
  Put (Put (Put (Put (Put s 71 0) 70 n) 72 0) 73 2) 74 1

private theorem startPath {K} (l : Layout K) (h : Headers) (a : Grid K) (src : Port) (z : ℤ)
    (hz : h src=some z) : Nonempty (Path (start src) (l.store h a) (prepared (l.store h a) z.natAbs)) := by
  let s := l.store h a
  have hi := src.high
  have ne : src.reg.val≠71 := by omega
  have ok (b : Bool) : Ready (setup src b) s := by
    cases b <;> simp [setup,Ready,after,access,access.bin,Access.ready,Put,word,Named.Op.lower,bank,ne,s,hz]
  by_cases pos : 0<z
  · have eq : outBlock (setup src true) s=prepared s z.natAbs := by
      simp [setup,outBlock,after,prepared,access,access.bin,Put,word,ne,s,hz,Int.natAbs_of_nonneg pos.le]
    let f := eq ▸ blockPath _ s (ok true)
    refine ⟨⟨(⟨1,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩⟩
    intro w m fit rep
    obtain ⟨⟨top,wide⟩,room⟩ := Budget.fits_join.mp fit
    have key := rep _ _ ((l.port h a src).trans hz)
    obtain ⟨u,k,st,bd,fr,out⟩ := f.run w m room rep
    exact ⟨u,_,Steps.ifTrue (key ▸ pos) top (key ▸ wide) st,Nat.add_le_add_left bd _,fr,out⟩
  · have neg : z≤0 := by omega
    have eq : outBlock (setup src false) s=prepared s z.natAbs := by
      simp [setup,outBlock,after,prepared,access,access.bin,Put,word,ne,s,hz,Int.ofNat_natAbs_of_nonpos neg]
    let f := eq ▸ blockPath _ s (ok false)
    refine ⟨⟨(⟨3,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩⟩
    intro w m fit rep
    obtain ⟨⟨top,wide⟩,room⟩ := Budget.fits_join.mp fit
    have key := rep _ _ ((l.port h a src).trans hz)
    obtain ⟨u,k,st,bd,fr,out⟩ := f.run w m room rep
    refine ⟨_,_,Steps.ifFalse (key ▸ pos) top (key ▸ wide) st,by change _≤3+f.budget.steps; omega,
      fr.update (Finset.mem_union_left _ (by simp [temps])) 1,?_⟩
    intro i q hq
    by_cases e : i=ctl
    · subst i
      have clean : prepared s z.natAbs ctl=none := by
        change prepared s z.natAbs 256=none
        simp [prepared,Put,s,l.publicStore h a 256 (by decide)]
      rw [clean] at hq; contradiction
    · simpa [Finsupp.update_apply,e] using out i q hq

theorem path {K} (l : Layout K) (h : Headers) (a : Grid K) (src dst : Port) (z : ℤ)
    (hz : h src=some z) :
    Nonempty (Path (code src dst) (l.store h a) (l.store (Function.update h dst (some (bits z : ℤ))) a)) := by
  let s := l.store h a
  let n := z.natAbs
  have pub := l.publicStore h a
  let loop : Path bitCount (prepared s n) (Put s 72 (bits z)) := by
    refine ⟨⟨5*n.size+3,257,max 2 (max n.size n.size.size)⟩,∅,?_⟩
    intro w m fit rep
    obtain ⟨cap,wide⟩ := fit
    change max 2 (max n.size n.size.size)≤_ at wide
    obtain ⟨u,st,fr,_,val⟩ := bitCount_run (w := w) n 0 (rep _ _ (by simp [prepared,Put]))
      (rep _ _ (by simp [prepared,Put])) (rep _ _ (by simp [prepared,Put])) (rep _ _ (by simp [prepared,Put]))
      cap (by change 2≤_; omega) (by change n.size≤_; omega) (by change (0+n.size).size≤_; simp; omega)
    have ff := fr.mono (show bitWrites⊆temps by decide)
    have hs : Represents s m := by
      intro i x h
      by_cases hot : i∈temps
      · have clean : s i=none := pub i hot
        rw [clean] at h; contradiction
      · have notEq (j : ℕ) (jhot : j∈temps) : i≠j := fun e => hot (e ▸ jhot)
        exact rep _ _ (by simp [prepared,Put,notEq 70 (by decide),notEq 71 (by decide),notEq 72 (by decide),
          notEq 73 (by decide),notEq 74 (by decide),h])
    refine ⟨u,_,st,le_rfl,by simpa using ff,?_⟩
    intro i x h; by_cases eq : i=72
    · subst i; simp [Put] at h; rw [← h]; change u 72=(n.size : ℤ); simpa using val
    · exact (represents_frame pub hs ff) i x (by simpa [Put,eq] using h)
  have sub := Included.add (s := s) (i := 72) (bits z : ℤ) (pub 72 (by decide))
  let ret := returnWord l h a sub 72 dst (bits z) (by simp [Put]) (by decide)
  exact ⟨(Classical.choice (startPath l h a src z hz)).seq (loop.seq ret)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLBits
