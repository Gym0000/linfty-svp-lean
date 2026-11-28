import LinftySVP.Layered.Impl.Grid.Program
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! Publication of one exact reduced coordinate. The input digit and signed
basis product are read from the two scratch arrays. Both output stores use
the caller's cursor and advance it by two physical words. -/

namespace LinftySVP.Layered.Main.Impl.Grid.Canonical
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)
set_option maxHeartbeats 800000

def num (meshNum digit : ℤ) (scale : ℕ) (sum : ℤ) (meshDen : ℕ) :=
  meshNum*digit*scale-sum*meshDen

structure State (m : Memory) (x y o left : ℕ) (meshNum : ℤ) (meshDen scale : ℕ) : Prop where
  one : m 176 = 1
  mesh : m 186 = meshNum
  denominator : m 185 = meshDen
  scaleWord : m 188 = scale
  digitPtr : m 200 = x
  sumPtr : m 201 = y
  count : m 202 = left
  output : m 205 = o

def regs : Finset ℕ := Gamma.Arithmetic.normalizationWrites ∪ {20,21,22,200,201,202,205}
def writes (o : ℕ) := regs ∪ {o,o+1}

private theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "row_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,evalBlock,writesIn,
    Named.Op.lower,regAddr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,ite_eq_right,Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

def load : Ops := [.load 20 200,.mul 20 20 186,.mul 20 20 188,.load 22 201,.mul 22 22 185,
  .sub 20 20 22,.mul 21 185 188]
def put : Ops := [.store 205 22,.add 205 205 176,.store 205 23,.add 205 205 176,
  .add 200 200 176,.add 201 201 176,.sub 202 202 176]

theorem run {w : Window} {m : Memory} {x y o left D S K : ℕ} {N digit product : ℤ}
    (sx : 256 < x) (sy : 256 < y) (so : 256 < o) (ex : x < w.hi) (ey : y < w.hi)
    (eo : o+2 ≤ w.hi) (len : left+1 ≤ w.hi)
    (st : State m x y o (left+1) N D S) (dx : m x = digit) (dy : m y = product)
    (den : 0 < D*S) (word : K.size ≤ (w.env 0).width)
    (small : ∀ v ∈ [digit,N,(S:ℤ),product,(D:ℤ),digit*N,digit*N*S,product*D,
      num N digit S product D,((D*S:ℕ):ℤ)], v.natAbs ≤ K) :
    let q := mkRat (num N digit S product D) (D*S)
    ∃ u k, Steps w Machine.canonicalRow m u k ∧ k ≤ 38+30*K.size ∧
      SameOutside (writes o) m u ∧ State u (x+1) (y+1) (o+2) left N D S ∧
      u o=q.num ∧ u (o+1)=(q.den:ℤ) := by
  let q := mkRat (num N digit S product D) (D*S)
  have ww (v : ℤ) (h : v ∈ [digit,N,(S:ℤ),product,(D:ℤ),digit*N,digit*N*S,product*D,
      num N digit S product D,((D*S:ℕ):ℤ)]) : bits v ≤ (w.env 0).width :=
    (Nat.size_le_size (small _ h)).trans word
  have wx : addressBits x ≤ (w.env 0).width := addressWidth ex.le
  have wy : addressBits y ≤ (w.env 0).width := addressWidth ey.le
  have wo : addressBits o ≤ (w.env 0).width := addressWidth (by omega)
  have wo1 : bits ((o:ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_succ]; exact addressWidth (by omega)
  have wn : bits ((left:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact addressWidth len
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have dW := ww digit (by simp)
  have sW : addressBits S ≤ (w.env 0).width := ww (S:ℤ) (by simp)
  have mW : addressBits D ≤ (w.env 0).width := ww (D:ℤ) (by simp)
  have nW := ww N (by simp)
  have pW := ww product (by simp)
  have d1 := ww (digit*N) (by simp)
  have d2 := ww (digit*N*S) (by simp)
  have d3 := ww (product*D) (by simp)
  obtain ⟨one,nr,dr,sr,xr,yr,cr,orr⟩ := st
  have y20 : y ≠ 20 := by omega
  let v := evalBlock load m
  have safe : safeBlock w load m := by unfold load; row_eval
  have f : SameOutside ({20,21,22}:Finset ℕ) m v := evalBlock_frame (ops := load) (by unfold load; row_eval)
  have nr' : v 20 = num N digit S product D := by
    unfold v load num; simp [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,xr,yr,dx,dy,nr,dr,sr,y20,mul_comm N digit]
  have dr' : v 21 = ((D*S : ℕ):ℤ) := by unfold v load; row_eval
  have bn := small (num N digit S product D) (by simp)
  have bd : D*S ≤ K := by simpa only [Int.natAbs_natCast] using small ((D*S:ℕ):ℤ) (by simp)
  obtain ⟨z,k,reduce,fee,keep,zn,zd⟩ :=
    Gamma.Arithmetic.normalize_run (num N digit S product D) (D*S) K den nr' dr' bn bd (by change 256 < w.hi; omega) word
  rw [Rat.normalize_eq_mkRat] at zn zd
  change z 22 = q.num at zn
  change z 23 = (q.den : ℤ) at zd
  have fr : SameOutside regs m z :=
    (f.mono (by decide : ({20,21,22}:Finset ℕ) ⊆ regs)).trans (keep.mono Finset.subset_union_left)
  have get (i : ℕ) (h : i ∉ regs) := fr i h
  have z0 := (get 176 (by decide)).trans one
  have zq : q.num.natAbs ≤ K ∧ q.den ≤ K := by
    dsimp [q]
    rw [← Rat.normalize_eq_mkRat den.ne',Rat.num_normalize,Rat.den_normalize]
    exact ⟨(Int.natAbs_ediv_le_natAbs _ _).trans bn,(Nat.div_le_self ..).trans bd⟩
  have fw : SameOutside (({20,21,22}:Finset ℕ) ∪ Gamma.Arithmetic.normalizationWrites) m z :=
    (f.mono Finset.subset_union_left).trans (keep.mono Finset.subset_union_right)
  have zx := (fw 200 (by decide)).trans xr
  have zy := (fw 201 (by decide)).trans yr
  have zc := (fw 202 (by decide)).trans cr
  have zo := (fw 205 (by decide)).trans orr
  have qn : bits q.num ≤ (w.env 0).width := (Nat.size_le_size zq.1).trans word
  have qd : addressBits q.den ≤ (w.env 0).width := (Nat.size_le_size zq.2).trans word
  have next : ((o:ℤ)+1).toNat = o+1 := by omega
  have no0 (i : ℕ) (hi : i ≤ 256) : i ≠ o := by omega
  have no1 (i : ℕ) (hi : i ≤ 256) : i ≠ o+1 := by omega
  have sep0 (i : ℕ) (hi : i ≤ 256) : o ≠ i := by omega
  have sep1 (i : ℕ) (hi : i ≤ 256) : o+1 ≠ i := by omega
  have inc : o+1 ≠ o := by omega
  have inc' : o ≠ o+1 := by omega
  have valid : safeBlock w put z := by unfold put; row_eval
  have frame : SameOutside (writes o) m (evalBlock put z) := (fr.mono Finset.subset_union_left).trans
    (evalBlock_frame (ops := put) (by simp only [put,writes,regs]; row_eval))
  have fixed (i : ℕ) (h : i ∉ regs) (low : i ≤ 256) : i ∉ writes o := by
    simp [writes,h]; omega
  have after : State (evalBlock put z) (x+1) (y+1) (o+2) left N D S := by
    constructor
    · exact (frame 176 (fixed _ (by decide) (by decide))).trans one
    · exact (frame 186 (fixed _ (by decide) (by decide))).trans nr
    · exact (frame 185 (fixed _ (by decide) (by decide))).trans dr
    · exact (frame 188 (fixed _ (by decide) (by decide))).trans sr
    all_goals unfold put; push_cast; row_eval
  refine ⟨_,_,(Steps.block load safe).seq (reduce.seq ((Steps.block put valid).seq (Steps.skip w _))),
    ?_,frame,after,?_,?_⟩
  · have := Nat.size_le_size bn; simp only [load,put,List.length_cons,List.length_nil]; omega
  · change evalBlock put z o = q.num
    unfold put; row_eval
  · change evalBlock put z (o+1) = (q.den:ℤ)
    unfold put; row_eval

end LinftySVP.Layered.Main.Impl.Grid.Canonical
