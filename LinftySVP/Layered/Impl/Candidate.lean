import LinftySVP.Layered.Impl.Kit
import Mathlib.Analysis.Matrix.Spectrum

/-! Exact comparisons and incumbent selection on the frozen matrix packets. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Candidate
open Algorithm Structured Model Kit
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def Path (w : Window) (d : Finset ℕ) (t : Text) (m : Memory) (bound : ℕ)
    (Q : Memory → Prop) : Prop :=
  ∃ u k, Steps w t m u k ∧ k ≤ bound ∧ SameOutside d m u ∧ Q u

private theorem Path.block {w d ops m K Q} (safe : safeBlock w ops m)
    (writes : writesIn d ops m) (paid : ops.length ≤ K) (post : Q (evalBlock ops m)) :
    Path w d (Layered.block ops) m K Q :=
  ⟨_,_,Steps.block ops safe,paid,evalBlock_frame writes,post⟩

private theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
private theorem ctl_eq : ctl = 256 := rfl
private def bankCells : Finset ℕ := Finset.range 257
private theorem addressWord (w : Window) {n : ℕ} (h : n ≤ w.hi) :
    bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

local macro "candidate_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [evalBlock,safeBlock,safeOp,writesIn,
    Named.Op.lower,regAddr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,Int.toNat_natCast,Finset.mem_Ico,Finset.mem_range,bankCells,ctl_eq, *] <;>
  (repeat' first | apply And.intro | exact True.intro) <;>
  first | assumption | omega | skip)

/-- A nonnegative magnitude is compared using the signed numerator and the
positive denominator. Squaring the two cross products also handles negatives. -/
private structure Ratio where
  num : ℤ
  den : ℕ
  positive : 0 < den

private def Ratio.ofRat (q : ℚ) : Ratio := ⟨q.num,q.den,q.den_pos⟩
private def Ratio.zero : Ratio := ⟨0,1,by decide⟩
private def Ratio.value (r : Ratio) : ℝ := |(r.num : ℝ)| / r.den
private def Ratio.cross (a b : Ratio) : ℤ := a.num*b.den
private def Ratio.test (a b : Ratio) : ℤ := (a.cross b)^2-(b.cross a)^2

private theorem Ratio.value_nonneg (r : Ratio) : 0 ≤ r.value := by unfold Ratio.value; positivity

private theorem Ratio.ofRat_value (q : ℚ) : (Ratio.ofRat q).value = |(q : ℝ)| := by
  have eq := congrArg (fun x : ℚ => (x : ℝ)) (Rat.num_div_den q)
  push_cast at eq
  unfold Ratio.value Ratio.ofRat
  rw [← eq,abs_div,abs_of_nonneg (by positivity : (0 : ℝ) ≤ q.den)]

private theorem Ratio.test_pos (a b : Ratio) : 0 < a.test b ↔ b.value < a.value := by
  have da : (0:ℝ) < a.den := by exact_mod_cast a.positive
  have db : (0:ℝ) < b.den := by exact_mod_cast b.positive
  unfold Ratio.test Ratio.value Ratio.cross
  rw [sub_pos, div_lt_div_iff₀ db da, ← abs_of_pos da, ← abs_of_pos db, ← abs_mul, ← abs_mul,
    ← sq_lt_sq]
  exact_mod_cast (Iff.rfl : (b.num*(a.den:ℤ))^2 < (a.num*(b.den:ℤ))^2 ↔ _)

private def Ratio.keepMax (acc : Ratio) (q : ℚ) : Ratio :=
  if acc.value < (ofRat q).value then ofRat q else acc

private theorem Ratio.keepMax_value (r : Ratio) (q : ℚ) :
    (r.keepMax q).value = max r.value |(q : ℝ)| := by
  rw [← Ratio.ofRat_value]
  unfold Ratio.keepMax
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (le_of_not_gt h)).symm

private theorem fold_norm_le (qs : List ℚ) (r : Ratio) (x : ℝ) :
    (qs.foldl Ratio.keepMax r).value ≤ x ↔ r.value ≤ x ∧ ∀ q ∈ qs, |(q : ℝ)| ≤ x := by
  induction qs generalizing r with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldl_cons, ih, Ratio.keepMax_value, max_le_iff]
    simp only [List.forall_mem_cons]
    tauto

private theorem norm_of_vector {n : ℕ} (v : Vec n) :
    ((List.ofFn v).foldl Ratio.keepMax Ratio.zero).value = infNorm v := by
  let r := (List.ofFn v).foldl Ratio.keepMax Ratio.zero
  apply le_antisymm
  · apply (fold_norm_le _ _ _).mpr
    refine ⟨?_,?_⟩
    · simpa [Ratio.value,Ratio.zero] using infNorm_nonneg v
    · intro q hq
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact abs_coord_le_infNorm v i
  · apply (infNorm_le_iff r.value_nonneg).mpr
    intro i
    exact ((fold_norm_le _ _ _).mp (le_refl r.value)).2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

private def Ratio.small (T : ℕ) (r : Ratio) := r.num.natAbs ≤ 2^T ∧ r.den ≤ 2^T

private theorem Ratio.small_zero (T : ℕ) : Ratio.zero.small T := by
  exact ⟨Nat.zero_le _,Nat.one_le_pow _ _ (by decide)⟩

private theorem Ratio.small_max {T r q} (a : Ratio.small T r) (b : Ratio.small T (Ratio.ofRat q)) :
    Ratio.small T (r.keepMax q) := by
  unfold Ratio.keepMax
  split <;> assumption

private theorem expWord {w : Window} {E : ℕ} {z : ℤ}
    (h : z.natAbs ≤ 2^E) (bound : E+1 ≤ (w.env 0).width) : bits z ≤ (w.env 0).width :=
  ((Nat.size_le_size h).trans_eq Nat.size_pow).trans bound

private theorem Ratio.cross_bound {T a b} (l : Ratio.small T a) (r : Ratio.small T b) :
    (a.cross b).natAbs ≤ 2^(2*T) := by
  unfold Ratio.cross
  rw [Int.natAbs_mul,Int.natAbs_natCast,show 2*T = T+T by omega,pow_add]
  exact Nat.mul_le_mul l.1 r.2

private theorem Ratio.square_bound {T a b} (l : Ratio.small T a) (r : Ratio.small T b) :
    ((a.cross b)^2).natAbs ≤ 2^(4*T) := by
  rw [pow_two,Int.natAbs_mul,show 4*T = 2*T+2*T by omega,pow_add]
  exact Nat.mul_le_mul (Ratio.cross_bound l r) (Ratio.cross_bound l r)

private theorem Ratio.test_bound {T a b} (l : Ratio.small T a) (r : Ratio.small T b) :
    (a.test b).natAbs ≤ 2^(4*T) := by
  have la := Ratio.square_bound l r
  have lb := Ratio.square_bound r l
  have sa : 0 ≤ (a.cross b)^2 := sq_nonneg _
  have sb : 0 ≤ (b.cross a)^2 := sq_nonneg _
  unfold Ratio.test
  omega

private def normCells : Finset ℕ := {20,21,23,24,25,26,27,28,29,256}

private def readAndCompare : Ops :=
  [.load 25 21,.add 27 21 4,.load 26 27,.mul 28 25 24,.mul 29 23 26,
   .mul 28 28 28,.mul 29 29 29,.sub 28 28 29]
private def saveMax : Ops := [.add 23 25 5,.add 24 26 5]
private def normAdvance : Ops := [.add 21 21 22,.sub 20 20 4]
private def normBody : Text := .seq (block readAndCompare)
  (.seq (.ifPos 28 (block saveMax) .skip) (block normAdvance))
private def normScan : Text := .whilePos 20 normBody

private def NormState (p step left : ℕ) (acc : Ratio) (m : Memory) : Prop :=
  m 20 = left ∧ m 21 = p ∧ m 22 = step ∧ m 23 = acc.num ∧ m 24 = acc.den ∧
  m 4 = 1 ∧ m 5 = 0

private def Coordinates (m : Memory) (p step : ℕ) (qs : List ℚ) : Prop :=
  ∀ i (hi : i < qs.length), m (p+i*step) = qs[i].num ∧ m (p+i*step+1) = qs[i].den

private theorem Coordinates.tail {m : Memory} {p step : ℕ} {q : ℚ} {qs : List ℚ}
    (h : Coordinates m p step (q::qs)) : Coordinates m (p+step) step qs := by
  intro i hi
  have h' := h (i+1) (by simp; omega)
  simpa only [List.getElem_cons_succ, Nat.add_mul,Nat.one_mul,Nat.add_assoc,
    Nat.add_comm (i*step) step] using h'

private theorem Coordinates.keep {m u : Memory} {p step : ℕ} {qs : List ℚ} {d : Finset ℕ}
    (h : Coordinates m p step qs) (f : SameOutside d m u)
    (lo : ∀ i < qs.length, p+i*step ∉ d ∧ p+i*step+1 ∉ d) : Coordinates u p step qs := by
  intro i hi
  rw [f _ (lo i hi).1,f _ (lo i hi).2]
  exact h i hi

private theorem cmpFrame : ({25,26,27,28,29}:Finset ℕ) ⊆ normCells := by decide
private theorem ctlOwned : ctl ∈ normCells := by decide

private def CmpState (x y : Ratio) (m : Memory) : Prop :=
  m 25 = x.num ∧ m 26 = x.den ∧ m 23 = y.num ∧ m 24 = y.den

private theorem read_compare {w : Window} {m : Memory} {p T : ℕ} (x y : Ratio)
    (lo : 257 ≤ p) (hi : p+1 < w.hi) (pc : m 21 = p) (one : m 4 = 1)
    (readNum : m p = x.num) (readDen : m (p+1) = x.den)
    (oldNum : m 23 = y.num) (oldDen : m 24 = y.den)
    (xw : x.small T) (yw : y.small T) (word : 4*T+1 ≤ (w.env 0).width) :
    Path w ({25,26,27,28,29}:Finset ℕ) (block readAndCompare) m 8
      (fun u => CmpState x y u ∧ u 28 = x.test y) := by
  have room : 257 < w.hi := by omega
  have small : T+1 ≤ (w.env 0).width := by omega
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have wp := addressWord w (show p ≤ w.hi by omega)
  have wpa : bits ((p:ℤ)+1) ≤ (w.env 0).width := by simpa using addressWord w hi.le
  have cast : ((p:ℤ)+1).toNat = p+1 := by omega
  have p24 : p ≠ 24 := by omega
  have p26 : p ≠ 26 := by omega
  have xn := expWord xw.1 small
  have xd := expWord (z := (x.den:ℤ)) xw.2 small
  have yn := expWord yw.1 small
  have yd := expWord (z := (y.den:ℤ)) yw.2 small
  have large : 2*T+1 ≤ (w.env 0).width := by omega
  have lcx := expWord (Ratio.cross_bound xw yw) large
  have lcy := expWord (Ratio.cross_bound yw xw) large
  have lsx := expWord (Ratio.square_bound xw yw) word
  have lsy := expWord (Ratio.square_bound yw xw) word
  have sx : bits ((x.num*y.den)*(x.num*y.den)) ≤ (w.env 0).width := by
    simpa only [Ratio.cross,pow_two] using lsx
  have sy : bits ((y.num*x.den)*(y.num*x.den)) ≤ (w.env 0).width := by
    simpa only [Ratio.cross,pow_two] using lsy
  apply Path.block (paid := by decide)
  · unfold readAndCompare
    candidate_eval
  · unfold readAndCompare
    candidate_eval
  · unfold readAndCompare CmpState Ratio.test Ratio.cross
    candidate_eval
    all_goals ring

private theorem select_max {w : Window} {m : Memory} {T : ℕ} (q : ℚ) (y : Ratio)
    (data : CmpState (Ratio.ofRat q) y m) (cmp : m 28 = (Ratio.ofRat q).test y)
    (zero : m 5 = 0) (hi : ctl < w.hi)
    (xw : (Ratio.ofRat q).small T) (yw : y.small T) (word : 4*T+1 ≤ (w.env 0).width) :
    Path w ({23,24,256} : Finset ℕ) (.ifPos 28 (block saveMax) .skip) m 3
      (fun u => u 23 = (y.keepMax q).num ∧ u 24 = (y.keepMax q).den) := by
  let x := Ratio.ofRat q
  have gW : bits (m 28) ≤ (w.env 0).width := by rw [cmp]; exact expWord (Ratio.test_bound xw yw) word
  obtain ⟨xn,xd,yn,yd⟩ := data
  by_cases h : y.value < x.value
  · have pos : 0 < m 28 := cmp ▸ (Ratio.test_pos x y).mpr h
    have wn := expWord xw.1 (show T+1 ≤ (w.env 0).width by omega)
    have wd := expWord (z := (x.den : ℤ)) xw.2 (show T+1 ≤ (w.env 0).width by omega)
    have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
    have room : 256 < w.hi := hi
    have safe : safeBlock w saveMax m := by unfold saveMax; candidate_eval
    have wr : writesIn ({23,24,256}:Finset ℕ) saveMax m := by unfold saveMax; candidate_eval
    refine ⟨_,1+2,Steps.ifTrue (r := 28) pos hi gW (Steps.block _ safe),by decide,evalBlock_frame wr,?_⟩
    have choose : y.keepMax q = x := ite_eq_left h
    rw [choose]
    unfold saveMax
    candidate_eval
    all_goals rfl
  · have off : ¬ 0 < m 28 := by rw [cmp]; exact (Ratio.test_pos x y).not.mpr h
    refine ⟨_,1+0+2,Steps.ifFalse (r := 28) off hi gW (Steps.skip _ _),by decide,
      (SameOutside.refl _ _).update (by decide) _,?_⟩
    have choose : y.keepMax q = y := ite_eq_right h
    rw [choose]
    simp [Finsupp.update_apply,ctl_eq,yn,yd]

private theorem norm_advance {w : Window} {m : Memory} {p step left : ℕ} (a : Ratio)
    (entry : NormState p step (left+1) a m) (h : 256 < w.hi)
    (pW : p ≤ w.hi) (sW : step ≤ w.hi) (kW : left+1 ≤ w.hi) :
    Path w ({20,21}:Finset ℕ) (block normAdvance) m 2 (NormState (p+step) step left a) := by
  obtain ⟨count,ptr,stride,num,den,one,zero⟩ := entry
  have cp := addressWord w pW
  have cs := addressWord w sW
  have ck := addressWord w kW
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  apply Path.block (paid := by decide)
  · unfold normAdvance; candidate_eval
  · unfold normAdvance; candidate_eval
  · unfold normAdvance NormState; candidate_eval

private theorem norm_step {w : Window} {m : Memory} {p step left T : ℕ}
    (q : ℚ) (y : Ratio) (state : NormState p step (left+1) y m)
    (lo : 257 ≤ p) (hi : p+1 < w.hi) (sW : step ≤ w.hi) (lW : left+1 ≤ w.hi)
    (data : m p = q.num ∧ m (p+1) = q.den)
    (xW : (Ratio.ofRat q).small T) (yW : y.small T) (word : 4*T+1 ≤ (w.env 0).width) :
    Path w normCells normBody m 13 (NormState (p+step) step left (y.keepMax q)) := by
  let x := Ratio.ofRat q
  obtain ⟨count,cursor,stride,oldNum,oldDen,one,zero⟩ := state
  obtain ⟨u,k,cmp,hk,fu,v,h⟩ := read_compare x y lo hi cursor one data.1 data.2 oldNum oldDen xW yW word
  have cHi : ctl < w.hi := by rw [ctl_eq]; omega
  obtain ⟨z,l,pick,hl,fz,num,den⟩ := select_max q y v h ((fu 5 (by decide)).trans zero) cHi xW yW word
  have keep (i : ℕ) (ha : i ∉ ({25,26,27,28,29}:Finset ℕ)) (hb : i ∉ ({23,24,256}:Finset ℕ)) :
      z i = m i := (fz i hb).trans (fu i ha)
  have next : NormState p step (left+1) (y.keepMax q) z :=
    ⟨(keep 20 (by decide) (by decide)).trans count, (keep 21 (by decide) (by decide)).trans cursor,
      (keep 22 (by decide) (by decide)).trans stride,num,den,
      (keep 4 (by decide) (by decide)).trans one,(keep 5 (by decide) (by decide)).trans zero⟩
  obtain ⟨t,j,advance,hj,ft,out⟩ := norm_advance (w := w) _ next cHi (by omega) sW lW
  exact ⟨t,k+(l+j),cmp.seq (pick.seq advance),by omega,
    (fu.mono cmpFrame).trans ((fz.mono (by decide : ({23,24,256}:Finset ℕ) ⊆ normCells)).trans
      (ft.mono (by decide : ({20,21}:Finset ℕ) ⊆ normCells))),out⟩

private theorem norm_scan {w : Window} {T : ℕ} (qs : List ℚ) {m : Memory} {p step : ℕ} (y : Ratio)
    (state : NormState p step qs.length y m) (lo : 257 ≤ p) (cHi : ctl < w.hi)
    (hi : ∀ i < qs.length, p+i*step+1 < w.hi) (sW : step ≤ w.hi) (lW : qs.length ≤ w.hi)
    (data : Coordinates m p step qs) (yW : y.small T)
    (words : ∀ x ∈ qs, (Ratio.ofRat x).small T) (word : 4*T+1 ≤ (w.env 0).width) :
    Path w normCells normScan m (16*qs.length+3)
      (fun u => u 23 = (qs.foldl Ratio.keepMax y).num ∧ u 24 = (qs.foldl Ratio.keepMax y).den ∧
        (qs.foldl Ratio.keepMax y).small T) := by
  induction qs generalizing m p y with
  | nil =>
    have count : m 20 = 0 := state.1
    have dim : bits (m 20) ≤ (w.env 0).width := by rw [count]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 20) (by simp [count]) cHi dim,by decide,
      (SameOutside.refl _ _).update ctlOwned _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,state.2.2.2.1,state.2.2.2.2.1,yW]
  | cons q qs ih =>
    have pos : 0 < m 20 := by rw [state.1]; simp
    have cnt : bits (m 20) ≤ (w.env 0).width := state.1 ▸ addressWord w lW
    have room : p+1 < w.hi := by simpa using hi 0 (by simp)
    have read : m p = q.num ∧ m (p+1) = q.den := by
      have e := data 0 (by simp)
      change m (p+0*step) = q.num ∧ m (p+0*step+1) = q.den at e
      simpa only [Nat.zero_mul,Nat.add_zero] using e
    have xw := words q (by simp)
    obtain ⟨u,k,body,hk,fr,post⟩ := norm_step q y state lo room sW lW read xw yW word
    have ctlState : NormState (p+step) step qs.length (y.keepMax q) (u.update ctl 1) := by
      obtain ⟨a,b,c,d,e,f,g⟩ := post
      simp [NormState,Finsupp.update_apply,ctl_eq,a,b,c,d,e,f,g]
    have cframe := fr.update ctlOwned 1
    have src := data.tail.keep cframe (by intro i _; simp [normCells]; omega)
    have rh (i : ℕ) (h : i < qs.length) : p+step+i*step+1 < w.hi := by
      simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm step] using hi (i+1) (by simp; omega)
    obtain ⟨z,j,rest,hj,fz,pick⟩ := ih _ ctlState (by omega) rh (by simp at lW; omega) src
      (Ratio.small_max yW xw) (fun x hx => words x (by simp [hx]))
    exact ⟨z,1+k+2+j,Steps.whileMore (r := 20) pos cHi cnt body rest,by simp; omega,
      cframe.trans fz,pick⟩

private def fractionWords (qs : List ℚ) : List ℤ := qs.flatMap wordsQ

@[simp] private theorem fractionWords_length (qs : List ℚ) : (fractionWords qs).length = 2*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [fractionWords,wordsQ,ih]; omega

private theorem fractionWords_get (qs : List ℚ) (i : ℕ) (hi : i < qs.length) :
    (fractionWords qs)[2*i]'(by simp; omega) = qs[i].num ∧
    (fractionWords qs)[2*i+1]'(by simp; omega) = qs[i].den := by
  induction qs generalizing i with
  | nil => simp at hi
  | cons q qs ih =>
    cases i with
    | zero => simp [fractionWords,wordsQ]
    | succ i =>
      have h := ih i (by simpa using hi)
      have f : 2*(i+1)+1 = (2*i+1+1)+1 := by omega
      simp only [Nat.succ_eq_add_one, (by omega), f, fractionWords,List.flatMap_cons,wordsQ,
        List.cons_append,List.nil_append,List.getElem_cons_succ] at h ⊢
      exact h

private theorem vec_fraction {n : ℕ} (v : Vec n) :
    wordsV v = fractionWords (List.ofFn v) := by
  simp [wordsV,fractionWords,List.flatMap_def,List.map_ofFn,Function.comp_def]

open Implementation.MatrixParsing (matrixValues matrixValues_length matrixValues_flatten)

private theorem basis_fraction {n : ℕ} (B : RationalBasis n) :
    wordsB B = (n : ℤ) :: fractionWords (matrixValues B) := by
  simp [wordsB,fractionWords,matrixValues,List.flatMap,List.map_flatten,
    List.flatten_flatten,List.map_ofFn,wordsV,Function.comp_def]

private theorem matrix_index {n : ℕ} (i j : Fin n) : i.val*n+j.val < n*n := by
  have k := Nat.mul_le_mul_right n (show i.val+1 ≤ n by omega)
  rw [Nat.add_mul,Nat.one_mul] at k
  omega

private theorem matrix_fraction_val {n : ℕ} (B : RationalBasis n) (i j : Fin n) :
    (matrixValues B)[i.val*n+j.val]'(by rw [matrixValues_length]; exact matrix_index i j) = B i j := by
  have h : i.val*n+j.val < (matrixValues B).length := by rw [matrixValues_length]; exact matrix_index i j
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem h,matrixValues_flatten]
  have e : (⟨i.val*n+j.val,matrix_index i j⟩ : Fin (n*n)) =
      Implementation.MachineRepresentation.position i j := by
    apply Fin.ext
    simp only [Implementation.MachineRepresentation.position_val,Nat.mul_comm,Nat.add_comm]
  rw [List.getElem?_eq_getElem (by simp; exact matrix_index i j),List.getElem_ofFn,e,
    Implementation.MachineRepresentation.flatten_position]

private theorem matrix_fraction_words {n : ℕ} (B : RationalBasis n) (i j : Fin n) :
    let k := i.val*n+j.val
    (fractionWords (matrixValues B))[2*k]'(by simp [matrixValues_length]; have := matrix_index i j; omega) = (B i j).num ∧
    (fractionWords (matrixValues B))[2*k+1]'(by simp [matrixValues_length]; have := matrix_index i j; omega) = (B i j).den := by
  intro k
  have h := fractionWords_get (matrixValues B) k (by rw [matrixValues_length]; exact matrix_index i j)
  rwa [matrix_fraction_val] at h

private theorem context_at {a : Input} {w : Window} {m : Memory}
    (p : PacketData w (0 :: ctx a) m) (i : ℕ) (hi : i < (ctx a).length) :
    m (w.ptr+2+i) = (ctx a)[i] := by
  have e := p.word (i+1) (by simp; omega)
  rw [show w.ptr+1+(i+1) = w.ptr+2+i by omega,List.getElem_cons_succ] at e
  exact e

private theorem seed_coordinates {a : Input} {w : Window} {m : Memory}
    (p : PacketData w (0 :: ctx a) m) (j : Fin a.n) :
    Coordinates m (w.ptr+3+2*j.val) (2*a.n) (List.ofFn fun i => a.B i j) := by
  intro i hi
  let ix : Fin a.n := ⟨i,(by simpa using hi)⟩
  let k := 2*(i*a.n+j.val)
  have b := matrix_index ix j
  have ks : k+1 < (fractionWords (matrixValues a.B)).length := by
    simp only [fractionWords_length,matrixValues_length,k]
    change i*a.n+j.val < a.n*a.n at b
    omega
  let xs := fractionWords (matrixValues a.B)
  let rest := configWords (parameters a.B a.valid.1)
  have pack : PacketData w (0 :: (a.n:ℤ) :: (xs ++ rest)) m := by
    simpa only [ctx,basis_fraction,List.cons_append] using p
  have atPair (j : ℕ) (hj : j < xs.length) : m (w.ptr+3+j) = xs[j] := by
    have h := pack.word (j+2) (by simp only [List.length_cons,List.length_append]; omega)
    rw [show w.ptr+1+(j+2) = w.ptr+3+j by omega,List.getElem_cons_succ,
      List.getElem_cons_succ,List.getElem_append_left hj] at h
    exact h
  have eqn₀ := atPair k (by change k < (fractionWords (matrixValues a.B)).length; omega)
  have eqn₁ := atPair (k+1) ks
  have rowcol := matrix_fraction_words a.B ix j
  have b0 : w.ptr+3+2*j.val+i*(2*a.n) = w.ptr+3+k := by dsimp [k]; ring
  have b1 : w.ptr+3+2*j.val+i*(2*a.n)+1 = w.ptr+3+(k+1) := by dsimp [k]; ring
  simp only [List.getElem_ofFn]
  exact ⟨(congrArg m b0).trans (eqn₀.trans rowcol.1), (congrArg m b1).trans (eqn₁.trans rowcol.2)⟩

private theorem seed_coord_room {a : Input} {w : Window} {m : Memory}
    (p : PacketData w (0 :: ctx a) m) (j : Fin a.n) (i : ℕ) (hi : i < a.n) :
    w.ptr+3+2*j.val+i*(2*a.n)+1 < w.hi := by
  have b := matrix_index (⟨i,hi⟩ : Fin a.n) j
  have L : 1+2*(a.n*a.n) ≤ (ctx a).length := by
    simp only [ctx,basis_fraction,List.length_cons,List.length_append,fractionWords_length,matrixValues_length]
    omega
  have available := p.room
  simp only [List.length_cons] at available
  have e : w.ptr+3+2*j.val+i*(2*a.n)+1 = w.ptr+4+2*(i*a.n+j.val) := by ring
  rw [e]
  change i*a.n+j.val < a.n*a.n at b
  omega

private theorem small_ratio (q : ℚ) {T : ℕ} (p : bits q.num ≤ T) (d : bits (q.den : ℤ) ≤ T) :
    (Ratio.ofRat q).small T := ⟨(Nat.size_le.mp p).le,(Nat.size_le.mp d).le⟩

private theorem seed_words (a : Input) (i j : Fin a.n) : (Ratio.ofRat (a.B i j)).small (payloadBits a) := by
  have outer : wordsV (a.B i) ∈ List.ofFn (fun k => wordsV (a.B k)) := List.mem_ofFn.mpr ⟨i,rfl⟩
  have inner : wordsQ (a.B i j) ∈ List.ofFn (fun k => wordsQ (a.B i k)) := List.mem_ofFn.mpr ⟨j,rfl⟩
  have toBasis {z : ℤ} (hz : z ∈ wordsQ (a.B i j)) : z ∈ wordsB a.B :=
    List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_,outer, List.mem_flatten.mpr ⟨_,inner,hz⟩⟩)
  have toSeed {z : ℤ} (hz : z ∈ wordsQ (a.B i j)) : z ∈ seeded a :=
    List.mem_append_left _ (List.mem_append_left _ (toBasis hz))
  exact small_ratio _ (seeded_bits a (toSeed (by simp [wordsQ]))) (seeded_bits a (toSeed (by simp [wordsQ])))

private theorem comparison_width (a : Input) {w : Window} (h : stdWidth a ≤ w.width) :
    4*payloadBits a+1 ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have p : payloadBits a+2 ≤ X := by dsimp [X]; omega
  have q : X ≤ X^6 := Nat.le_self_pow (by decide) _
  have E : stdWidth a = 100*X^6 := rfl
  simp only [Window.env,E] at h ⊢
  omega

private theorem seed_norm_columns (a : Input) (v : Candidate a.B) (j : Fin a.n) :
    Model.prefer v (column a.B a.valid j) =
      if infNorm (fun i => a.B i j) < infNorm v.val then column a.B a.valid j else v := by
  apply Subtype.ext
  change (if infNorm (fun i => a.B i j) < infNorm v.val then (fun i => a.B i j) else v.val) =
    (if infNorm (fun i => a.B i j) < infNorm v.val then column a.B a.valid j else v).val
  split <;> rfl

private def modeOps : Ops := [.const 4 1,.add 3 0 4,.load 3 3]

private def setupSeed : Ops :=
  [.const 5 0,.const 6 2,.load 10 0,.add 8 0 6,.load 7 8,.add 8 8 4,
   .add 9 7 7,.add 11 7 5,.add 12 8 5]

private def beginScan : Ops :=
  [.add 20 7 5,.add 21 12 5,.add 22 9 5,.const 23 0,.const 24 1]

private def scanColumn : Text := .seq (block beginScan) normScan

private def saveWinner : Ops := [.add 13 12 5,.add 14 23 5,.add 15 24 5]

private def compareWinner : Ops := [.add 25 14 5,.add 26 15 5] ++ readAndCompare.drop 3
private def nextColumn : Ops := [.add 12 12 6,.sub 11 11 4]

private def compareColumn : Text := .seq (block compareWinner) (.ifPos 28 (block saveWinner) .skip)
private def columnsBody : Text := .seq scanColumn (.seq compareColumn (block nextColumn))
private def seedSearch : Text := .seq (block setupSeed) (.seq scanColumn
  (.seq (block saveWinner) (.whilePos 11 columnsBody)))

private def ColumnCursor (n p i left : ℕ) (m : Memory) :=
  m 4 = 1 ∧ m 5 = 0 ∧ m 6 = 2 ∧ m 7 = n ∧ m 9 = (2*n : ℕ) ∧
  m 11 = left ∧ m 12 = (p+2*i : ℕ)

private def Winner (p : ℕ) {n : ℕ} (j : Fin n) (r : Ratio) (m : Memory) :=
  m 13 = (p+2*j.val : ℕ) ∧ m 14 = r.num ∧ m 15 = r.den

private def scanScratch : Finset ℕ := insert 22 normCells

private theorem setup_seed {a : Input} {w : Window} {m : Memory}
    (one : m 4 = 1) (data : PacketData w (0 :: ctx a) m) :
    Path w ({5,6,7,8,9,10,11,12}:Finset ℕ) (block setupSeed) m 9
      (fun u => ColumnCursor a.n (w.ptr+3) 0 a.n u ∧ u 10 = ((0 :: ctx a).length : ℕ)) := by
  let j : Fin a.n := ⟨0,a.valid.1⟩
  have hi := seed_coord_room data j 0 a.valid.1
  have addrHi : w.ptr+4 < w.hi := by simpa [j] using hi
  have above := w.above
  have nd : m (w.ptr+2) = a.n := by
    simpa [ctx,basis_fraction] using context_at data 0 (by simp [ctx,basis_fraction])
  have length := data.head
  have ptr := data.base
  have b : 1+2*(a.n*a.n) ≤ (ctx a).length := by
    simp only [ctx,basis_fraction,List.length_cons,List.length_append,fractionWords_length,matrixValues_length]
    omega
  have nn := Nat.le_mul_of_pos_right a.n (show 0 < a.n from a.valid.1)
  have room := data.room
  simp only [List.length_cons] at room
  have ww (z : ℕ) (hz : z ≤ w.hi) : bits (z:ℤ) ≤ (w.env 0).width := addressWord w hz
  have wp := ww w.ptr (by omega)
  have wn := ww a.n (by omega)
  have p3 : w.ptr ≠ 3 := by omega
  have p4 : w.ptr ≠ 4 := by omega
  have p5 : w.ptr ≠ 5 := by omega
  have p6 : w.ptr ≠ 6 := by omega
  have p8 : w.ptr ≠ 8 := by omega
  have wL : bits (((ctx a).length:ℤ)+1) ≤ (w.env 0).width := by
    exact_mod_cast ww ((ctx a).length+1) (by omega)
  have wt : bits ((w.ptr:ℤ)+2) ≤ (w.env 0).width := by simpa using ww (w.ptr+2) (by omega)
  have w3 : bits ((w.ptr:ℤ)+2+1) ≤ (w.env 0).width := by simpa [Nat.cast_add,add_assoc] using ww (w.ptr+3) (by omega)
  have w0 : bits 0 ≤ (w.env 0).width := ww 0 (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := ww 1 (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := ww 2 (by omega)
  have toeq : ((w.ptr:ℤ)+2).toNat = w.ptr+2 := by omega
  apply Path.block (paid := by decide)
  · unfold setupSeed; candidate_eval
  · unfold setupSeed; candidate_eval
  · unfold setupSeed ColumnCursor; candidate_eval

private theorem begin_scan {w : Window} {m : Memory} {n p i left : ℕ}
    (data : ColumnCursor n p i left m) (h : 256 < w.hi)
    (room : p+2*i ≤ w.hi) (dim : n ≤ w.hi) (stride : 2*n ≤ w.hi) :
    Path w ({20,21,22,23,24}:Finset ℕ) (block beginScan) m 5
      (NormState (p+2*i) (2*n) n Ratio.zero) := by
  obtain ⟨one,zero,two,nn,st,ll,ad⟩ := data
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have dW := addressWord w dim
  have adW := addressWord w room
  have stW := addressWord w stride
  have adW' : bits ((p:ℤ)+2*(i:ℤ)) ≤ (w.env 0).width := by exact_mod_cast adW
  have stW' : bits (2*(n:ℤ)) ≤ (w.env 0).width := by exact_mod_cast stW
  apply Path.block (paid := by decide)
  · unfold beginScan; candidate_eval
  · unfold beginScan; candidate_eval
  · unfold beginScan NormState Ratio.zero; candidate_eval

private def columnRatio (a : Input) (j : Fin a.n) :=
  (List.ofFn (fun i => a.B i j)).foldl Ratio.keepMax Ratio.zero

private theorem scan_column {a : Input} {w : Window} {m : Memory} (j : Fin a.n) {left : ℕ}
    (data : ColumnCursor a.n (w.ptr+3) j.val left m) (pa : PacketData w (0 :: ctx a) m)
    (word : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w scanScratch scanColumn m (16*a.n+8)
      (fun u => u 23 = (columnRatio a j).num ∧ u 24 = (columnRatio a j).den ∧
        (columnRatio a j).small (payloadBits a)) := by
  let p := w.ptr+3+2*j.val
  have above := w.above
  have range : p+1 < w.hi := by simpa [p] using seed_coord_room pa j 0 a.valid.1
  have cHi : ctl < w.hi := by rw [ctl_eq]; omega
  have dim : 2*a.n ≤ w.hi := by
    have h : 1+2*(a.n*a.n) ≤ (ctx a).length := by
      simp only [ctx,basis_fraction,List.length_cons,List.length_append,fractionWords_length,matrixValues_length]
      omega
    have nn := Nat.le_mul_of_pos_right a.n (show 0 < a.n from a.valid.1)
    have room := pa.room
    simp only [List.length_cons] at room
    omega
  obtain ⟨u,k,start,hk,fu,ready⟩ := begin_scan data cHi (by omega : p ≤ w.hi) (by omega) dim
  have src := (seed_coordinates pa j).keep fu (by
    intro i hi
    have h : 257 ≤ p := by dsimp [p]; omega
    simp; omega)
  have words (q : ℚ) (h : q ∈ List.ofFn (fun i => a.B i j)) : (Ratio.ofRat q).small (payloadBits a) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact seed_words a i j
  have ls : (List.ofFn (fun i => a.B i j)).length = a.n := List.length_ofFn
  obtain ⟨z,l,loop,hl,fz,out⟩ := norm_scan (List.ofFn (fun i => a.B i j)) _ (ls.symm ▸ ready)
    (by change 257 ≤ p; dsimp [p]; omega) cHi (fun i hi => seed_coord_room pa j i (by simpa using hi))
    dim (by rw [ls]; omega) src (Ratio.small_zero _) words word
  rw [ls] at hl
  exact ⟨z,k+l,start.seq loop,by omega,(fu.mono (by decide)).trans (fz.mono (Finset.subset_insert ..)),out⟩

private theorem choose_winner {w : Window} {m : Memory} {n p T : ℕ}
    (j : Fin n) (r : Ratio) (ptr : m 12 = (p+2*j.val : ℕ))
    (num : m 23 = r.num) (den : m 24 = r.den) (zero : m 5 = 0)
    (hi : 256 < w.hi) (room : p+2*j.val ≤ w.hi)
    (rw : r.small T) (word : 4*T+1 ≤ (w.env 0).width) :
    Path w ({13,14,15}:Finset ℕ) (block saveWinner) m 3 (Winner p j r) := by
  have pw := addressWord w room
  have pW : bits ((p:ℤ)+2*(j.val:ℤ)) ≤ (w.env 0).width := by exact_mod_cast pw
  have sz : T+1 ≤ (w.env 0).width := by omega
  have wn := expWord rw.1 sz
  have wd := expWord (z := (r.den:ℤ)) rw.2 sz
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.block (paid := by decide)
  · unfold saveWinner; candidate_eval
  · unfold saveWinner; candidate_eval
  · unfold saveWinner Winner; candidate_eval

private def colNorm (a : Input) (j : Fin a.n) := infNorm (fun i => a.B i j)
private def chooseIndex (a : Input) (i j : Fin a.n) : Fin a.n :=
  if colNorm a j < colNorm a i then j else i

private theorem initial_index (a : Input) :
    initial a.B a.valid = column a.B a.valid
      ((List.finRange a.n).foldl (chooseIndex a) ⟨0,a.valid.1⟩) := by
  have H (js : List (Fin a.n)) (i : Fin a.n) :
      js.foldl (fun c j => Model.prefer c (column a.B a.valid j)) (column a.B a.valid i) =
        column a.B a.valid (js.foldl (chooseIndex a) i) := by
    induction js generalizing i with
    | nil => rfl
    | cons j js ih =>
      have next : Model.prefer (column a.B a.valid i) (column a.B a.valid j) =
          column a.B a.valid (chooseIndex a i j) := by
        rw [seed_norm_columns]
        unfold chooseIndex colNorm
        change (if colNorm a j < colNorm a i then column a.B a.valid j else column a.B a.valid i) =
          column a.B a.valid (if colNorm a j < colNorm a i then j else i)
        split <;> rfl
      simp only [List.foldl_cons,next]
      exact ih (chooseIndex a i j)
  exact H _ _

private theorem keep_packet {w : Window} {xs : List ℤ} {m u : Memory} {d : Finset ℕ}
    (p : PacketData w xs m) (f : SameOutside d m u) (below : ∀ i ∈ d, 3 ≤ i ∧ i ≤ 256) :
    PacketData w xs u := by
  have same (i : ℕ) (h : i < 3 ∨ 256 < i) : u i = m i :=
    f i (fun h' => by have := below i h'; omega)
  have above := w.above
  refine ⟨(same 0 (by decide)).trans p.base,(same 1 (by decide)).trans p.brkReg,
    (same 2 (by decide)).trans p.top,(same 257 (by decide)).trans p.brk,p.room,
    (same w.ptr (by omega)).trans p.head,?_⟩
  intro i hi
  exact (same _ (by omega)).trans (p.word i hi)

private theorem cursor_keep {n p i left : ℕ} {m u : Memory} {d : Finset ℕ}
    (state : ColumnCursor n p i left m) (f : SameOutside d m u)
    (below : ∀ x ∈ d, 12 < x) : ColumnCursor n p i left u := by
  have same (r : ℕ) (h : r ≤ 12) : u r = m r := f r (fun hr => by have := below r hr; omega)
  obtain ⟨a,b,c,e,g,h,j⟩ := state
  exact ⟨(same 4 (by decide)).trans a,(same 5 (by decide)).trans b,(same 6 (by decide)).trans c,
    (same 7 (by decide)).trans e,(same 9 (by decide)).trans g,(same 11 (by decide)).trans h,
    (same 12 (by decide)).trans j⟩

private theorem winner_keep {p n : ℕ} {j : Fin n} {r : Ratio} {m u : Memory} {d : Finset ℕ}
    (w : Winner p j r m) (f : SameOutside d m u) (above : ∀ x ∈ d, 15 < x) : Winner p j r u := by
  have same (i : ℕ) (h : i ≤ 15) : u i = m i := f i (fun hi => by have := above i hi; omega)
  exact ⟨(same 13 (by decide)).trans w.1,(same 14 (by decide)).trans w.2.1,
    (same 15 (by decide)).trans w.2.2⟩

private theorem compare_winner {w : Window} {m : Memory} {T : ℕ}
    {old new : Ratio} (aN : m 14 = old.num) (aD : m 15 = old.den)
    (num : m 23 = new.num) (den : m 24 = new.den) (zero : m 5 = 0) (hi : 256 < w.hi)
    (a : old.small T) (b : new.small T) (word : 4*T+1 ≤ (w.env 0).width) :
    Path w ({25,26,28,29}:Finset ℕ) (block compareWinner) m 7 (fun u => u 28 = old.test new) := by
  have s : T+1 ≤ (w.env 0).width := by omega
  have t : 2*T+1 ≤ (w.env 0).width := by omega
  have r0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have r1 := expWord a.1 s
  have r2 := expWord (z := (old.den:ℤ)) a.2 s
  have r3 := expWord b.1 s
  have r4 := expWord (z := (new.den:ℤ)) b.2 s
  have r5 : bits (old.num*new.den) ≤ (w.env 0).width := expWord (Ratio.cross_bound a b) t
  have r6 : bits (new.num*old.den) ≤ (w.env 0).width := expWord (Ratio.cross_bound b a) t
  have r7 : bits ((old.num*new.den)*(old.num*new.den)) ≤ (w.env 0).width := by
    simpa [Ratio.cross,pow_two] using expWord (Ratio.square_bound a b) word
  have r8 : bits ((new.num*old.den)*(new.num*old.den)) ≤ (w.env 0).width := by
    simpa [Ratio.cross,pow_two] using expWord (Ratio.square_bound b a) word
  apply Path.block (paid := by decide)
  · simp only [compareWinner,readAndCompare,List.drop_succ_cons,List.drop_zero,List.cons_append]
    candidate_eval
  · simp only [compareWinner,readAndCompare,List.drop_succ_cons,List.drop_zero,List.cons_append]
    candidate_eval
  · simp [compareWinner,readAndCompare,evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,
      aN,aD,num,den,zero,Ratio.test,Ratio.cross]
    ring

private theorem select_winner {a : Input} {w : Window} {m : Memory} {p : ℕ}
    (i j : Fin a.n) (old new : Ratio) (oldEq : old.value = colNorm a i) (newEq : new.value = colNorm a j)
    (keep : Winner p i old m) (ptr : m 12 = (p+2*j.val : ℕ)) (num : m 23 = new.num) (den : m 24 = new.den)
    (zero : m 5 = 0) (hi : ctl < w.hi) (room : p+2*j.val ≤ w.hi)
    (oldW : old.small (payloadBits a)) (newW : new.small (payloadBits a))
    (word : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w ({13,14,15,25,26,28,29,256}:Finset ℕ) compareColumn m 11
      (fun u => ∃ r : Ratio, Winner p (chooseIndex a i j) r u ∧ r.value = colNorm a (chooseIndex a i j) ∧
        r.small (payloadBits a)) := by
  obtain ⟨u,k,cmp,hk,fu,test⟩ := compare_winner keep.2.1 keep.2.2 num den zero hi oldW newW word
  have gW : bits (u 28) ≤ (w.env 0).width := by rw [test]; exact expWord (Ratio.test_bound oldW newW) word
  have cframe : ({25,26,28,29}:Finset ℕ) ⊆ {13,14,15,25,26,28,29,256} := by decide
  by_cases better : colNorm a j < colNorm a i
  · have pos : 0 < u 28 := by rw [test,Ratio.test_pos,oldEq,newEq]; exact better
    obtain ⟨z,l,pick,hl,fz,win⟩ := choose_winner j new ((fu 12 (by decide)).trans ptr)
      ((fu 23 (by decide)).trans num) ((fu 24 (by decide)).trans den)
      ((fu 5 (by decide)).trans zero) hi room newW word
    refine ⟨z,k+(1+l),cmp.seq (Steps.ifTrue (r := 28) pos hi gW pick),by omega,?_,new,?_⟩
    · exact (fu.mono cframe).trans (fz.mono (by decide))
    · simpa [chooseIndex,better] using And.intro win (And.intro newEq newW)
  · have off : ¬0 < u 28 := by rw [test,Ratio.test_pos,oldEq,newEq]; exact better
    have after : Winner p i old (u.update ctl 1) := by
      obtain ⟨h1,h2,h3⟩ := winner_keep keep fu (by decide)
      simp [Winner,Finsupp.update_apply,ctl_eq,h1,h2,h3]
    refine ⟨_,k+3,cmp.seq (Steps.ifFalse (r := 28) (a := block saveWinner) off hi gW (Steps.skip _ _)),
      by omega,(fu.mono cframe).update (by decide) _,old,?_⟩
    simpa [chooseIndex,better] using And.intro after (And.intro oldEq oldW)

private theorem advance_column {w : Window} {m : Memory} {p n i k : ℕ}
    (data : ColumnCursor n p i (k+1) m) (hi : 256 < w.hi)
    (room : p+2*i ≤ w.hi) (kk : k+1 ≤ w.hi) :
    Path w ({11,12}:Finset ℕ) (block nextColumn) m 2 (ColumnCursor n p (i+1) k) := by
  obtain ⟨one,zero,two,nn,ss,count,ptr⟩ := data
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := addressWord w (n := 2) (by omega)
  have wp : bits ((p:ℤ)+2*(i:ℤ)) ≤ (w.env 0).width := by exact_mod_cast addressWord w room
  have wk := addressWord w kk
  apply Path.block (paid := by decide)
  · unfold nextColumn; candidate_eval
  · unfold nextColumn; candidate_eval
  · unfold nextColumn ColumnCursor; candidate_eval

private def searchCells : Finset ℕ := Finset.Ico 11 30 ∪ {256}

private theorem scan_below : ∀ i ∈ scanScratch, 15 < i := by decide
private theorem search_frame : ∀ i ∈ searchCells, 3 ≤ i ∧ i ≤ 256 := by decide
private theorem search_ctl : ctl ∈ searchCells := by decide

private theorem columns_step {a : Input} {w : Window} {m : Memory} {k : ℕ} (i j : Fin a.n) (r : Ratio)
    (c : ColumnCursor a.n (w.ptr+3) j.val (k+1) m) (p : PacketData w (0 :: ctx a) m)
    (old : Winner (w.ptr+3) i r m) (val : r.value = colNorm a i) (sz : r.small (payloadBits a))
    (kW : k+1 ≤ w.hi) (word : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w searchCells columnsBody m (16*a.n+21)
      (fun u => ColumnCursor a.n (w.ptr+3) (j.val+1) k u ∧
        ∃ s : Ratio, Winner (w.ptr+3) (chooseIndex a i j) s u ∧
          s.value = colNorm a (chooseIndex a i j) ∧ s.small (payloadBits a)) := by
  obtain ⟨u,l,scan,hl,fu,num,den,width⟩ := scan_column j c p word
  let q := w.ptr+3
  have c' := cursor_keep c fu (fun _ h => (scan_below _ h).trans' (by decide))
  have hi : q+2*j.val+1 < w.hi := by simpa [q] using seed_coord_room p j 0 a.valid.1
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; have := w.above; dsimp [q] at hi; omega
  have room : q+2*j.val ≤ w.hi := by omega
  obtain ⟨z,h,choose,hh,fr,s,win,law,wd⟩ := select_winner i j r (columnRatio a j) val (norm_of_vector _)
    (winner_keep old fu scan_below) c'.2.2.2.2.2.2 num den c'.2.1 ctlHi room sz width word
  have z' := cursor_keep c' fr (by decide)
  obtain ⟨t,l',bump,hb,ft,endCur⟩ := advance_column (w := w) z' ctlHi room kW
  have tw : Winner q (chooseIndex a i j) s t :=
    ⟨(ft 13 (by decide)).trans win.1,(ft 14 (by decide)).trans win.2.1,(ft 15 (by decide)).trans win.2.2⟩
  exact ⟨t,l+(h+l'),scan.seq (choose.seq bump),by omega,
    (fu.mono (by decide)).trans ((fr.mono (by decide)).trans (ft.mono (by decide))),
    endCur,s,tw,law,wd⟩

private theorem indices_head {n i : ℕ} (hi : i < n) :
    (List.finRange n).drop i = (⟨i,hi⟩ : Fin n) :: (List.finRange n).drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi),List.getElem_finRange]
  rfl

private theorem selection_loop {a : Input} {w : Window} {m : Memory} {i k : ℕ}
    (sel : Fin a.n) (r : Ratio) (left : i+k = a.n)
    (c : ColumnCursor a.n (w.ptr+3) i k m) (input : PacketData w (0 :: ctx a) m)
    (old : Winner (w.ptr+3) sel r m) (val : r.value = colNorm a sel) (sz : r.small (payloadBits a))
    (word : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w searchCells (.whilePos 11 columnsBody) m ((16*a.n+24)*k+3)
      (fun u => u 13 = ((w.ptr+3)+2*(((List.finRange a.n).drop i).foldl (chooseIndex a) sel).val : ℕ)) := by
  have above := w.above
  have room := input.room
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  have nW : a.n ≤ w.hi := by
    have nn := Nat.le_mul_of_pos_right a.n (show 0 < a.n from a.valid.1)
    have b : 1+2*(a.n*a.n) ≤ (ctx a).length := by
      simp only [ctx,basis_fraction,List.length_cons,List.length_append,fractionWords_length,matrixValues_length]
      omega
    simp only [List.length_cons] at room
    omega
  induction k generalizing m i sel r with
  | zero =>
    have g : m 11 = 0 := c.2.2.2.2.2.1
    have wg : bits (m 11) ≤ (w.env 0).width := by rw [g]; exact Nat.zero_le _
    have eq : i = a.n := by omega
    refine ⟨_,3,Steps.whileDone (r := 11) (by simp [g]) ctlHi wg,by simp,
      (SameOutside.refl _ _).update search_ctl _,?_⟩
    have e : (List.finRange a.n).drop a.n = [] := List.drop_of_length_le (by simp)
    simp [eq,e,Finsupp.update_apply,ctl_eq,old.1]
  | succ k ih =>
    let j : Fin a.n := ⟨i,by omega⟩
    have count : m 11 = (k+1 : ℕ) := c.2.2.2.2.2.1
    have pos : 0 < m 11 := by rw [count]; positivity
    have countW : bits (m 11) ≤ (w.env 0).width := by rw [count]; exact addressWord w (by omega)
    obtain ⟨u,l,body,hl,fu,cur,pick,win,ratio,wd⟩ := columns_step sel j r c input old val sz (by omega) word
    have frame := fu.update search_ctl 1
    have pc' : ColumnCursor a.n (w.ptr+3) (i+1) k (u.update ctl 1) := by
      obtain ⟨x,y,z,a,b,d,e⟩ := cur
      simp [ColumnCursor,Finsupp.update_apply,ctl_eq,x,y,z,a,b,d,e,j]
    have win' : Winner (w.ptr+3) (chooseIndex a sel j) pick (u.update ctl 1) := by
      obtain ⟨x,y,z⟩ := win
      simp [Winner,Finsupp.update_apply,ctl_eq,x,y,z]
    have src := keep_packet input frame search_frame
    obtain ⟨z,j',loop,hj,fr,out⟩ := ih _ _ (by omega) pc' src win' ratio wd
    refine ⟨z,1+l+2+j',Steps.whileMore (r := 11) pos ctlHi countW body loop,?_,frame.trans fr,?_⟩
    · rw [Nat.mul_succ]; omega
    · rw [indices_head j.isLt,List.foldl_cons]
      exact out

private def SeedSelection (a : Input) (w : Window) (m : Memory) : Prop :=
  let k := (List.finRange a.n).foldl (chooseIndex a) ⟨0,a.valid.1⟩
  PacketData w (0 :: ctx a) m ∧ m 4 = 1 ∧ m 5 = 0 ∧ m 6 = 2 ∧ m 7 = a.n ∧ m 9 = (2*a.n : ℕ) ∧
  m 10 = ((0 :: ctx a).length : ℕ) ∧ m 13 = (w.ptr+3+2*k.val : ℕ)

private theorem seed_search {a : Input} {w : Window} {m : Memory}
    (p : PacketData w (0 :: ctx a) m) (one : m 4 = 1) (word : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w (Finset.Ico 5 30 ∪ {256}) seedSearch m ((16*a.n+24)*a.n+16*a.n+23) (SeedSelection a w) := by
  obtain ⟨u,k,setup,hk,fu,cur,len⟩ := setup_seed one p
  have p' := keep_packet p fu (by decide)
  let j : Fin a.n := ⟨0,a.valid.1⟩
  obtain ⟨v,i,scan,hi,fv,num,den,sz⟩ := scan_column j cur p' word
  have cv := cursor_keep cur fv (fun _ h => (scan_below _ h).trans' (by decide))
  have p'' := keep_packet p' fv (by decide)
  have r := seed_coord_room p'' j 0 a.valid.1
  have above := w.above
  have hi' : 256 < w.hi := by omega
  have r' : w.ptr+3+2*j.val ≤ w.hi := by simpa [j] using (show w.ptr+3 ≤ w.hi by simp [j] at r; omega)
  obtain ⟨s,l,save,hl,fs,win⟩ := choose_winner j (columnRatio a j) cv.2.2.2.2.2.2 num den cv.2.1 hi' r' sz word
  have cs := cursor_keep cv fs (by decide)
  have pp := keep_packet p'' fs (by decide)
  have law : (columnRatio a j).value = colNorm a j := norm_of_vector _
  obtain ⟨z,t,loop,ht,fz,res⟩ := selection_loop j _ (Nat.zero_add a.n) cs pp win law sz word
  have csFrame := (fv.mono (by decide : scanScratch ⊆ Finset.Ico 11 30 ∪ {256})).trans
    ((fs.mono (by decide : ({13,14,15}:Finset ℕ) ⊆ Finset.Ico 11 30 ∪ {256})).trans fz)
  refine ⟨z,k+(i+(l+t)),setup.seq (scan.seq (save.seq loop)),by omega,
    (fu.mono (by decide)).trans (csFrame.mono (by decide)),
    (keep_packet pp fz search_frame),?_,?_,?_,?_,?_,?_,?_⟩
  · exact (csFrame 4 (by decide)).trans cur.1
  · exact (csFrame 5 (by decide)).trans cur.2.1
  · exact (csFrame 6 (by decide)).trans cur.2.2.1
  · exact (csFrame 7 (by decide)).trans cur.2.2.2.1
  · exact (csFrame 9 (by decide)).trans cur.2.2.2.2.1
  · exact (csFrame 10 (by decide)).trans len
  · simpa [j] using res

private def ReadWords (m : Memory) (p : ℕ) (xs : List ℤ) : Prop :=
  ∀ i (hi : i < xs.length), m (p+i) = xs[i]

private def copyScratch : Finset ℕ := Finset.Ico 30 36 ∪ {256}
private def copyCells (p n : ℕ) := copyScratch ∪ Finset.Ico p (p+n)

private theorem copy_ctl (p n : ℕ) : ctl ∈ copyCells p n := by simp [copyCells,copyScratch,ctl_eq]

private theorem copy_frame {lo hi p n : ℕ} (hh : p+n ≤ hi) (pp : lo ≤ p) :
    copyCells p n ⊆ Finset.range 258 ∪ Finset.Ico lo hi := by
  intro i hi'
  simp only [copyCells,copyScratch,Finset.mem_union,Finset.mem_Ico,
    Finset.mem_singleton,Finset.mem_range] at hi' ⊢
  omega

private def pairOps : Ops :=
  [.load 33 30,.store 31 33,.add 34 30 4,.load 33 34,.add 35 31 4,.store 35 33,
   .add 30 30 9,.add 31 31 6,.sub 32 32 4]

private def copyPairs : Text := .whilePos 32 (block pairOps)

private def CopyState (p q k : ℕ) (m : Memory) :=
  m 30 = p ∧ m 31 = q ∧ m 32 = k ∧ m 4 = 1

private theorem pair_copy {w : Window} {m : Memory} {p q k step T : ℕ} (x : ℚ)
    (state : CopyState p q (k+1) m) (st : m 9 = step) (two : m 6 = 2)
    (lo : 257 ≤ p) (gap : p+1 < q) (room : q+2 ≤ w.hi)
    (sw : step ≤ w.hi) (cw : k+1 ≤ w.hi)
    (n : m p = x.num) (d : m (p+1) = x.den) (small : (Ratio.ofRat x).small T)
    (width : T+1 ≤ (w.env 0).width) :
    Path w (copyCells q 2) (block pairOps) m 9
      (fun u => CopyState (p+step) (q+2) k u ∧ u q = x.num ∧ u (q+1) = x.den) := by
  obtain ⟨ptr,dst,left,one⟩ := state
  have cap : 257 < w.hi := by omega
  have W (i : ℕ) (h : i ≤ w.hi) : bits (i:ℤ) ≤ (w.env 0).width := addressWord w h
  have wp := W p (by omega)
  have wq := W q (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := W 1 (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := W 2 (by omega)
  have ws := W step sw
  have wk := W (k+1) cw
  have wd : bits (x.den:ℤ) ≤ (w.env 0).width := expWord small.2 width
  have wn : bits x.num ≤ (w.env 0).width := expWord small.1 width
  have a1 : bits ((p:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast W (p+1) (by omega)
  have a2 : bits ((q:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast W (q+1) (by omega)
  have pCast : ((p:ℤ)+1).toNat = p+1 := by omega
  have qCast : ((q:ℤ)+1).toNat = q+1 := by omega
  have neq (i : ℕ) (h : i ≤ 35) : i ≠ q := by omega
  have neq' (i : ℕ) (h : i ≤ 35) : i ≠ q+1 := by omega
  have npq : p+1 ≠ q := by omega
  have p33 : p ≠ 33 := by omega
  have p32 : p ≠ 32 := by omega
  have p0 : p ≠ 0 := by omega
  apply Path.block (paid := by decide)
  · unfold pairOps; candidate_eval
  · unfold pairOps copyCells copyScratch; candidate_eval
  · unfold pairOps CopyState; candidate_eval

private theorem pairs_copy {w : Window} {m : Memory} {p q step T : ℕ} (xs : List ℚ)
    (state : CopyState p q xs.length m) (st : m 9 = step) (two : m 6 = 2)
    (lo : 257 ≤ p) (gap : ∀ i < xs.length, p+i*step+1 < q)
    (dst : 257 ≤ q) (room : q+2*xs.length ≤ w.hi) (sw : step ≤ w.hi)
    (data : Coordinates m p step xs) (word : ∀ x ∈ xs, (Ratio.ofRat x).small T)
    (width : T+1 ≤ (w.env 0).width) :
    Path w (copyCells q (2*xs.length)) copyPairs m (12*xs.length+3)
      (fun u => ReadWords u q (fractionWords xs)) := by
  have hi : ctl < w.hi := by rw [ctl_eq]; omega
  induction xs generalizing m p q with
  | nil =>
    have g : m 32 = 0 := state.2.2.1
    have gw : bits (m 32) ≤ (w.env 0).width := by rw [g]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 32) (by simp [g]) hi gw,by decide,
      (SameOutside.refl _ _).update (copy_ctl ..) _,?_⟩
    simp [ReadWords,fractionWords]
  | cons x xs ih =>
    have b := gap 0 (by simp)
    have ps : p+1 < q := by simpa using b
    have addr : q+2 ≤ w.hi := by simp at room; omega
    have ct : xs.length+1 ≤ w.hi := by simp at room; omega
    have e := data 0 (by simp)
    change m (p+0*step) = x.num ∧ m (p+0*step+1) = x.den at e
    have pair : m p = x.num ∧ m (p+1) = x.den := by simpa using e
    have count : m 32 = (xs.length+1:ℕ) := state.2.2.1
    have pos : 0 < m 32 := by rw [count]; positivity
    have gW : bits (m 32) ≤ (w.env 0).width := count ▸ addressWord w ct
    obtain ⟨u,k,copy,hk,fu,done,num,den⟩ := pair_copy x state st two lo ps addr sw ct
      pair.1 pair.2 (word _ (by simp)) width
    have cFrame := fu.update (copy_ctl ..) 1
    let v := u.update ctl 1
    have v1 : CopyState (p+step) (q+2) xs.length v := by
      obtain ⟨s,t,b,c⟩ := done
      simp [CopyState,v,Finsupp.update_apply,ctl_eq,s,t,b,c]
    have keep (i : ℕ) (h : i ≤ 10) : v i = m i :=
      cFrame _ (by simp [copyCells,copyScratch]; omega)
    have tailbound (i : ℕ) (h : i < xs.length) : p+step+i*step+1 < q := by
      simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm step] using gap (i+1) (by simp; omega)
    have still := data.tail.keep cFrame (by
      intro i il
      have t := tailbound i il
      simp [copyCells,copyScratch]
      omega)
    obtain ⟨z,j,loop,hj,fz,r⟩ := ih v1 ((keep 9 (by decide)).trans st) ((keep 6 (by decide)).trans two)
      (by omega) (fun i h => (tailbound i h).trans (by omega)) (by omega)
      (by simp at room; omega) still (fun x hx => word _ (by simp [hx]))
    refine ⟨z,1+k+2+j,Steps.whileMore (r := 32) pos hi gW copy loop,by simp; omega,?_,?_⟩
    · refine (cFrame.mono ?_).trans (fz.mono ?_)
      all_goals
        intro i h
        simp only [copyCells,Finset.mem_union,Finset.mem_Ico] at h ⊢
        exact h.imp_right (by intro h; simp; omega)
    · intro i il
      have kept (a : ℕ) (l : q ≤ a) (h : a < q+2) : z a = u a := by
        rw [fz _ (by simp [copyCells,copyScratch]; omega)]
        simp [v,Finsupp.update_apply,ctl_eq,show a ≠ 256 by omega]
      cases i with
      | zero => simpa [fractionWords,wordsQ,kept q le_rfl (by omega)] using num
      | succ i =>
        cases i with
        | zero => simpa [fractionWords,wordsQ,kept (q+1) (by omega) (by omega)] using den
        | succ i =>
          simp only [fractionWords,List.flatMap_cons,wordsQ,List.cons_append,List.nil_append,
            List.getElem_cons_succ]
          rw [show q+(i+1+1) = q+2+i by omega]
          exact r i (by (simp [fractionWords,wordsQ] at il ⊢; omega))

private def wordOps : Ops :=
  [.load 33 30,.store 31 33,.add 30 30 4,.add 31 31 4,.sub 32 32 4]

private def copyWords : Text := .whilePos 32 (block wordOps)

private theorem word_copy {w : Window} {m : Memory} {p q k : ℕ} {x : ℤ}
    (state : CopyState p q (k+1) m) (lo : 257 ≤ q) (order : q ≤ p)
    (room : p < w.hi) (cw : k+1 ≤ w.hi) (read : m p = x) (word : bits x ≤ (w.env 0).width) :
    Path w (copyCells q 1) (block wordOps) m 5
      (fun u => CopyState (p+1) (q+1) k u ∧ u q = x) := by
  obtain ⟨src,dst,count,one⟩ := state
  have pW := addressWord w room.le
  have qW := addressWord w (order.trans room.le)
  have kW := addressWord w cw
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have p33 : p ≠ 33 := by omega
  have nq (a : ℕ) (h : a ≤ 33) : a ≠ q := by omega
  have dec : ((k+1:ℕ):ℤ)-1 = k := by omega
  apply Path.block (paid := by decide)
  · unfold wordOps; candidate_eval
  · unfold wordOps copyCells copyScratch; candidate_eval
  · unfold wordOps CopyState; candidate_eval

private theorem word_loop {w : Window} {m : Memory} {p q : ℕ} (xs : List ℤ)
    (state : CopyState p q xs.length m) (lo : 257 ≤ q) (order : q ≤ p)
    (room : p+xs.length ≤ w.hi) (read : ReadWords m p xs)
    (word : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    Path w (copyCells q xs.length) copyWords m (8*xs.length+3) (fun u => ReadWords u q xs) := by
  have hi : ctl < w.hi := by rw [ctl_eq]; omega
  induction xs generalizing p q m with
  | nil =>
    have g : m 32 = 0 := state.2.2.1
    have width : bits (m 32) ≤ (w.env 0).width := by rw [g]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 32) (by simp [g]) hi width,by decide,
      (SameOutside.refl _ _).update (copy_ctl ..) _,?_⟩
    simp [ReadWords]
  | cons x xs ih =>
    have e := read 0 (by simp)
    have xread : m p = x := by simpa only [Nat.add_zero,List.getElem_cons_zero] using e
    have count : m 32 = (xs.length+1:ℕ) := state.2.2.1
    have head : p < w.hi := by simp at room; omega
    have cnt : xs.length+1 ≤ w.hi := by simp at room; omega
    have pos : 0 < m 32 := by rw [count]; positivity
    have gw : bits (m 32) ≤ (w.env 0).width := count ▸ addressWord w cnt
    obtain ⟨u,k,s,hk,fu,cs,out⟩ := word_copy state lo order head cnt xread (word _ (by simp))
    let v := u.update ctl 1
    have frame := fu.update (copy_ctl ..) 1
    have keep : CopyState (p+1) (q+1) xs.length v := by
      obtain ⟨a,b,c,d⟩ := cs
      simp [CopyState,v,Finsupp.update_apply,ctl_eq,a,b,c,d]
    have tail : ReadWords v (p+1) xs := by
      intro i h
      rw [frame _ (by simp [copyCells,copyScratch]; omega)]
      have rr := read (i+1) (by simp; omega)
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1] using rr
    obtain ⟨z,j,t,hj,fz,zs⟩ := ih keep (by omega) (by omega) (by simp at room; omega)
      tail (fun x hx => word _ (by simp [hx]))
    refine ⟨z,1+k+2+j,Steps.whileMore (r := 32) pos hi gw s t,by simp; omega,?_,?_⟩
    · refine (frame.mono ?_).trans (fz.mono ?_)
      all_goals
        intro i h
        simp only [copyCells,Finset.mem_union,Finset.mem_Ico] at h ⊢
        exact h.imp_right (by intro h; simp; omega)
    · intro i hi'
      cases i with
      | zero =>
        change z (q+0) = x
        rw [Nat.add_zero,fz q (by simp [copyCells,copyScratch]; omega)]
        simpa [v,Finsupp.update_apply,ctl_eq,show q ≠ 256 by omega] using out
      | succ i =>
        simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1] using zs i (by simpa using hi')

private def seedEmit : Ops := [.add 30 13 5,.add 31 0 10,.add 31 31 4,.add 32 7 5]
private def seedShift : Ops :=
  [.add 30 0 6,.add 31 0 4,.sub 36 10 4,.add 36 36 9,.add 32 36 5]
private def closePacket : Ops := [.store 0 36,.add 37 0 36,.add 37 37 4,.store 1 37]

private def seedPublish : Text := .seq (block seedEmit) (.seq copyPairs
  (.seq (block seedShift) (.seq copyWords (block closePacket))))

/-- Seed scans columns in the frozen order, then writes their winner after the context. -/
def seedCode : Text := .seq seedSearch seedPublish

private theorem prepare_emit {w : Window} {m : Memory} {p n len : ℕ}
    (ptr : m 0 = w.ptr) (one : m 4 = 1) (zero : m 5 = 0) (dim : m 7 = n) (length : m 10 = len)
    (best : m 13 = p) (ws : p ≤ w.hi) (wn : n ≤ w.hi) (wr : w.ptr+len+1 ≤ w.hi) :
    Path w ({30,31,32}:Finset ℕ) (block seedEmit) m 4 (CopyState p (w.ptr+len+1) n) := by
  have above := w.above
  have wp := addressWord w ws
  have wn := addressWord w wn
  have wi := addressWord w (show len ≤ w.hi by omega)
  have wb := addressWord w (show w.ptr ≤ w.hi by omega)
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have ww : bits ((w.ptr:ℤ)+len) ≤ (w.env 0).width := by
    exact_mod_cast addressWord w (show w.ptr+len ≤ w.hi by omega)
  apply Path.block (paid := by decide)
  · unfold seedEmit; candidate_eval
  · unfold seedEmit; candidate_eval
  · unfold seedEmit CopyState; candidate_eval

private theorem prepare_shift {w : Window} {m : Memory} {len extra : ℕ}
    (ptr : m 0 = w.ptr) (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2)
    (length : m 10 = (len+1 : ℕ)) (more : m 9 = extra) (room : w.ptr+2+len+extra ≤ w.hi) :
    Path w ({30,31,32,36}:Finset ℕ) (block seedShift) m 5
      (fun u => u 36 = (len+extra : ℕ) ∧ CopyState (w.ptr+2) (w.ptr+1) (len+extra) u) := by
  have above := w.above
  have ww (n : ℕ) (h : n ≤ w.hi) : bits (n:ℤ) ≤ (w.env 0).width := addressWord w h
  have pW := ww w.ptr (by omega)
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := ww 1 (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := ww 2 (by omega)
  have wl := ww (len+1) (by omega)
  have wl' := ww len (by omega)
  have we := ww extra (by omega)
  have allW : bits ((len:ℤ)+extra) ≤ (w.env 0).width := by exact_mod_cast ww (len+extra) (by omega)
  apply Path.block (paid := by decide)
  · unfold seedShift; candidate_eval
  · unfold seedShift; candidate_eval
  · unfold seedShift CopyState; candidate_eval

private theorem packet_close {w : Window} {m : Memory} (xs : List ℤ)
    (ptr : m 0 = w.ptr) (brk : m 1 = 257) (top : m 2 = w.hi) (on : m 4 = 1) (len : m 36 = xs.length)
    (room : w.ptr+xs.length+1 ≤ w.hi) (read : ReadWords m (w.ptr+1) xs) :
    Path w (footprint w) (block closePacket) m 4 (PacketData w xs) := by
  have above := w.above
  have pW := addressWord w (show w.ptr ≤ w.hi by omega)
  have lW := addressWord w (show xs.length ≤ w.hi by omega)
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have wk : bits 257 ≤ (w.env 0).width := addressWord w (n := 257) (by omega)
  have sumW : bits ((w.ptr:ℤ)+xs.length) ≤ (w.env 0).width := by
    exact_mod_cast addressWord w (show w.ptr+xs.length ≤ w.hi by omega)
  have sumW' : bits ((w.ptr:ℤ)+xs.length+1) ≤ (w.env 0).width := by exact_mod_cast addressWord w room
  have sep (i : ℕ) (hi : i ≤ 257) : i ≠ w.ptr := by omega
  have safe : safeBlock w closePacket m := by unfold closePacket; candidate_eval
  let d : Finset ℕ := {37,257,w.ptr}
  have writes : writesIn d closePacket m := by unfold closePacket; dsimp [d]; candidate_eval
  have frame := evalBlock_frame writes
  have sub : d ⊆ footprint w := by intro i hi; simp [d,footprint] at hi ⊢; omega
  refine ⟨_,4,Steps.block _ safe,le_rfl,frame.mono sub,?_⟩
  refine ⟨?_,?_,?_,?_,room,?_,?_⟩
  · exact (frame 0 (by simp [d]; omega)).trans ptr
  · exact (frame 1 (by simp [d]; omega)).trans brk
  · exact (frame 2 (by simp [d]; omega)).trans top
  · unfold closePacket; candidate_eval
  · unfold closePacket; candidate_eval
  · intro i hi
    exact (frame _ (by simp [d]; omega)).trans (read i hi)

private theorem read_append {m : Memory} {p : ℕ} {xs ys : List ℤ}
    (x : ReadWords m p xs) (y : ReadWords m (p+xs.length) ys) :
    ReadWords m p (xs++ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact x i h
  · rw [List.getElem_append_right (by omega : xs.length ≤ i)]
    have e : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    simpa only [Nat.add_assoc,Nat.add_sub_of_le (by omega : xs.length ≤ i)] using y _ e

private theorem seed_output_room (a : Input) :
    (rootWindow a).ptr+2+(seeded a).length ≤ (rootWindow a).hi := by
  have e := (seeded_sized a).1
  have h : 0 < (treeDepth a.n+30)*page a.n a.S := by unfold page pageFactor; positivity
  exact (show (rootWindow a).ptr+2+(seeded a).length ≤
    (rootWindow a).ptr+(seeded a).length+1+(treeDepth a.n+30)*page a.n a.S by omega).trans e

private theorem publish_seed (a : Input) {m : Memory} (chosen : SeedSelection a (rootWindow a) m) :
    Path (rootWindow a) (footprint (rootWindow a)) seedPublish m (12*a.n+8*(seeded a).length+23)
      (PacketData (rootWindow a) (seeded a)) := by
  let w := rootWindow a
  let j := (List.finRange a.n).foldl (chooseIndex a) ⟨0,a.valid.1⟩
  let xs := List.ofFn (fun i => a.B i j)
  let dst := w.ptr+2+(ctx a).length
  let p := w.ptr+3+2*j.val
  obtain ⟨data,one,zero,two,dim,stride,len,best⟩ := chosen
  change PacketData w (0 :: ctx a) m at data
  have hrooms : w.ptr+2+(seeded a).length ≤ w.hi := seed_output_room a
  have xlen : xs.length = a.n := List.length_ofFn
  have out : seeded a = ctx a ++ fractionWords xs := by
    simp only [seeded,initial_index,vec_fraction]
    rfl
  have lenout : (seeded a).length = (ctx a).length+2*a.n := by
    rw [out,List.length_append,fractionWords_length,xlen]
  have hi : dst+2*a.n ≤ w.hi := by rw [lenout] at hrooms; dsimp [dst]; omega
  have wn : a.n ≤ w.hi := by dsimp [dst] at hi; omega
  have above := w.above
  have atPtr : 257 ≤ p := by dsimp [p]; omega
  have contextRoom : 1+2*(a.n*a.n) ≤ (ctx a).length := by
    simp only [ctx,basis_fraction,List.length_cons,List.length_append,fractionWords_length,matrixValues_length]
    omega
  have apart (i : ℕ) (il : i < xs.length) : p+i*(2*a.n)+1 < dst := by
    rw [xlen] at il
    have h := matrix_index (⟨i,il⟩ : Fin a.n) j
    change i*a.n+j.val < a.n*a.n at h
    dsimp [p,dst]
    rw [show w.ptr+3+2*j.val+i*(2*a.n)+1 = w.ptr+4+2*(i*a.n+j.val) by ring]
    omega
  have ptrRoom : p ≤ w.hi := by have := apart 0 (xlen.symm ▸ a.valid.1); omega
  have len' : m 10 = ((ctx a).length+1 : ℕ) := len
  have e : w.ptr+((ctx a).length+1)+1 = dst := by dsimp [dst]; omega
  obtain ⟨u,k,setup,hk,fu,ready⟩ := prepare_emit (w := w) data.base one zero dim len' best ptrRoom wn
    (e.symm ▸ (by omega))
  have ready' : CopyState p dst xs.length u := by
    rw [xlen]
    rwa [e] at ready
  have keep := keep_packet data fu (by decide)
  have W : payloadBits a+1 ≤ (w.env 0).width := by
    have h := comparison_width a (w := w) le_rfl
    omega
  have src := seed_coordinates keep j
  obtain ⟨v,i,emit,hi',fv,readPair⟩ := pairs_copy xs ready'
    ((fu 9 (by decide)).trans stride) ((fu 6 (by decide)).trans two)
    atPtr apart (by dsimp [dst]; omega) (by rw [xlen]; exact hi) (by (dsimp [dst] at hi; omega)) src
    (fun q h => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact seed_words a i j) W
  have stable (r : ℕ) (lo : r ≤ 10) : v r = m r :=
    (fv r (by simp [copyCells,copyScratch,dst]; omega)).trans (fu r (by simp; omega))
  have older : ReadWords v (w.ptr+2) (ctx a) := by
    intro i ih
    rw [fv _ (by simp [copyCells,copyScratch,dst]; omega)]
    exact context_at keep i ih
  obtain ⟨s,l,prep,hl,fs,plen,rp⟩ := prepare_shift (w := w) ((stable 0 (by decide)).trans data.base)
    ((stable 4 (by decide)).trans one) ((stable 5 (by decide)).trans zero) ((stable 6 (by decide)).trans two)
    ((stable 10 (by decide)).trans len') ((stable 9 (by decide)).trans stride)
    (by rw [lenout] at hrooms; omega)
  have keepSrc : ReadWords s (w.ptr+2) (seeded a) := by
    intro i il
    rw [fs _ (by simp; omega)]
    exact (out.symm ▸ read_append older readPair) i il
  have states : CopyState (w.ptr+2) (w.ptr+1) (seeded a).length s := by simpa [lenout] using rp
  obtain ⟨y,t,shift,ht,fy,read⟩ := word_loop (seeded a) states (by omega) (by omega) hrooms keepSrc
    (fun z hz => (seeded_bits a hz).trans (by omega))
  have restore (x : ℕ) (hx : x ≤ 4) : y x = m x :=
    (fy x (by simp [copyCells,copyScratch]; omega)).trans
      ((fs x (by simp; omega)).trans (stable x (by omega)))
  have ly : y 36 = (seeded a).length := by
    rw [fy 36 (by simp [copyCells,copyScratch]; omega),lenout]
    exact plen
  obtain ⟨z,e,close,he,fz,post⟩ := packet_close (w := w) (seeded a) ((restore 0 (by decide)).trans data.base)
    ((restore 1 (by decide)).trans data.brkReg) ((restore 2 (by decide)).trans data.top)
    ((restore 4 (by decide)).trans one) ly (by omega) read
  have small1 : ({30,31,32}:Finset ℕ) ⊆ footprint w := by
    intro i hi
    exact Finset.mem_union_left _ ((show ({30,31,32}:Finset ℕ) ⊆ Finset.range 258 by decide) hi)
  have small2 : ({30,31,32,36}:Finset ℕ) ⊆ footprint w := by
    intro i hi
    exact Finset.mem_union_left _ ((show ({30,31,32,36}:Finset ℕ) ⊆ Finset.range 258 by decide) hi)
  have sa : copyCells dst (2*xs.length) ⊆ footprint w := copy_frame (by rw [xlen]; exact hi) (by dsimp [dst]; omega)
  have sb : copyCells (w.ptr+1) (seeded a).length ⊆ footprint w := copy_frame (by omega) (by omega)
  rw [xlen] at hi'
  exact ⟨z,k+(i+(l+(t+e))),setup.seq (emit.seq (prep.seq (shift.seq close))),by omega,
    (fu.mono small1).trans ((fv.mono sa).trans ((fs.mono small2).trans ((fy.mono sb).trans fz))),post⟩

/-- Combine the two callers at their public mode word. -/
def codeWith (updateText : Text) : Text :=
  .seq (block modeOps) (.ifPos 3 updateText seedCode)

private theorem mode_read {w : Window} {m : Memory} {tag : ℤ}
    (ptr : m 0 = w.ptr) (mem : m (w.ptr+1) = tag) (hi : w.ptr+1 < w.hi)
    (tagW : bits tag ≤ (w.env 0).width) :
    Path w ({3,4}:Finset ℕ) (block modeOps) m 3 (fun u => u 3 = tag ∧ u 4 = 1) := by
  have above := w.above
  have w0 := addressWord w (show w.ptr ≤ w.hi by omega)
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have w2 : bits ((w.ptr:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast addressWord w hi.le
  have address : ((w.ptr:ℤ)+1).toNat = w.ptr+1 := by omega
  have p2 : w.ptr ≠ 2 := by omega
  have p3 : w.ptr ≠ 3 := by omega
  apply Path.block (paid := by decide)
  · unfold modeOps; candidate_eval
  · unfold modeOps; candidate_eval
  · unfold modeOps; candidate_eval

private def seedFuel (a : Input) := (16*a.n+24)*a.n+28*a.n+8*(seeded a).length+52

private theorem seed_fuel_paid (a : Input) : seedFuel a ≤ overhead a.n a.S := by
  let X := a.X
  have h : 1 ≤ X := a.positive
  have dim : a.n ≤ X := by dsimp [X,Input.X]; omega
  have small : X ≤ X^7 := Nat.le_self_pow (by decide) _
  have power : X^2 ≤ X^7 := Nat.pow_le_pow_right h (by decide)
  have square : a.n*a.n ≤ X^7 := (Nat.mul_le_mul dim dim).trans ((pow_two X).symm.le.trans power)
  have one : 1 ≤ X^7 := Nat.one_le_pow _ _ h
  have sz := seeded_size a
  change _ ≤ 8+2*a.n*a.n+2*a.n+2*(54*X^7+1) at sz
  rw [Nat.mul_assoc 2] at sz
  have bound : seedFuel a ≤ 2000*X^7 := by
    unfold seedFuel
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  change seedFuel a ≤ 10^60*X^128
  exact bound.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right h (by decide)))

private theorem seed_path (updateText : Text) (a : Input) {m : Memory}
    (data : PacketData (rootWindow a) (0 :: ctx a) m) :
    Path (rootWindow a) (footprint (rootWindow a)) (codeWith updateText) m (seedFuel a)
      (PacketData (rootWindow a) (seeded a)) := by
  let w := rootWindow a
  have room : w.ptr+(0 :: ctx a).length+1 ≤ w.hi := data.room
  have above := w.above
  have hi : w.ptr+1 < w.hi := by simp only [List.length_cons] at room; omega
  have ww : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  obtain ⟨u,k,mode,hk,fu,flag,one⟩ := mode_read data.base (data.word 0 (by simp)) hi ww
  have width := comparison_width a (w := w) le_rfl
  obtain ⟨v,i,scan,hi',fv,win⟩ := seed_search (keep_packet data fu (by decide)) one width
  obtain ⟨z,j,out,hj,fz,post⟩ := publish_seed a win
  have branch : Steps w (.ifPos 3 updateText seedCode) u (z.update ctl 1) (1+(i+j)+2) :=
    Steps.ifFalse (r := 3) (by simp [flag]) ctlHi (by simpa [flag] using ww) (scan.seq out)
  have bw : ({3,4}:Finset ℕ) ⊆ footprint w :=
    fun _ h => Finset.mem_union_left _ ((show ({3,4}:Finset ℕ) ⊆ Finset.range 258 by decide) h)
  have fw : Finset.Ico 5 30 ∪ {256} ⊆ footprint w :=
    fun _ h => Finset.mem_union_left _ ((show Finset.Ico 5 30 ∪ {256} ⊆ Finset.range 258 by decide) h)
  have ctrl : ctl ∈ footprint w := Finset.mem_union_left _ (by decide)
  have fc : SameOutside ({256}:Finset ℕ) z (z.update ctl 1) :=
    (SameOutside.refl _ _).update (by decide) _
  refine ⟨_,k+(1+(i+j)+2),mode.seq branch,?_,
    (fu.mono bw).trans (((fv.mono fw).trans fz).update ctrl _),keep_packet post fc (by decide)⟩
  unfold seedFuel
  omega

private def seedPort (a : Input) : Protocol :=
  fixed (packet (rootWindow a) (0 :: ctx a)) (ready a (rootWindow a)) (costed (overhead a.n a.S) ())

private def seedRealization (updateText : Text) (a : Input) :
    Realization (codeWith updateText) (seedPort a) (rootWindow a) (fun _ => ()) (fun _ => overhead a.n a.S) where
  ceiling := seedFuel a
  paths m h := by
    obtain ⟨_,hm⟩ := h
    obtain ⟨u,k,program,bound,frame,result⟩ := seed_path updateText a (packetData hm)
    refine ⟨u,k,program,bound,?_⟩
    intro x F hf
    cases x
    change holds (packet (rootWindow a) (0 :: ctx a) ∗ F) m at hf
    exact ⟨replaceSlice hf (fun _ h => packet_domain h) frame ⟨seeded_sized a,result.packet⟩,
      bound.trans (seed_fuel_paid a)⟩

/-- The root seed row has the same execution for every selector and every installed
update text. Its proof consumes the mode-zero packet only. -/
def seedCertificate (updateText : Text) (r : Reduction) {N : ℕ} (sm : SmallSolution N) (a : Input) :
    Certificate (codeWith updateText) (protocol r sm a (rootWindow a) .seed) :=
  (seedRealization updateText a).certificate

theorem seedContract (updateText : Text) (r : Reduction) {N : ℕ} (sm : SmallSolution N) (a : Input) (L : ℕ) :
    Contract (seedCertificate updateText r sm a) (rootWindow a) L :=
  (seedRealization updateText a).contract L (fun _ => rfl) (fun y _ _ => by cases y; rfl)

private def updatePrefix (a : Input) : List ℤ := 1 :: wordsB a.B
private def updateWords (a : Input) (b : Candidate a.B) (v : Vec a.n) :=
  updatePrefix a ++ wordsV b.val ++ wordsV v
private def incumbentAt (w : Window) (a : Input) := w.ptr+3+2*(a.n*a.n)
private def proposedAt (w : Window) (a : Input) := incumbentAt w a+2*a.n

private theorem vec_word_count {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  rw [vec_fraction,fractionWords_length,List.length_ofFn]

private theorem update_prefix_count (a : Input) : (updatePrefix a).length = 2*(a.n*a.n)+2 := by
  simp only [updatePrefix,basis_fraction,List.length_cons,fractionWords_length,matrixValues_length]

private theorem update_word_count (a : Input) (b : Candidate a.B) (v : Vec a.n) :
    (updateWords a b v).length = 2*(a.n*a.n)+2+2*a.n+2*a.n := by
  simp only [updateWords,List.length_append,update_prefix_count,vec_word_count]

private theorem in_packet {w : Window} {m : Memory} (pre xs tail : List ℤ)
    (h : PacketData w (pre ++ xs ++ tail) m) :
    ReadWords m (w.ptr+1+pre.length) xs := by
  intro i hi
  have q := h.word (pre.length+i) (by simp only [List.length_append]; omega)
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega : pre.length ≤ pre.length+i)] at q
  simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using q

private theorem read_update_old {a : Input} {w : Window} {m : Memory}
    {b : Candidate a.B} {v : Vec a.n} (h : PacketData w (updateWords a b v) m) :
    ReadWords m (incumbentAt w a) (wordsV b.val) := by
  have e := in_packet (updatePrefix a) (wordsV b.val) (wordsV v) h
  rw [update_prefix_count,show w.ptr+1+(2*(a.n*a.n)+2) = incumbentAt w a by unfold incumbentAt; omega] at e
  exact e

private theorem read_update_new {a : Input} {w : Window} {m : Memory}
    {b : Candidate a.B} {v : Vec a.n} (h : PacketData w (updateWords a b v) m) :
    ReadWords m (proposedAt w a) (wordsV v) := by
  have h' : PacketData w ((updatePrefix a ++ wordsV b.val) ++ wordsV v ++ []) m := by
    simpa only [List.append_nil,updateWords] using h
  have e := in_packet _ _ [] h'
  rw [List.length_append,update_prefix_count,vec_word_count,
    show w.ptr+1+(2*(a.n*a.n)+2+2*a.n) = proposedAt w a by unfold proposedAt incumbentAt; omega] at e
  exact e

private theorem vector_coordinates {n p : ℕ} {m : Memory} (v : Vec n)
    (read : ReadWords m p (wordsV v)) : Coordinates m p 2 (List.ofFn v) := by
  rw [vec_fraction] at read
  intro i hi
  have x := fractionWords_get (List.ofFn v) i hi
  have a := read (2*i) (by rw [fractionWords_length]; omega)
  have b := read (2*i+1) (by rw [fractionWords_length]; omega)
  rw [x.1] at a
  rw [x.2] at b
  convert And.intro a b using 2 <;> (congr 1; omega)

private theorem word_vec_rat {n : ℕ} (v : Vec n) {T : ℕ}
    (h : ∀ z ∈ wordsV v, bits z ≤ T) (i : Fin n) : (Ratio.ofRat (v i)).small T :=
  small_ratio _ (h _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [wordsQ]⟩))
    (h _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [wordsQ]⟩))

private theorem checked_exact {a : Input} (v : Vec a.n) :
    (∃ c, checked a.B v = some c) ↔ v ∈ lattice a.B ∧ v ≠ 0 := by
  constructor
  · rintro ⟨c,h⟩
    have value : c.val = v := by
      unfold checked at h
      dsimp only at h
      split at h
      · cases h; rfl
      · contradiction
    exact value ▸ c.property
  · intro h
    exact ⟨⟨v,h⟩,checked_candidate a.B a.valid ⟨v,h⟩⟩

theorem update_words_if (a : Input) (b : Candidate a.B) (v : Vec a.n) :
    wordsV (Model.update b v).val =
      if infNorm v < infNorm b.val ∧ v ≠ 0 ∧ v ∈ lattice a.B then wordsV v else wordsV b.val := by
  by_cases h : v ∈ lattice a.B ∧ v ≠ 0
  · let c : Candidate a.B := ⟨v,h⟩
    unfold Model.update
    rw [checked_candidate a.B a.valid c]
    change wordsV (Amplification.better b.val v) = _
    simp [Amplification.better,h.1,h.2]
    split <;> rfl
  · have e : checked a.B v = none := by
      cases z : checked a.B v with
      | none => rfl
      | some c => exact False.elim (h ((checked_exact v).mp ⟨c,z⟩))
    unfold Model.update
    rw [e]
    have off : ¬(infNorm v < infNorm b.val ∧ v ≠ 0 ∧ v ∈ lattice a.B) :=
      fun hv => h ⟨hv.2.2,hv.2.1⟩
    simp [Amplification.updateCandidate,off]

private def updateSetup : Ops :=
  [.const 5 0,.const 6 2,.add 7 0 6,.load 7 7,
   .mul 8 7 7,.add 8 8 8,.add 9 7 7,.add 8 8 6,.add 8 8 4,
   .add 38 0 8,.add 39 38 9,.add 40 38 5]

private def updateSetupCells : Finset ℕ := {5,6,7,8,9,38,39,40}

private structure UpdateRegs (a : Input) (w : Window) (m : Memory) : Prop where
  one : m 4 = 1
  zero : m 5 = 0
  two : m 6 = 2
  dim : m 7 = a.n
  len : m 9 = (2*a.n : ℕ)
  incumbent : m 38 = incumbentAt w a
  proposed : m 39 = proposedAt w a

private theorem update_room {a : Input} {w : Window} {m : Memory} {b : Candidate a.B} {v : Vec a.n}
    (p : PacketData w (updateWords a b v) m) : proposedAt w a+2*a.n ≤ w.hi := by
  have h := p.room
  rw [update_word_count] at h
  unfold proposedAt incumbentAt
  omega

private theorem setup_update {a : Input} {w : Window} {m : Memory} {b : Candidate a.B} {v : Vec a.n}
    (data : PacketData w (updateWords a b v) m) (one : m 4 = 1) :
    Path w updateSetupCells (block updateSetup) m 12
      (fun u => UpdateRegs a w u ∧ u 40 = incumbentAt w a) := by
  let n := a.n
  let n2 := n*n
  have above := w.above
  have hh := update_room data
  unfold incumbentAt proposedAt at hh
  have room : w.ptr+3+2*n2+2*n+2*n ≤ w.hi := hh
  have p := data.base
  have nd : m (w.ptr+2) = a.n := by
    have e := data.word 1 (by simp [update_word_count]; omega)
    simpa only [updateWords,updatePrefix,basis_fraction,List.cons_append,List.getElem_cons_succ,
      List.getElem_cons_zero,Nat.add_assoc] using e
  have W (i : ℕ) (hi : i ≤ w.hi) : bits (i:ℤ) ≤ (w.env 0).width := addressWord w hi
  have h0 : bits 0 ≤ (w.env 0).width := W 0 (by omega)
  have h1 : bits 1 ≤ (w.env 0).width := W 1 (by omega)
  have h2 : bits 2 ≤ (w.env 0).width := W 2 (by omega)
  have wp := W w.ptr (by omega)
  have wnp := W n (by omega)
  have wnp' : bits (a.n:ℤ) ≤ (w.env 0).width := wnp
  have prev : bits ((w.ptr:ℤ)+2) ≤ (w.env 0).width := by exact_mod_cast W (w.ptr+2) (by omega)
  have wn2 : bits ((a.n:ℤ)*a.n) ≤ (w.env 0).width := by
    change bits ((n:ℤ)*n) ≤ _
    exact_mod_cast W n2 (by omega)
  have ww : bits ((a.n:ℤ)*a.n+(a.n:ℤ)*a.n) ≤ (w.env 0).width := by
    change bits ((n:ℤ)*n+(n:ℤ)*n) ≤ _
    exact_mod_cast W (n2+n2) (by omega)
  have ww2 : bits ((a.n:ℤ)*a.n+(a.n:ℤ)*a.n+2) ≤ (w.env 0).width := by
    change bits ((n:ℤ)*n+(n:ℤ)*n+2) ≤ _
    exact_mod_cast W (n2+n2+2) (by omega)
  have ww3 : bits ((a.n:ℤ)*a.n+(a.n:ℤ)*a.n+2+1) ≤ (w.env 0).width := by
    change bits ((n:ℤ)*n+(n:ℤ)*n+2+1) ≤ _
    exact_mod_cast W (n2+n2+2+1) (by omega)
  have wLen : bits ((a.n:ℤ)+a.n) ≤ (w.env 0).width := by exact_mod_cast W (n+n) (by omega)
  have wbest := W (incumbentAt w a) (by unfold incumbentAt; change w.ptr+3+2*n2 ≤ w.hi; omega)
  have pos (i : ℕ) (h : i ≤ 9) : w.ptr+2 ≠ i := by omega
  have pp (i : ℕ) (h : i ≤ 7) : w.ptr ≠ i := by omega
  have pe : ((w.ptr:ℤ)+2).toNat = w.ptr+2 := by omega
  have align : (w.ptr:ℤ)+((a.n:ℤ)*a.n+(a.n:ℤ)*a.n+2+1) = (incumbentAt w a : ℕ) := by
    unfold incumbentAt
    push_cast
    ring
  have wbest' : bits ((w.ptr:ℤ)+((a.n:ℤ)*a.n+(a.n:ℤ)*a.n+2+1)) ≤ (w.env 0).width := align ▸ wbest
  apply Path.block (paid := by decide)
  · unfold updateSetup; candidate_eval
  · unfold updateSetup updateSetupCells; candidate_eval
  · unfold updateSetup
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
    all_goals
      simp (disch := omega) [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,
        incumbentAt,proposedAt,Int.toNat_natCast,pe,pos,pp,p,nd,one]
    all_goals ring

private def startVector (q : Fin 256) : Ops :=
  [.add 20 7 5,.add 21 q 5,.add 22 6 5,.const 23 0,.const 24 1]

private def scanVector (q : Fin 256) : Text := .seq (block (startVector q)) normScan

private theorem start_vector {a : Input} {w : Window} {m : Memory} {p : ℕ}
    (reg : Fin 256) (high : 24 < reg.val) (input : UpdateRegs a w m) (ptr : m reg.val = p)
    (hi : 256 < w.hi) (pr : p ≤ w.hi) (nr : a.n ≤ w.hi) :
    Path w ({20,21,22,23,24}:Finset ℕ) (block (startVector reg)) m 5
      (NormState p 2 a.n Ratio.zero) := by
  obtain ⟨one,zero,two,dim,len,old,new⟩ := input
  have rw := reg.isLt
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := addressWord w (n := 2) (by omega)
  have wn := addressWord w nr
  have wp := addressWord w pr
  have ne21 : reg.val ≠ 20 := by omega
  apply Path.block (paid := by simp [startVector])
  · unfold startVector; candidate_eval
  · unfold startVector; candidate_eval
  · unfold startVector NormState Ratio.zero; candidate_eval

private def vectorRatio {n : ℕ} (v : Vec n) := (List.ofFn v).foldl Ratio.keepMax Ratio.zero

private theorem scan_vector {a : Input} {w : Window} {m : Memory} (v : Vec a.n) {p : ℕ}
    (reg : Fin 256) (high : 24 < reg.val) (input : UpdateRegs a w m) (ptr : m reg.val = p)
    (lo : 257 ≤ p) (room : p+2*a.n ≤ w.hi)
    (read : ReadWords m p (wordsV v)) (hw : ∀ z ∈ wordsV v, bits z ≤ payloadBits a)
    (bound : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w scanScratch (scanVector reg) m (16*a.n+8)
      (fun u => u 23 = (vectorRatio v).num ∧ u 24 = (vectorRatio v).den ∧
        (vectorRatio v).small (payloadBits a)) := by
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  obtain ⟨u,k,start,hk,fu,st⟩ := start_vector reg high input ptr ctlHi (by omega) (by omega)
  let qs := List.ofFn v
  have eq : qs.length = a.n := List.length_ofFn
  have src := (vector_coordinates v read).keep fu (by intro i _; simp; omega)
  have words (x : ℚ) (hx : x ∈ qs) : (Ratio.ofRat x).small (payloadBits a) := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact word_vec_rat v hw j
  obtain ⟨z,j,scan,hj,fz,out⟩ := norm_scan qs _ (eq.symm ▸ st) lo ctlHi
    (by rw [eq]; intro i hi; omega) (by omega) (by rw [eq]; omega) src (Ratio.small_zero _) words bound
  rw [eq] at hj
  exact ⟨z,k+j,start.seq scan,by omega,(fu.mono (by decide)).trans (fz.mono (Finset.subset_insert ..)),out⟩

private def saveIncumbentRatio : Ops := [.add 14 23 5,.add 15 24 5]
private def nonzeroProposal : Ops := [.mul 29 23 23]
private def assessUpdate : Text := .seq (block updateSetup) (.seq (scanVector 38)
  (.seq (block saveIncumbentRatio) (.seq (scanVector 39) (.seq (block compareWinner) (block nonzeroProposal)))))

private theorem update_regs_keep {a : Input} {w : Window} {m u : Memory} {d : Finset ℕ}
    (data : UpdateRegs a w m) (frame : SameOutside d m u)
    (clear : Disjoint d {4,5,6,7,9,38,39}) : UpdateRegs a w u := by
  have get (i : ℕ) (h : i ∈ ({4,5,6,7,9,38,39}:Finset ℕ)) : u i = m i :=
    frame i (fun hi => Finset.disjoint_left.mp clear hi h)
  exact ⟨(get 4 (by decide)).trans data.one,(get 5 (by decide)).trans data.zero,
    (get 6 (by decide)).trans data.two,(get 7 (by decide)).trans data.dim,
    (get 9 (by decide)).trans data.len,(get 38 (by decide)).trans data.incumbent,
    (get 39 (by decide)).trans data.proposed⟩

private theorem save_ratio {w : Window} {m : Memory} {T : ℕ} (r : Ratio)
    (num : m 23 = r.num) (den : m 24 = r.den) (zero : m 5 = 0)
    (hi : 256 < w.hi) (rz : r.small T) (width : 4*T+1 ≤ (w.env 0).width) :
    Path w ({14,15}:Finset ℕ) (block saveIncumbentRatio) m 2 (fun u => u 14 = r.num ∧ u 15 = r.den) := by
  have wn := expWord rz.1 (show T+1 ≤ (w.env 0).width by omega)
  have wd := expWord (z := (r.den:ℤ)) rz.2 (show T+1 ≤ (w.env 0).width by omega)
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.block (paid := by decide)
  · unfold saveIncumbentRatio; candidate_eval
  · unfold saveIncumbentRatio; candidate_eval
  · unfold saveIncumbentRatio; candidate_eval

private theorem square_register {w : Window} {m : Memory} {z : ℤ} (num : m 23 = z)
    (hi : 256 < w.hi) (word : bits z ≤ (w.env 0).width) :
    Path w ({29}:Finset ℕ) (block nonzeroProposal) m 1 (fun u => u 29 = z*z) := by
  apply Path.block (paid := by decide)
  · unfold nonzeroProposal; candidate_eval
  · unfold nonzeroProposal; candidate_eval
  · unfold nonzeroProposal; candidate_eval

private theorem proposal_nonzero {a : Input} {w : Window} {m : Memory} (v : Vec a.n)
    (num : m 23 = (vectorRatio v).num) (hi : 256 < w.hi)
    (vw : (vectorRatio v).small (payloadBits a)) (width : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w ({29}:Finset ℕ) (block nonzeroProposal) m 1
      (fun u => (0 < u 29 ↔ v ≠ 0) ∧ bits (u 29) ≤ (w.env 0).width) := by
  let r := vectorRatio v
  have b : payloadBits a+1 ≤ (w.env 0).width := by omega
  obtain ⟨u,k,run,hk,f,shape⟩ := square_register num hi (expWord vw.1 b)
  have value : r.value = infNorm v := norm_of_vector v
  have positive : 0 < |(r.num:ℝ)| ↔ v ≠ 0 := by
    rw [← infNorm_pos_iff,← value]
    unfold Ratio.value
    have den : (0:ℝ) < r.den := by exact_mod_cast r.positive
    rw [div_pos_iff_of_pos_right den]
  have rW : (r.num*r.num).natAbs ≤ 2^(2*payloadBits a) := by
    rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_le_mul vw.1 vw.1
  refine ⟨u,k,run,hk,f,?_,?_⟩
  · rw [shape]
    change 0 < r.num*r.num ↔ _
    rw [← positive, abs_pos, ← pow_two, sq_pos_iff]
    exact_mod_cast (Iff.rfl : r.num ≠ 0 ↔ r.num ≠ 0)
  · rw [shape]
    exact expWord rW (by omega)

private def assessmentCells : Finset ℕ := Finset.Ico 5 41 ∪ {256}
private def comparisonCells : Finset ℕ := Finset.Ico 14 30 ∪ {256}

private theorem assess_update {a : Input} {w : Window} {m : Memory} (b : Candidate a.B) (v : Vec a.n)
    (data : PacketData w (updateWords a b v) m) (one : m 4 = 1)
    (words : ∀ z ∈ updateWords a b v, bits z ≤ payloadBits a) (word : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w assessmentCells assessUpdate m (32*a.n+38)
      (fun u => PacketData w (updateWords a b v) u ∧ UpdateRegs a w u ∧ u 40 = incumbentAt w a ∧
        (0 < u 28 ↔ infNorm v < infNorm b.val) ∧ bits (u 28) ≤ (w.env 0).width ∧
        (0 < u 29 ↔ v ≠ 0) ∧ bits (u 29) ≤ (w.env 0).width) := by
  let s := incumbentAt w a
  let p := proposedAt w a
  have full : p+2*a.n ≤ w.hi := update_room data
  have above := w.above
  have sp : 257 ≤ s := by unfold s incumbentAt; omega
  have pp : 257 ≤ p := by unfold p proposedAt; omega
  have so : s+2*a.n ≤ w.hi := by unfold p proposedAt at full; omega
  have cap : 256 < w.hi := by omega
  have firstW (z : ℤ) (hz : z ∈ wordsV b.val) : bits z ≤ payloadBits a :=
    words _ (List.mem_append_left _ (List.mem_append_right _ hz))
  have secondW (z : ℤ) (hz : z ∈ wordsV v) : bits z ≤ payloadBits a :=
    words _ (List.mem_append_right _ hz)
  obtain ⟨u,k,init,hk,fu,regs0,sel⟩ := setup_update data one
  have in0 := keep_packet data fu (by decide)
  obtain ⟨t,l,first,hl,ft,tn,td,ts⟩ := scan_vector b.val 38 (by decide) regs0 regs0.incumbent
    sp so (read_update_old in0) firstW word
  let score0 := vectorRatio b.val
  have keep0 := update_regs_keep regs0 ft (by decide)
  obtain ⟨u',j,save,hj,fs,storedN,storedD⟩ := save_ratio score0 tn td keep0.zero cap ts word
  have live := update_regs_keep keep0 fs (by decide)
  have frames := (ft.mono (by decide : scanScratch ⊆ comparisonCells)).trans (fs.mono (by decide))
  have in1 := keep_packet in0 frames (by decide)
  obtain ⟨z,e,second,he,fz,zn,zd,zs⟩ := scan_vector v 39 (by decide) live live.proposed pp full
    (read_update_new in1) secondW word
  let score1 := vectorRatio v
  have regs1 := update_regs_keep live fz (by decide)
  obtain ⟨z',f,cmp,hf,fCmp,test⟩ := compare_winner ((fz 14 (by decide)).trans storedN)
    ((fz 15 (by decide)).trans storedD) zn zd regs1.zero cap ts zs word
  obtain ⟨y,g,nonzero,hg,fy,pass,good⟩ := proposal_nonzero v ((fCmp 23 (by decide)).trans zn) cap zs word
  have later := (fz.mono (by decide : scanScratch ⊆ comparisonCells)).trans
    ((fCmp.mono (by decide : ({25,26,28,29}:Finset ℕ) ⊆ comparisonCells)).trans (fy.mono (by decide)))
  have total := (fu.mono (by decide : updateSetupCells ⊆ assessmentCells)).trans
    ((frames.trans later).mono (by decide : comparisonCells ⊆ assessmentCells))
  have stable := (frames.trans later) 40 (by decide)
  have result : y 28 = score0.test score1 := (fy 28 (by decide)).trans test
  have latest := update_regs_keep (update_regs_keep regs1 fCmp (by decide)) fy (by decide)
  refine ⟨y,k+(l+(j+(e+(f+g)))),init.seq (first.seq (save.seq (second.seq (cmp.seq nonzero)))),by omega,
    total,keep_packet data total (by decide),latest,stable.trans sel,?_,?_,pass,good⟩
  · rw [result,Ratio.test_pos]
    exact Iff.of_eq (congrArg₂ (fun x y : ℝ => x<y) (norm_of_vector v) (norm_of_vector b.val))
  · rw [result]
    exact expWord (Ratio.test_bound ts zs) word

private def memberBudget (a : Input) := 10^50*a.X^64

/-- Entry registers and the return bit of the exact integer-preimage test.
The test reads the original matrix and proposal and keeps the entire input
packet readable on the same execution. -/
def MembershipKernel (text : Text) : Prop :=
  ∀ (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory),
    sized w a 2 (updateWords a b v) →
    (∀ z ∈ updateWords a b v, bits z ≤ payloadBits a) →
    PacketData w (updateWords a b v) m → UpdateRegs a w m →
    m 40 = incumbentAt w a → v ≠ 0 → infNorm v < infNorm b.val →
    Path w (footprint w) text m (memberBudget a) (fun u =>
      PacketData w (updateWords a b v) u ∧ UpdateRegs a w u ∧
      u 40 = incumbentAt w a ∧ u 41 = if v ∈ lattice a.B then 1 else 0)

private def takeProposal : Ops := [.add 40 39 5]
private def afterMember : Text := .ifPos 41 (block takeProposal) .skip
private def ifMember (text : Text) : Text := .seq text afterMember
private def ifNonzero (text : Text) : Text := .ifPos 29 (ifMember text) .skip
private def preferProposal (text : Text) : Text := .ifPos 28 (ifNonzero text) .skip

private def accepted (a : Input) (b : Candidate a.B) (v : Vec a.n) : Prop :=
  infNorm v < infNorm b.val ∧ v ≠ 0 ∧ v ∈ lattice a.B

private def selectedAt (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) :=
  if accepted a b v then proposedAt w a else incumbentAt w a
private def selectedWords (a : Input) (b : Candidate a.B) (v : Vec a.n) :=
  if accepted a b v then wordsV v else wordsV b.val

private def Chosen (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory) :=
  PacketData w (updateWords a b v) m ∧ UpdateRegs a w m ∧ m 40 = selectedAt a w b v

private theorem ctrl_frame {w : Window} (m : Memory) :
    SameOutside (footprint w) m (m.update ctl 1) :=
  (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide)) 1

private theorem Chosen.transfer {a : Input} {w : Window} {b : Candidate a.B} {v : Vec a.n} {m : Memory}
    (post : Chosen a w b v m) : Chosen a w b v (m.update ctl 1) := by
  obtain ⟨data,regs,ptr⟩ := post
  have f : SameOutside ({256}:Finset ℕ) m (m.update ctl 1) :=
    (SameOutside.refl _ _).update (by decide) _
  exact ⟨keep_packet data f (by decide),update_regs_keep regs f (by decide),(f 40 (by decide)).trans ptr⟩

private theorem membership_return {a : Input} {w : Window} {b : Candidate a.B} {v : Vec a.n} {m : Memory}
    (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (prior : m 40 = incumbentAt w a) (tag : m 41 = if v ∈ lattice a.B then 1 else 0)
    (short : infNorm v < infNorm b.val) (nonzero : v ≠ 0) :
    Path w (footprint w) afterMember m 3 (Chosen a w b v) := by
  have room := update_room data
  have above := w.above
  have rr : 257 ≤ proposedAt w a := by unfold proposedAt incumbentAt; omega
  have bf : ctl < w.hi := by rw [ctl_eq]; omega
  by_cases yes : v ∈ lattice a.B
  · have flag : m 41 = 1 := by rw [tag,ite_eq_left yes]
    have receive : Path w ({40}:Finset ℕ) (block takeProposal) m 1 (fun u => u 40 = proposedAt w a) := by
      have src := regs.proposed
      have zero := regs.zero
      have ptr := addressWord w (show proposedAt w a ≤ w.hi by omega)
      have z : bits 0 ≤ (w.env 0).width := Nat.zero_le _
      have hi : 256 < w.hi := bf
      apply Path.block (paid := by decide)
      · unfold takeProposal; candidate_eval
      · unfold takeProposal; candidate_eval
      · unfold takeProposal; candidate_eval
    obtain ⟨u,k,run,hk,fr,out⟩ := receive
    have fg : bits (m 41) ≤ (w.env 0).width := by rw [flag]; exact addressWord w (n := 1) (by omega)
    have sub : ({40}:Finset ℕ) ⊆ footprint w := fun _ h => Finset.mem_union_left _ ((by decide : ({40}:Finset ℕ) ⊆ Finset.range 258) h)
    refine ⟨u,1+k,Steps.ifTrue (r := 41) (by simp [flag]) bf fg run,by omega,fr.mono sub,
      keep_packet data fr (by decide),update_regs_keep regs fr (by decide),?_⟩
    simpa [selectedAt,accepted,short,nonzero,yes] using out
  · have flag : m 41 = 0 := by rw [tag,ite_eq_right yes]
    have fg : bits (m 41) ≤ (w.env 0).width := by rw [flag]; exact Nat.zero_le _
    refine ⟨_,3,Steps.ifFalse (r := 41) (a := block takeProposal) (by simp [flag]) bf fg (Steps.skip _ _),
      le_rfl,ctrl_frame _,Chosen.transfer ⟨data,regs,?_⟩⟩
    simpa [selectedAt,accepted,short,nonzero,yes] using prior

private theorem selection_update {text : Text} (kernel : MembershipKernel text)
    {a : Input} {w : Window} {b : Candidate a.B} {v : Vec a.n} {m : Memory}
    (size : sized w a 2 (updateWords a b v))
    (words : ∀ z ∈ updateWords a b v, bits z ≤ payloadBits a)
    (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (prior : m 40 = incumbentAt w a)
    (short : 0 < m 28 ↔ infNorm v < infNorm b.val) (word28 : bits (m 28) ≤ (w.env 0).width)
    (nonzero : 0 < m 29 ↔ v ≠ 0) (word29 : bits (m 29) ≤ (w.env 0).width) :
    Path w (footprint w) (preferProposal text) m (memberBudget a+5) (Chosen a w b v) := by
  have rr := data.room
  have above := w.above
  have hi : ctl < w.hi := by rw [ctl_eq]; omega
  by_cases better : infNorm v < infNorm b.val
  · have yes : 0 < m 28 := short.mpr better
    by_cases nv : v ≠ 0
    · obtain ⟨u,k,run,hk,fu,packet,ur,ptr,tag⟩ :=
        kernel a w b v m size words data regs prior nv better
      obtain ⟨z,j,test,hj,fr,out⟩ := membership_return packet ur ptr tag better nv
      have cnt : 1+(1+(k+j)) ≤ memberBudget a+5 := by omega
      exact ⟨z,_,Steps.ifTrue (r := 28) yes hi word28
        (Steps.ifTrue (r := 29) (nonzero.mpr nv) hi word29 (run.seq test)),cnt,fu.trans fr,out⟩
    · have no : ¬0 < m 29 := nonzero.not.mpr nv
      have post : Chosen a w b v m := ⟨data,regs,by simpa [selectedAt,accepted,better,nv] using prior⟩
      exact ⟨_,4,Steps.ifTrue (r := 28) yes hi word28
        (Steps.ifFalse (r := 29) no hi word29 (Steps.skip _ _)),by omega,ctrl_frame _,post.transfer⟩
  · have no : ¬0 < m 28 := short.not.mpr better
    have post : Chosen a w b v m := ⟨data,regs,by simpa [selectedAt,accepted,better] using prior⟩
    exact ⟨_,3,Steps.ifFalse (r := 28) no hi word28 (Steps.skip _ _),by omega,ctrl_frame _,post.transfer⟩

private def prepareResult : Ops := [.add 30 40 5,.add 31 0 4,.add 32 9 5,.add 36 9 5]
private def publishUpdate : Text := .seq (block prepareResult) (.seq copyWords (block closePacket))

/-- The update code compares before invoking the integer-preimage test, and
reads the retained vector from the original packet on either branch. -/
def updateCodeWith (memberText : Text) : Text :=
  .seq assessUpdate (.seq (preferProposal memberText) publishUpdate)

def candidateCode (memberText : Text) : Text := codeWith (updateCodeWith memberText)

private theorem prepare_result {a : Input} {w : Window} {m : Memory} {p : ℕ}
    (data : UpdateRegs a w m) (ptr : m 0 = w.ptr) (src : m 40 = p)
    (lo : w.ptr ≤ p) (size : p+2*a.n ≤ w.hi) :
    Path w ({30,31,32,36}:Finset ℕ) (block prepareResult) m 4
      (fun u => u 36 = (2*a.n:ℕ) ∧ CopyState p (w.ptr+1) (2*a.n) u) := by
  have above := w.above
  have pW := addressWord w (show p ≤ w.hi by omega)
  have cap := addressWord w (show w.ptr ≤ w.hi by omega)
  have wlen := addressWord w (show 2*a.n ≤ w.hi by omega)
  have len := data.len
  have one := data.one
  have zero := data.zero
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have w2n : bits (2*(a.n:ℤ)) ≤ (w.env 0).width := by exact_mod_cast wlen
  apply Path.block (paid := by decide)
  · unfold prepareResult; candidate_eval
  · unfold prepareResult; candidate_eval
  · unfold prepareResult CopyState; candidate_eval

private theorem publish_update {a : Input} {w : Window} {m : Memory} {b : Candidate a.B} {v : Vec a.n}
    (selected : Chosen a w b v m) (width : ∀ z ∈ updateWords a b v, bits z ≤ payloadBits a)
    (word : 4*payloadBits a+1 ≤ (w.env 0).width) :
    Path w (footprint w) publishUpdate m (16*a.n+11) (PacketData w (selectedWords a b v)) := by
  let p := selectedAt a w b v
  let xs := selectedWords a b v
  obtain ⟨data,regs,chosen⟩ := selected
  have ls : xs.length = 2*a.n := by
    unfold xs selectedWords
    split <;> exact vec_word_count _
  have room := update_room data
  have above := w.above
  have bOld : p = incumbentAt w a ∨ p = proposedAt w a := by unfold p selectedAt; split <;> simp
  have pp : w.ptr+1 ≤ p := by
    rcases bOld with h|h <;> rw [h] <;> simp only [proposedAt,incumbentAt] <;> omega
  have fits : p+2*a.n ≤ w.hi := by
    rcases bOld with h|h
    · unfold proposedAt at room
      omega
    · omega
  have read : ReadWords m p xs := by
    unfold p xs selectedAt selectedWords
    split_ifs
    · exact read_update_new data
    · exact read_update_old data
  have words (z : ℤ) (h : z ∈ xs) : bits z ≤ (w.env 0).width := by
    apply Nat.le_trans _ (show payloadBits a ≤ (w.env 0).width by omega)
    apply width z
    unfold xs selectedWords at h
    split at h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  obtain ⟨u,k,start,hk,fu,len,cs⟩ := prepare_result regs data.base chosen (by omega) fits
  have seed : CopyState p (w.ptr+1) xs.length u := ls.symm ▸ cs
  have rd : ReadWords u p xs := by
    intro i hi
    rw [fu _ (by simp; omega)]
    exact read i hi
  obtain ⟨y,j,loop,hj,fy,kept⟩ := word_loop xs seed (by omega) pp (by rw [ls]; exact fits) rd words
  have finish (r : ℕ) (hr : r ≤ 4) : y r = m r :=
    (fy r (by simp [copyCells,copyScratch]; omega)).trans (fu r (by simp; omega))
  have len' : y 36 = xs.length := by
    rw [fy 36 (by simp [copyCells,copyScratch]; omega),ls]
    exact len
  obtain ⟨z,l,pub,hl,fz,out⟩ := packet_close xs ((finish 0 (by decide)).trans data.base) ((finish 1 (by decide)).trans data.brkReg)
    ((finish 2 (by decide)).trans data.top) ((finish 4 (by decide)).trans regs.one) len'
    (by rw [ls]; omega) kept
  have f1 : ({30,31,32,36}:Finset ℕ) ⊆ footprint w :=
    fun _ h => Finset.mem_union_left _ ((by decide : ({30,31,32,36}:Finset ℕ) ⊆ Finset.range 258) h)
  have f2 : copyCells (w.ptr+1) xs.length ⊆ footprint w :=
    copy_frame (by rw [ls]; omega) (by omega)
  exact ⟨z,k+(j+l),start.seq (loop.seq pub),by rw [ls] at hj; omega,
    (fu.mono f1).trans ((fy.mono f2).trans fz),out⟩

private def updateFuel (a : Input) := memberBudget a + 48*a.n+58

private theorem update_fuel_paid (a : Input) : updateFuel a ≤ overhead a.n a.S := by
  have h := a.positive
  have dim : a.n ≤ a.X := by unfold Input.X; omega
  have ex : a.n ≤ a.X^64 := dim.trans (Nat.le_self_pow (by decide) _)
  have one : 1 ≤ a.X^64 := Nat.one_le_pow _ _ h
  have enough : updateFuel a ≤ (10^50+106)*a.X^64 := by
    unfold updateFuel memberBudget
    rw [Nat.add_mul]
    omega
  change updateFuel a ≤ 10^60*a.X^128
  exact enough.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right h (by decide)))

private theorem update_path {text : Text} (member : MembershipKernel text)
    (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory)
    (size : sized w a 2 (updateWords a b v)) (data : PacketData w (updateWords a b v) m)
    (words : ∀ z ∈ updateWords a b v, bits z ≤ payloadBits a) :
    Path w (footprint w) (candidateCode text) m (updateFuel a) (PacketData w (selectedWords a b v)) := by
  have above := w.above
  have room := update_room data
  have keep := data.room
  have hl : w.ptr+1 < w.hi := by rw [update_word_count] at keep; omega
  have hi : ctl < w.hi := by rw [ctl_eq]; omega
  have tt : m (w.ptr+1) = 1 := by simpa [updateWords,updatePrefix] using data.word 0 (by simp [updateWords,updatePrefix])
  have tagW : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  obtain ⟨u,k,mode,hk,fu,flag,one⟩ := mode_read data.base tt hl tagW
  have input := keep_packet data fu (by decide)
  have wW := comparison_width a size.2
  obtain ⟨z,j,assess,hj,fz,dat,regs,sel,short,w28,nzero,w29⟩ := assess_update b v input one words wW
  obtain ⟨x,l,choose,hl',fx,chosen⟩ := selection_update member size words dat regs sel short w28 nzero w29
  obtain ⟨y,i,publish,hi',fy,post⟩ := publish_update chosen words wW
  have initial : ({3,4}:Finset ℕ) ⊆ footprint w :=
    fun _ h => Finset.mem_union_left _ ((by decide : ({3,4}:Finset ℕ) ⊆ Finset.range 258) h)
  have middle : assessmentCells ⊆ footprint w :=
    fun _ h => Finset.mem_union_left _ ((by decide : assessmentCells ⊆ Finset.range 258) h)
  have pos : 0 < u 3 := by simp [flag]
  have guardWord : bits (u 3) ≤ (w.env 0).width := flag ▸ tagW
  have run := Steps.ifTrue (r := 3) (b := seedCode) pos hi guardWord (assess.seq (choose.seq publish))
  refine ⟨y,k+(1+(j+(l+i))),mode.seq run,?_,
    (fu.mono initial).trans ((fz.mono middle).trans (fx.trans fy)),post⟩
  unfold updateFuel
  omega

private def updatePort (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) :=
  wire a w 2 (updateWords a b v) (fun r : Candidate a.B => wordsV r.val)
    (costed (overhead a.n a.S) (Model.update b v))

private def updateRealization {text : Text} (member : MembershipKernel text)
    (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n)
    (words : ∀ z ∈ updateWords a b v, bits z ≤ payloadBits a) :
    Realization (candidateCode text) (updatePort a w b v) w
      (fun _ => selectedWords a b v) (fun _ => overhead a.n a.S) where
  ceiling := updateFuel a
  paths m h := by
    obtain ⟨_,l,hs,hm⟩ := h
    obtain ⟨u,k,exec,hk,fr,post⟩ := update_path member a w b v m hs (packetData ⟨l,hm⟩) words
    refine ⟨u,k,exec,hk,?_⟩
    intro _ F hf
    exact ⟨replaceSlice hf (fun _ h => packet_domain h.2) fr post.packet,hk.trans (update_fuel_paid a)⟩

private theorem update_model (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n)
    (x : (updatePort a w b v).In) :
    (updatePort a w b v).model x = costed (overhead a.n a.S) (selectedWords a b v) := by
  unfold updatePort wire
  dsimp only
  have e : wordsV (Model.update b v).val = selectedWords a b v := by
    unfold selectedWords accepted
    have e := update_words_if a b v
    by_cases h : infNorm v < infNorm b.val ∧ v ≠ 0 ∧ v ∈ lattice a.B
    · simpa only [ite_eq_left h] using e
    · simpa only [ite_eq_right h] using e
  simp [mapC,costed,Comp.pay,Comp.bind_assoc,e]

private def certified (s : Image) {text : Text} (member : MembershipKernel text)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window)
    (q : Request a .candidate) (hc : s.available r q w) :
    {c : Certificate (candidateCode text) (protocol r sm a w q) // ∀ L, Contract c w L} := by
  cases q with
  | seed =>
    have root : w = rootWindow a := hc.1.1
    subst w
    exact ⟨seedCertificate (updateCodeWith text) r sm a,seedContract (updateCodeWith text) r sm a⟩
  | update b v =>
    have words : ∀ z ∈ updateWords a b v, bits z ≤ payloadBits a := hc.1.2.2
    let run := updateRealization member a w b v words
    exact ⟨run.certificate,fun L => run.contract L (update_model a w b v) (packet_unique w)⟩

def localCertificateWith (s : Image) {text : Text} (member : MembershipKernel text) :
    CodeCert s .candidate (candidateCode text) :=
  fun r sm a w q hc => (certified s member r sm a w q hc).1

namespace IntegerPreimage
open Matrix Polynomial
open scoped Matrix BigOperators

/-- The integer coefficients of the adjugate are accumulated without division.
At stage k the usual trace recurrence is multiplied by k!. -/
def scaledAdj {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | k+1 =>
    let H := A * scaledAdj A k
    ((k+1 : ℕ) : R) • H - H.trace • 1

private def elementary {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n)) : ℝ[X] :=
  ∏ i ∈ s, (1 + C (x i) * X)

private theorem elementary_zero {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n)) :
    (elementary x s).coeff 0 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [elementary]
  | insert i s hi ih =>
    simp [elementary,Finset.prod_insert hi,Polynomial.mul_coeff_zero] at ih ⊢
    exact ih

private theorem elementary_insert {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n))
    (i : Fin n) (hi : i ∉ s) (k : ℕ) :
    (elementary x (insert i s)).coeff (k+1) =
      (elementary x s).coeff (k+1) + x i * (elementary x s).coeff k := by
  unfold elementary
  rw [Finset.prod_insert hi,add_mul,one_mul,coeff_add,mul_assoc,coeff_C_mul,coeff_X_mul]

private theorem elementary_degree {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n)) :
    (elementary x s).natDegree ≤ s.card := by
  unfold elementary
  calc
    _ ≤ ∑ i ∈ s, (1+C (x i)*X).natDegree := Polynomial.natDegree_prod_le s _
    _ ≤ ∑ _ ∈ s, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      have h : (C (x i)*X).natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simp)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) h)
    _ = s.card := by simp

private theorem elementary_top {n : ℕ} (x : Fin n → ℝ) (s : Finset (Fin n)) :
    (elementary x s).coeff s.card = ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp [elementary]
  | insert i s hi ih =>
    have dz : (elementary x s).coeff (s.card+1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((elementary_degree x s).trans_lt (by omega))
    rw [Finset.card_insert_of_notMem hi,elementary_insert x s i hi,Finset.prod_insert hi,dz,zero_add,ih]

private theorem elementary_erase {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    (elementary x Finset.univ).coeff (k+1) =
      (elementary x (Finset.univ.erase i)).coeff (k+1) +
      x i * (elementary x (Finset.univ.erase i)).coeff k := by
  simpa only [Finset.insert_erase (Finset.mem_univ i)] using
    elementary_insert x (Finset.univ.erase i) i (Finset.notMem_erase i _) k

private theorem elementary_weighted {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    ∑ i, x i * (elementary x (Finset.univ.erase i)).coeff k =
      (elementary x Finset.univ).coeff (k+1) * (k+1) := by
  calc
    _ = (derivative (elementary x Finset.univ)).coeff k := by
      unfold elementary
      rw [Polynomial.derivative_prod_finset]
      let coefficient : ℝ[X] →+ ℝ := {
        toFun := fun p => p.coeff k
        map_zero' := by simp
        map_add' := fun p q => coeff_add p q k }
      change _ = coefficient (∑ j : Fin n,
        (∏ i ∈ Finset.univ.erase j, (1+C (x i)*X)) * derivative (1+C (x j)*X))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change _ = ((_ : ℝ[X]) * derivative (1+C (x i)*X)).coeff k
      rw [show derivative (1+C (x i)*X) = C (x i) by simp, coeff_mul_C]
      exact mul_comm ..
    _ = _ := coeff_derivative _ _

private def signedFactorial (k : ℕ) : ℝ := (-1)^k * k.factorial

private theorem signedFactorial_succ (k : ℕ) :
    signedFactorial (k+1) = -((k:ℝ)+1) * signedFactorial k := by
  simp [signedFactorial,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  ring

private theorem scaled_diagonal {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    scaledAdj (Matrix.diagonal x) k = Matrix.diagonal (fun i =>
      signedFactorial k * (elementary x (Finset.univ.erase i)).coeff k) := by
  induction k with
  | zero =>
    simp only [scaledAdj,signedFactorial,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul,elementary_zero,
      Matrix.diagonal_one]
  | succ k ih =>
    rw [scaledAdj,ih,Matrix.diagonal_mul_diagonal',Matrix.trace_diagonal,← Matrix.diagonal_one,
      ← Matrix.diagonal_smul,← Matrix.diagonal_smul]
    have sub (f g : Fin n → ℝ) :
        Matrix.diagonal f - Matrix.diagonal g = Matrix.diagonal (f-g) :=
      Matrix.diagonal_sub f g
    rw [sub]
    congr 1
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
    have h : (∑ j, x j * (signedFactorial k * (elementary x (Finset.univ.erase j)).coeff k)) =
        signedFactorial k * ∑ j, x j * (elementary x (Finset.univ.erase j)).coeff k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h,elementary_weighted,elementary_erase x i k,signedFactorial_succ]
    ring

private theorem scaled_diag_product {n : ℕ} (x : Fin n → ℝ) :
    Matrix.diagonal x * scaledAdj (Matrix.diagonal x) (n-1) =
      (signedFactorial (n-1) * ∏ i, x i) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [scaled_diagonal,Matrix.diagonal_mul_diagonal',← Matrix.diagonal_one,← Matrix.diagonal_smul]
  congr 1
  funext i
  have top : (Finset.univ.erase i).card = n-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  have co : (elementary x (Finset.univ.erase i)).coeff (n-1) = ∏ j ∈ Finset.univ.erase i, x j := by
    rw [← top]
    exact elementary_top x _
  have prod : x i*(∏ j ∈ Finset.univ.erase i, x j) = ∏ j, x j := by
    rw [← Finset.prod_insert (Finset.notMem_erase i _),Finset.insert_erase (Finset.mem_univ i)]
  simp only [Pi.smul_apply, Pi.one_apply,smul_eq_mul,co,mul_one]
  rw [← prod]
  ring

private theorem trace_conjugate {n : ℕ} (u : unitary (Matrix (Fin n) (Fin n) ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (Unitary.conjStarAlgAut ℝ _ u A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]

private theorem scaled_conjugate {n : ℕ} (u : unitary (Matrix (Fin n) (Fin n) ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    scaledAdj (Unitary.conjStarAlgAut ℝ _ u A) k =
      Unitary.conjStarAlgAut ℝ _ u (scaledAdj A k) := by
  induction k with
  | zero => simp [scaledAdj]
  | succ k ih =>
    simp only [scaledAdj,ih,map_sub,map_smul,map_one,← map_mul,trace_conjugate]

theorem scaled_hermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hd : A.det ≠ 0) (_hn : 0 < n) :
    ∃ d : ℝ, d ≠ 0 ∧ A * scaledAdj A (n-1) = d • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let values := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  have map : A = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal values) := by
    simpa only [RCLike.ofReal_real_eq_id,Function.id_comp,U,values] using hA.spectral_theorem
  have pr : ∏ i, values i ≠ 0 := by
    have e : A.det = ∏ i, values i := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq,values] using hA.det_eq_prod_eigenvalues
    rwa [← e]
  have f : signedFactorial (n-1) ≠ 0 := by unfold signedFactorial; positivity
  refine ⟨_,mul_ne_zero f pr,?_⟩
  rw [map,scaled_conjugate,← map_mul,scaled_diag_product values,map_smul,map_one]

private theorem trace_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    (A.map f).trace = f A.trace := by simp [Matrix.trace,Matrix.diag,map_sum]

private theorem scaled_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (scaledAdj A k).map f = scaledAdj (A.map f) k := by
  induction k with
  | zero => simp [scaledAdj,Matrix.map_one]
  | succ k ih =>
    simp only [scaledAdj,Matrix.map_sub f f.map_sub,Matrix.map_smul' _ _ _ f.map_mul,Matrix.map_mul (f := f),
      Matrix.map_one f (map_zero f) (map_one f),ih,map_natCast,← trace_map]

private def gram {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) := Cᵀ * C

private def scaleFactor {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) :=
  let G := gram C
  (G * scaledAdj G (n-1)) ⟨0,hn⟩ ⟨0,hn⟩

private theorem scaled_gram {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (hC : C.det ≠ 0) (hn : 0 < n) :
    scaleFactor C hn ≠ 0 ∧
      gram C * scaledAdj (gram C) (n-1) = scaleFactor C hn • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  let f := Int.castRingHom ℝ
  let M := (C.map f)
  let G := gram C
  have tr : Cᵀ.map f = Mᴴ := by
    ext i j
    simp [M,Matrix.conjTranspose_apply]
  have mapG : G.map f = Mᴴ*M := by
    rw [show G = Cᵀ*C from rfl,Matrix.map_mul (f := f),tr]
  have hG : (G.map f).IsHermitian := by
    rw [mapG]
    exact Matrix.isHermitian_conjTranspose_mul_self _
  have detM : M.det ≠ 0 := by
    change (f.mapMatrix C).det ≠ 0
    rw [← f.map_det]
    change (C.det : ℝ) ≠ 0
    exact_mod_cast hC
  have detG : (G.map f).det ≠ 0 := by
    rw [mapG,Matrix.det_mul,Matrix.det_conjTranspose]
    exact mul_ne_zero (star_ne_zero.mpr detM) detM
  obtain ⟨d,hd,h⟩ := scaled_hermitian (G.map f) hG detG hn
  have e : (G * scaledAdj G (n-1)).map f = d • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.map_mul (f := f),scaled_map]
    exact h
  let z : Fin n := ⟨0,hn⟩
  have dd : (scaleFactor C hn : ℝ) = d := by
    have h0 := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B z z) e
    simpa [Matrix.smul_apply,z,scaleFactor,G,f] using h0
  refine ⟨fun z => hd (by simpa [z] using dd.symm),?_⟩
  ext i j
  have h0 := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) e
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,mul_one,smul_eq_mul]
    exact_mod_cast (show ((G * scaledAdj G (n-1)) i i : ℝ) = scaleFactor C hn by simpa [Matrix.smul_apply,f,← dd] using h0)
  · simp only [Matrix.smul_apply,Matrix.one_apply_ne h,smul_eq_mul,mul_zero]
    exact_mod_cast (show ((G * scaledAdj G (n-1)) i j : ℝ) = 0 by simpa [Matrix.smul_apply,f,h] using h0)

private theorem mul_vec_injective {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (h : C.det ≠ 0) :
    Function.Injective C.mulVec := by
  intro a b hab
  have e := congrArg C.adjugate.mulVec hab
  simp only [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at e
  funext i
  exact mul_left_cancel₀ h (congrFun e i)

private def numerator {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) :=
  let G := gram C
  (scaledAdj G (n-1)).mulVec (Cᵀ.mulVec y)

/-- Divisibility by the same nonzero scalar in every row is exactly
integer-preimage existence. The runtime test can use integer remainders. -/
theorem integer_preimage {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ)
    (hC : C.det ≠ 0) (hn : 0 < n) :
    (∀ i, scaleFactor C hn ∣ numerator C y i) ↔ ∃ z : Fin n → ℤ, C.mulVec z = y := by
  let G := gram C
  let d := scaleFactor C hn
  let den := Cᵀ.mulVec y
  let x := numerator C y
  obtain ⟨hd,hs⟩ := scaled_gram C hC hn
  have inj₁ := mul_vec_injective Cᵀ (by rwa [Matrix.det_transpose])
  have inj₂ := mul_vec_injective G (by unfold G gram; rw [Matrix.det_mul,Matrix.det_transpose]; exact mul_ne_zero hC hC)
  have e : G.mulVec x = d • den := by
    change G.mulVec ((scaledAdj G (n-1)).mulVec den) = _
    rw [Matrix.mulVec_mulVec,hs,Matrix.smul_mulVec,Matrix.one_mulVec]
  constructor
  · intro h
    choose z write using h
    have hd' : d • z = x := funext fun i => (write i).symm
    have eq : d • G.mulVec z = d • den := by
      rw [← Matrix.mulVec_smul,hd',e]
    have eq' : G.mulVec z = den := by
      funext i
      exact mul_left_cancel₀ hd (congrFun eq i)
    refine ⟨z,inj₁ ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact eq'
  · rintro ⟨z,ans⟩
    have eq : G.mulVec z = den := by
      unfold G gram den
      rw [← Matrix.mulVec_mulVec,ans]
    have zx : d • z = x := inj₂ (by rw [Matrix.mulVec_smul,eq,e])
    intro i
    exact ⟨z i,(congrFun zx i).symm⟩

end IntegerPreimage

namespace IntegerPreimage

/- The packet ABI is shared with the update caller. Registers 43–48 are the
bases of the integer matrix, integer RHS, Gram matrix, normal RHS, scaled
adjugate, and product. The high arrays start beyond the whole input packet.
The original candidate and incumbent remain in their input positions. -/

private def move (d s : Fin 256) : Named.Op (Fin 256) := .add d s 5

private def scratchLayout : Ops :=
  [.load 42 0,.add 43 0 42,.add 43 43 4,.mul 50 7 7,
   .add 44 43 50,.add 45 44 7,.add 46 45 50,.add 47 46 7,.add 48 47 50,
   .add 51 0 6,.add 51 51 4,.const 49 1]

private def denProductItem : Ops :=
  [.load 63 60,.mul 49 49 63,.add 60 60 6,.sub 62 62 4]

private def multiplyDenominators (source count : Fin 256) : Text :=
  .seq (block [.add 60 source 4,move 62 count]) (.whilePos 62 (block denProductItem))

private def scaleItem : Ops :=
  [.load 63 60,.add 64 60 4,.load 64 64,.ediv 65 49 64,.mul 63 63 65,.store 61 63,
   .add 60 60 6,.add 61 61 4,.sub 62 62 4]

private def scaleArray (source dest count : Fin 256) : Text :=
  .seq (block [move 60 source,move 61 dest,move 62 count]) (.whilePos 62 (block scaleItem))

private def clearFractions : Text :=
  .seq (multiplyDenominators 51 50) (.seq (multiplyDenominators 39 7)
    (.seq (scaleArray 51 43 50) (scaleArray 39 44 7)))

/- Product parameters are two base pointers (70, 71), an output base (72),
the left row and inner strides (73, 74), the right column and inner strides
(75, 76), and the row and column counts (77, 78). The inner length is n. -/

private def dotItem : Ops :=
  [.load 89 85,.load 90 86,.mul 89 89 90,.add 88 88 89,.add 85 85 74,
   .add 86 86 76,.sub 87 87 4]

private def productColumn : Text :=
  .seq (block [move 85 80,move 86 82,move 87 7,.const 88 0])
    (.seq (.whilePos 87 (block dotItem))
      (block [.store 84 88,.add 84 84 4,.add 82 82 75,.sub 83 83 4]))

private def productRow : Text :=
  .seq (block [move 82 71,move 83 78]) (.seq (.whilePos 83 productColumn)
    (block [.add 80 80 73,.sub 81 81 4]))

private def product : Text :=
  .seq (block [move 80 70,move 81 77,move 84 72]) (.whilePos 81 productRow)

private def moveTrio (da db dc a b c : Fin 256) : Ops :=
  [move da a,move db b,move dc c]

private def productSetup (left right out leftRow leftInner rightCol rightInner rows cols : Fin 256) : Text :=
  .seq (block (moveTrio 70 71 72 left right out))
    (.seq (block (moveTrio 73 74 75 leftRow leftInner rightCol))
      (block (moveTrio 76 77 78 rightInner rows cols)))

private def productWith (left right out leftRow leftInner rightCol rightInner rows cols : Fin 256) : Text :=
  .seq (productSetup left right out leftRow leftInner rightCol rightInner rows cols) product

private def makeGram : Text := productWith 43 43 45 4 7 4 7 7 7
private def makeNormalRhs : Text := productWith 43 44 46 4 7 4 4 7 4
private def adjProduct : Text := productWith 45 47 48 7 4 4 7 7 7

private def diagTest : Ops := [.emod 105 101 109]
private def diagSubtract : Ops := [.sub 104 104 108]
private def diagAdvance : Ops :=
  [.store 102 104,.add 102 102 4,.add 103 103 4,.add 101 101 4,.sub 100 100 4]

private def diagItem (loadValue : Ops) : Text :=
  .seq (block loadValue) (.seq (block diagTest)
    (.seq (.ifPos 105 .skip (block diagSubtract)) (block diagAdvance)))

private def diagStart : Ops :=
  [move 100 50,.const 101 0,move 102 47,move 103 48,.add 109 7 4]

private def diagonalPass (loadValue : Ops) : Text :=
  .seq (block diagStart) (.whilePos 100 (diagItem loadValue))

private def identityValue : Ops := [.const 104 0]
private def adjValue : Ops := [.load 104 103,.mul 104 104 106]

private def adjTrace : Text :=
  .seq (block [move 60 48,move 62 7,.const 108 0,.add 64 7 4])
    (.whilePos 62 (block [.load 63 60,.add 108 108 63,.add 60 60 64,.sub 62 62 4]))

private def buildAdj : Text :=
  .seq (.seq (block [.const 108 (-1)]) (diagonalPass identityValue))
    (.seq (block [.const 106 1,.sub 107 7 4])
      (.whilePos 107 (.seq adjProduct (.seq adjTrace (.seq (diagonalPass adjValue)
        (block [.add 106 106 4,.sub 107 107 4]))))))

private def testRemainders : Text := .whilePos 62
  (.seq (block [.load 63 60,.emod 63 63 54,.mul 63 63 63])
    (.ifPos 63 (block [.const 41 0,.const 62 0]) (block [.add 60 60 4,.sub 62 62 4])))

private def divideTest : Text :=
  .seq (productWith 45 47 48 7 4 4 7 4 4)
    (.seq (block [.load 54 48])
      (.seq (productWith 47 46 48 7 4 4 4 7 4)
        (.seq (block [move 60 48,move 62 7,.const 41 1]) testRemainders)))

/-- Exact integer-preimage code. It clears denominators, uses the trace
recurrence on the Gram matrix, and checks all final remainders. -/
def code : Text :=
  .seq (.seq (block scratchLayout) clearFractions)
    (.seq (.seq makeGram makeNormalRhs) (.seq buildAdj divideTest))

end IntegerPreimage

/-- The two-mode source with the concrete integer-preimage test installed. -/
def code : Text := candidateCode IntegerPreimage.code

namespace IntegerPreimage
open scoped Matrix BigOperators

private def matrixDen (a : Input) : ℕ := ((matrixValues a.B).map Rat.den).prod
private def vectorDen {n : ℕ} (v : Vec n) : ℕ := ((List.ofFn v).map Rat.den).prod
private def commonDen (a : Input) (v : Vec a.n) := matrixDen a * vectorDen v

private theorem den_positive (qs : List ℚ) : 0 < (qs.map Rat.den).prod := by
  induction qs with
  | nil => decide
  | cons q qs ih => simpa using Nat.mul_pos q.den_pos ih

private theorem modulus_positive (a : Input) (v : Vec a.n) : 0 < commonDen a v :=
  Nat.mul_pos (den_positive _) (den_positive _)

private theorem den_dvd (q : ℚ) (xs : List ℚ) (h : q ∈ xs) : q.den ∣ (xs.map Rat.den).prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h | h
    · subst x
      rw [List.map_cons,List.prod_cons]
      exact dvd_mul_right ..
    · rw [List.map_cons,List.prod_cons]
      exact dvd_mul_of_dvd_right (ih h) _

private def cleared (D : ℕ) (q : ℚ) : ℤ := q.num*(D/q.den : ℕ)

private theorem cleared_cast (D : ℕ) (q : ℚ) (divides : q.den ∣ D) :
    (cleared D q : ℚ) = (D:ℚ)*q := by
  have e : ((D/q.den : ℕ) : ℚ)*q.den = D := by
    exact_mod_cast Nat.div_mul_cancel divides
  apply (mul_left_inj' (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp
  unfold cleared
  simp only [Int.cast_mul,Int.cast_natCast]
  rw [mul_assoc, e, mul_assoc, Rat.mul_den_eq_num,mul_comm]

private def integralMatrix (a : Input) (v : Vec a.n) : Matrix (Fin a.n) (Fin a.n) ℤ :=
  fun i j => cleared (commonDen a v) (a.B i j)
private def integralRhs (a : Input) (v : Vec a.n) : Fin a.n → ℤ := fun i => cleared (commonDen a v) (v i)

private theorem matrix_den_dvd (a : Input) (v : Vec a.n) (i j : Fin a.n) :
    (a.B i j).den ∣ commonDen a v := by
  exact (den_dvd _ _ ((matrix_fraction_val a.B i j) ▸ List.getElem_mem _)).trans (dvd_mul_right ..)

private theorem vector_den_dvd (a : Input) (v : Vec a.n) (i : Fin a.n) : (v i).den ∣ commonDen a v :=
  dvd_mul_of_dvd_right (den_dvd _ _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) _

private theorem integral_matrix_cast (a : Input) (v : Vec a.n) :
    (integralMatrix a v).map (Int.castRingHom ℚ) = (commonDen a v : ℚ) • a.B := by
  ext i j
  exact cleared_cast _ _ (matrix_den_dvd a v i j)

private theorem integral_matrix_det (a : Input) (v : Vec a.n) : (integralMatrix a v).det ≠ 0 := by
  intro h
  have equation := (Int.castRingHom ℚ).map_det (integralMatrix a v)
  change ((integralMatrix a v).det : ℚ) = ((integralMatrix a v).map (Int.castRingHom ℚ)).det at equation
  rw [integral_matrix_cast,Matrix.det_smul,h,Int.cast_zero,Fintype.card_fin] at equation
  have nonzero : (commonDen a v : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (modulus_positive a v).ne'
  exact mul_ne_zero (pow_ne_zero _ nonzero) a.valid.2 equation.symm

private theorem cleared_preimage (a : Input) (v : Vec a.n) (z : Fin a.n → ℤ) :
    (integralMatrix a v).mulVec z = integralRhs a v ↔
      a.B.mulVec (fun i => (z i : ℚ)) = v := by
  let D := commonDen a v
  let f := Int.castRingHom ℚ
  have eq : (fun i => (integralRhs a v i : ℚ)) = (D:ℚ) • v :=
    funext fun i => cleared_cast _ _ (vector_den_dvd a v i)
  have equivalence : ((fun i => f ((integralMatrix a v).mulVec z i)) = (fun i => f (integralRhs a v i))) ↔
      (integralMatrix a v).mulVec z = integralRhs a v := by
    constructor
    · intro h
      funext i
      have e := congrFun h i
      change ((integralMatrix a v).mulVec z i : ℚ) = (integralRhs a v i : ℚ) at e
      exact_mod_cast e
    · intro h
      rw [h]
  have mul : (fun i => f ((integralMatrix a v).mulVec z i)) =
      ((integralMatrix a v).map f).mulVec (fun i => (z i : ℚ)) :=
    funext (RingHom.map_mulVec f (integralMatrix a v) z)
  rw [← equivalence,mul]
  change (((integralMatrix a v).map (Int.castRingHom ℚ)).mulVec (fun i => (z i : ℚ))) =
      (fun i => (integralRhs a v i : ℚ)) ↔ _
  rw [integral_matrix_cast,eq,Matrix.smul_mulVec]
  constructor
  · intro h
    funext i
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (modulus_positive a v).ne') (congrFun h i)
  · intro h
    rw [h]

/-- The mathematical test used by the RAM remainder loop. -/
theorem remainders_iff (a : Input) (v : Vec a.n) :
    (∀ i, numerator (integralMatrix a v) (integralRhs a v) i %
      scaleFactor (integralMatrix a v) a.valid.1 = 0) ↔ v ∈ lattice a.B := by
  simp only [← Int.dvd_iff_emod_eq_zero]
  rw [integer_preimage _ _ (integral_matrix_det a v)]
  exact ⟨fun ⟨z,h⟩ => ⟨z,(cleared_preimage _ _ _).mp h⟩,
    fun ⟨z,h⟩ => ⟨z,(cleared_preimage _ _ _).mpr h⟩⟩

end IntegerPreimage

namespace IntegerPreimage

private def remainderOps : Ops := [.load 63 60,.emod 63 63 54,.mul 63 63 63]
private def rejectOps : Ops := [.const 41 0,.const 62 0]
private def continueOps : Ops := [.add 60 60 4,.sub 62 62 4]
private def remainderItem : Text := .seq (block remainderOps)
  (.ifPos 63 (block rejectOps) (block continueOps))

private def checkCells : Finset ℕ := {41,60,62,63,256}
private def CheckState (p k : ℕ) (d : ℤ) (m : Memory) :=
  m 60 = p ∧ m 62 = k ∧ m 54 = d ∧ m 41 = 1 ∧ m 4 = 1

private theorem remainder_bound (x d : ℤ) (h : d ≠ 0) :
    (x%d).natAbs ≤ d.natAbs := by
  have lt := Int.emod_lt x h
  rw [← Int.natAbs_of_nonneg (Int.emod_nonneg x h)] at lt
  exact_mod_cast lt.le

private theorem load_remainder {w : Window} {m : Memory} {p k T : ℕ} {d x : ℤ}
    (data : CheckState p k d m) (read : m p = x) (lo : 257 ≤ p) (hi : p < w.hi)
    (nz : d ≠ 0) (hx : x.natAbs ≤ 2^T) (hd : d.natAbs ≤ 2^T)
    (width : 2*T+1 ≤ (w.env 0).width) :
    Path w ({63}:Finset ℕ) (block remainderOps) m 3
      (fun u => u 63 = (x%d)^2 ∧ bits (u 63) ≤ (w.env 0).width) := by
  obtain ⟨pointer,_,den,_,_⟩ := data
  have wp := addressWord w hi.le
  have wx := expWord hx (show T+1 ≤ (w.env 0).width by omega)
  have wd := expWord hd (show T+1 ≤ (w.env 0).width by omega)
  have mod := (remainder_bound x d nz).trans hd
  have wm := expWord mod (show T+1 ≤ (w.env 0).width by omega)
  have wm2 : ((x%d)^2).natAbs ≤ 2^(2*T) := by rw [pow_two,Int.natAbs_mul,two_mul,pow_add]; exact Nat.mul_le_mul mod mod
  have ww2 := expWord wm2 width
  apply Path.block (paid := by decide)
  · unfold remainderOps; candidate_eval
  · unfold remainderOps; candidate_eval
  · unfold remainderOps; simp [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,
      pointer,den,read,pow_two] at ww2 ⊢ <;> exact ww2

private theorem continue_test {w : Window} {m : Memory} {p k : ℕ} {d : ℤ}
    (s : CheckState p (k+1) d m) (above : 257 ≤ p) (room : p < w.hi) (left : k+1 ≤ w.hi) :
    Path w ({60,62}:Finset ℕ) (block continueOps) m 2 (CheckState (p+1) k d) := by
  obtain ⟨ptr,n,f,yes,one⟩ := s
  have wp := addressWord w room.le
  have wk := addressWord w left
  have ww : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  apply Path.block (paid := by decide)
  · unfold continueOps; candidate_eval
  · unfold continueOps; candidate_eval
  · unfold continueOps CheckState; candidate_eval

private theorem check_step {w : Window} {m : Memory} {p k T : ℕ} {d x : ℤ}
    (s : CheckState p (k+1) d m) (read : m p = x) (lo : 257 ≤ p) (hi : p < w.hi)
    (count : k+1 ≤ w.hi) (nz : d ≠ 0) (hx : x.natAbs ≤ 2^T) (hd : d.natAbs ≤ 2^T)
    (width : 2*T+1 ≤ (w.env 0).width) :
    Path w checkCells remainderItem m 8 (if x%d=0 then CheckState (p+1) k d else
      fun u => u 62 = 0 ∧ u 41 = 0) := by
  obtain ⟨u,j,rem,hj,fu,g,wg⟩ := load_remainder s read lo hi nz hx hd width
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  by_cases e : x%d = 0
  · rw [ite_eq_left e]
    have off : ¬ 0 < u 63 := by rw [g,e]; decide
    have s' : CheckState p (k+1) d u :=
      ⟨(fu 60 (by decide)).trans s.1,(fu 62 (by decide)).trans s.2.1,
        (fu 54 (by decide)).trans s.2.2.1,(fu 41 (by decide)).trans s.2.2.2.1,
        (fu 4 (by decide)).trans s.2.2.2.2⟩
    obtain ⟨z,l,advance,hl,f,out⟩ := continue_test (w := w) s' lo hi count
    have pos : CheckState (p+1) k d (z.update ctl 1) := by
      obtain ⟨a,b,c,d,e⟩ := out
      simp [CheckState,Finsupp.update_apply,ctl_eq,a,b,c,d,e]
    refine ⟨_,j+(1+l+2),rem.seq (Steps.ifFalse (r := 63) off ctlHi wg advance),by omega,
      ((fu.mono (by decide)).trans (f.mono (by decide))).update (by decide) _,pos⟩
  · rw [ite_eq_right e]
    have pos : 0 < u 63 := by rw [g]; exact sq_pos_iff.mpr e
    have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
    have hh : 256 < w.hi := ctlHi
    have safe : safeBlock w rejectOps u := by unfold rejectOps; candidate_eval
    have wr : writesIn checkCells rejectOps u := by unfold rejectOps checkCells; candidate_eval
    refine ⟨_,j+(1+2),rem.seq (Steps.ifTrue (r := 63) pos ctlHi wg (Steps.block _ safe)),by omega,
      (fu.mono (by decide)).trans (evalBlock_frame wr),?_⟩
    simp [rejectOps,evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply]

private theorem remainder_loop {w : Window} {m : Memory} {p T : ℕ} {d : ℤ} (xs : List ℤ)
    (state : CheckState p xs.length d m) (read : ReadWords m p xs)
    (lo : 257 ≤ p) (room : p+xs.length ≤ w.hi)
    (nz : d ≠ 0) (each : ∀ x ∈ xs, x.natAbs ≤ 2^T) (hd : d.natAbs ≤ 2^T)
    (width : 2*T+1 ≤ (w.env 0).width) :
    Path w checkCells testRemainders m (11*xs.length+3)
      (fun u => u 41 = if ∀ x ∈ xs, x%d=0 then 1 else 0) := by
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  have own : ctl ∈ checkCells := by decide
  change Path w checkCells (.whilePos 62 remainderItem) m _ _
  induction xs generalizing m p with
  | nil =>
    have off : m 62 = 0 := state.2.1
    have b : bits (m 62) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 62) (by simp [off]) ctlHi b,by simp,
      (SameOutside.refl _ _).update own _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,state.2.2.2.1]
  | cons x xs ih =>
    have first : m p = x := by
      have e := read 0 (by simp)
      change m (p+0) = x at e
      simpa only [Nat.add_zero] using e
    have count : m 62 = (xs.length+1:ℕ) := state.2.1
    have bound : xs.length+1 ≤ w.hi := by simp at room; omega
    have pos : 0 < m 62 := by rw [count]; positivity
    have ww : bits (m 62) ≤ (w.env 0).width := count ▸ addressWord w bound
    obtain ⟨u,j,item,hj,fu,out⟩ := check_step state first lo (by simp at room; omega) bound nz
      (each x (by simp)) hd width
    let v := u.update ctl 1
    have frame := fu.update own 1
    by_cases e : x%d=0
    · rw [ite_eq_left e] at out
      have next : CheckState (p+1) xs.length d v := by
        obtain ⟨a,b,c,d,e⟩ := out
        simp [CheckState,v,Finsupp.update_apply,ctl_eq,a,b,c,d,e]
      have data : ReadWords v (p+1) xs := by
        intro i il
        rw [frame _ (by simp [checkCells]; omega)]
        have r := read (i+1) (by simp; omega)
        simpa only [Nat.add_assoc,Nat.add_comm 1,List.getElem_cons_succ] using r
      obtain ⟨z,k,loop,hk,fz,result⟩ := ih next data (by omega) (by simp at room; omega)
        (fun t ht => each t (by simp [ht]))
      exact ⟨z,1+j+2+k,Steps.whileMore (r := 62) pos ctlHi ww item loop,by simp; omega,
        frame.trans fz,by simpa only [List.forall_mem_cons,e,true_and] using result⟩
    · rw [ite_eq_right e] at out
      have off : ¬0 < v 62 := by simp [v,Finsupp.update_apply,ctl_eq,out.1]
      have wb : bits (v 62) ≤ (w.env 0).width := by
        rw [show v 62 = 0 by simp [v,Finsupp.update_apply,ctl_eq,out.1]]
        exact Nat.zero_le _
      have rest := Steps.whileDone (r := 62) (body := remainderItem) off ctlHi wb
      refine ⟨_,1+j+2+3,Steps.whileMore (r := 62) pos ctlHi ww item rest,by simp; omega,frame.update own _,?_⟩
      rw [ite_eq_right (fun h => e (h x (by simp)))]
      simp [v,Finsupp.update_apply,ctl_eq,out.2]

end IntegerPreimage

namespace IntegerPreimage

private def dotCells : Finset ℕ := Finset.Ico 85 91 ∪ {256}

private def DotState (p q left stride₁ stride₂ : ℕ) (sum : ℤ) (m : Memory) : Prop :=
  m 4 = 1 ∧ m 74 = stride₁ ∧ m 76 = stride₂ ∧ m 85 = p ∧ m 86 = q ∧
  m 87 = left ∧ m 88 = sum

private def DotData (m : Memory) (p q stride₁ stride₂ : ℕ) (xs : List (ℤ × ℤ)) :=
  ∀ i (hi : i < xs.length), m (p+i*stride₁) = (xs[i]).1 ∧ m (q+i*stride₂) = (xs[i]).2

private theorem one_dot {w : Window} {m : Memory} {p q k s t T E : ℕ} {acc x y : ℤ}
    (data : DotState p q (k+1) s t acc m) (left : m p = x) (right : m q = y)
    (lo₁ : 257 ≤ p) (lo₂ : 257 ≤ q) (hi₁ : p < w.hi) (hi₂ : q < w.hi)
    (sW : s ≤ w.hi) (tW : t ≤ w.hi) (len : k+1 ≤ w.hi)
    (xW : x.natAbs ≤ 2^T) (yW : y.natAbs ≤ 2^T) (accW : acc.natAbs ≤ 2^E)
    (width : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w dotCells (block dotItem) m 7 (DotState (p+s) (q+t) k s t (acc+x*y)) := by
  obtain ⟨one,st,tt,ip,iq,count,prev⟩ := data
  have pw := addressWord w hi₁.le
  have qw := addressWord w hi₂.le
  have sw := addressWord w sW
  have tw := addressWord w tW
  have kw := addressWord w len
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have wx := expWord xW (show T+1 ≤ (w.env 0).width by omega)
  have wy := expWord yW (show T+1 ≤ (w.env 0).width by omega)
  have wa := expWord accW (show E+1 ≤ (w.env 0).width by omega)
  have prod : (x*y).natAbs ≤ 2^(2*T) := by rw [Int.natAbs_mul,two_mul,pow_add]; exact Nat.mul_le_mul xW yW
  have wm := expWord prod (show 2*T+1 ≤ (w.env 0).width by omega)
  have nq : q ≠ 89 := by omega
  apply Path.block (paid := by decide)
  · unfold dotItem; candidate_eval
  · unfold dotItem dotCells; candidate_eval
  · unfold dotItem DotState; candidate_eval

private theorem dot_loop {w : Window} {m : Memory} {p q s t T E : ℕ} {acc : ℤ} (xs : List (ℤ × ℤ))
    (state : DotState p q xs.length s t acc m)
    (lo : 257 ≤ p) (lo' : 257 ≤ q) (ctlHi : ctl < w.hi)
    (room : ∀ i < xs.length, p+i*s < w.hi ∧ q+i*t < w.hi)
    (sw : s ≤ w.hi) (tw : t ≤ w.hi) (lw : xs.length ≤ w.hi)
    (read : DotData m p q s t xs)
    (words : ∀ xy ∈ xs, xy.1.natAbs ≤ 2^T ∧ xy.2.natAbs ≤ 2^T)
    (sum : acc.natAbs+xs.length*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w dotCells (.whilePos 87 (block dotItem)) m (10*xs.length+3)
      (fun u => u 88 = acc+(xs.map (fun xy => xy.1*xy.2)).sum) := by
  have ctrl : ctl ∈ dotCells := by decide
  induction xs generalizing m p q acc with
  | nil =>
    have off : m 87 = 0 := state.2.2.2.2.2.1
    have word : bits (m 87) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 87) (by simp [off]) ctlHi word,by decide,
      (SameOutside.refl _ _).update ctrl _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,state.2.2.2.2.2.2]
  | cons xy xs ih =>
    let x := xy.1
    let y := xy.2
    have ints := words xy (by simp)
    have first : m p = x ∧ m q = y := by
      have h := read 0 (by simp)
      change m (p+0*s) = x ∧ m (q+0*t) = y at h
      simpa using h
    have initial : p < w.hi ∧ q < w.hi := by simpa using room 0 (by simp)
    have count : m 87 = (xs.length+1:ℕ) := state.2.2.2.2.2.1
    have pos : 0 < m 87 := by rw [count]; positivity
    have ww : bits (m 87) ≤ (w.env 0).width := count ▸ addressWord w lw
    obtain ⟨u,k,run,hk,fr,out⟩ := one_dot state first.1 first.2 lo lo' initial.1 initial.2
      sw tw lw ints.1 ints.2 (by omega) width
    let v := u.update ctl 1
    have frame := fr.update ctrl 1
    have next : DotState (p+s) (q+t) xs.length s t (acc+x*y) v := by
      obtain ⟨a,b,c,d,e,f,g⟩ := out
      simp [DotState,v,Finsupp.update_apply,ctl_eq,a,b,c,d,e,f,g]
    have data : DotData v (p+s) (q+t) s t xs := by
      intro i h
      rw [frame _ (by simp [dotCells]; omega),frame _ (by simp [dotCells]; omega)]
      have e := read (i+1) (by simp; omega)
      simpa only [List.getElem_cons_succ,Nat.add_mul,Nat.one_mul,Nat.add_assoc,
        Nat.add_comm (i*s) s,Nat.add_comm (i*t) t] using e
    have bounds (i : ℕ) (hi : i < xs.length) :
        p+s+i*s < w.hi ∧ q+t+i*t < w.hi := by
      have h := room (i+1) (by simp; omega)
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc,Nat.add_comm (i*s) s,Nat.add_comm (i*t) t] using h
    have sum' : (acc+x*y).natAbs+xs.length*2^(2*T) ≤ 2^E := by
      have term : (x*y).natAbs ≤ 2^(2*T) := by
        rw [Int.natAbs_mul,two_mul,pow_add]; exact Nat.mul_le_mul ints.1 ints.2
      have new := Int.natAbs_add_le acc (x*y)
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at sum
      omega
    obtain ⟨z,j,loop,hj,fz,ans⟩ := ih next (by omega) (by omega) bounds (by simp at lw; omega)
      data (fun xy h => words xy (by simp [h])) sum'
    exact ⟨z,1+k+2+j,Steps.whileMore (r := 87) pos ctlHi ww run loop,by simp; omega,
      frame.trans fz,by simpa [x,y,add_assoc] using ans⟩

end IntegerPreimage

namespace IntegerPreimage

private def productScratch : Finset ℕ := Finset.Ico 80 91 ∪ {256}
private def productCells (p count : ℕ) := productScratch ∪ Finset.Ico p (p+count)
private def columnScratch : Finset ℕ := Finset.Ico 82 91 ∪ {256}
private def columnCells (p count : ℕ) := columnScratch ∪ Finset.Ico p (p+count)

private theorem dot_sub {p n : ℕ} : dotCells ⊆ columnCells p n := by
  intro i h
  simp only [dotCells,columnCells,columnScratch,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton] at h ⊢
  omega

private def ColumnWork (p q o left step₁ step₂ stepCol inner : ℕ) (m : Memory) :=
  m 4 = 1 ∧ m 5 = 0 ∧ m 7 = inner ∧ m 74 = step₁ ∧ m 75 = stepCol ∧ m 76 = step₂ ∧
    m 80 = p ∧ m 82 = q ∧ m 83 = left ∧ m 84 = o

private theorem dot_start {w : Window} {m : Memory} {p q o k s t step n : ℕ}
    (data : ColumnWork p q o k s t step n m) (hi : 256 < w.hi)
    (pw : p ≤ w.hi) (qw : q ≤ w.hi) (nw : n ≤ w.hi) :
    Path w ({85,86,87,88}:Finset ℕ) (block [move 85 80,move 86 82,move 87 7,.const 88 0]) m 4
      (DotState p q n s t 0) := by
  obtain ⟨one,zero,n',s',_,t',p',q',_,_⟩ := data
  have pW := addressWord w pw
  have qW := addressWord w qw
  have nW := addressWord w nw
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.block (paid := by decide)
  · unfold move; candidate_eval
  · unfold move; candidate_eval
  · unfold move DotState; candidate_eval

private theorem finish_column {w : Window} {m : Memory} {p q o k s t step n : ℕ} {value : ℤ}
    (data : ColumnWork p q o (k+1) s t step n m)
    (vo : m 88 = value) (word : bits value ≤ (w.env 0).width)
    (start : 257 ≤ o) (oW : o < w.hi) (qW : q ≤ w.hi) (cW : step ≤ w.hi) (nW : k+1 ≤ w.hi) :
    Path w (columnCells o 1) (block [.store 84 88,.add 84 84 4,.add 82 82 75,.sub 83 83 4]) m 4
      (fun u => ColumnWork p (q+step) (o+1) k s t step n u ∧ u o = value) := by
  obtain ⟨one,zero,nn,s',c,t',p',q',cnt,op⟩ := data
  have po := addressWord w oW.le
  have pq := addressWord w qW
  have ps := addressWord w cW
  have pk := addressWord w nW
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have d : ((k+1:ℕ):ℤ)-1 = k := by omega
  have n1 (i : ℕ) (h : i ≤ 90) : i ≠ o := by omega
  apply Path.block (paid := by decide)
  · candidate_eval
  · unfold columnCells columnScratch; candidate_eval
  · unfold ColumnWork; candidate_eval

private theorem column_work_keep {p q o k s t step n : ℕ} {m u : Memory} {d : Finset ℕ}
    (data : ColumnWork p q o k s t step n m) (same : SameOutside d m u)
    (all : ∀ i ∈ d, 84 < i) :
    ColumnWork p q o k s t step n u := by
  have get (i : ℕ) (h : i ≤ 84) : u i = m i :=
    same i (fun hi => by have := all i hi; omega)
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := data
  exact ⟨(get 4 (by decide)).trans a,(get 5 (by decide)).trans b,(get 7 (by decide)).trans c,
    (get 74 (by decide)).trans d,(get 75 (by decide)).trans e,(get 76 (by decide)).trans f,
    (get 80 (by decide)).trans g,(get 82 (by decide)).trans h,(get 83 (by decide)).trans i,
    (get 84 (by decide)).trans j⟩

private theorem product_column {w : Window} {m : Memory} {p q o k s t step n T E : ℕ}
    (xs : List (ℤ × ℤ)) (len : xs.length = n) (data : ColumnWork p q o (k+1) s t step n m)
    (read : DotData m p q s t xs)
    (lo₁ : 257 ≤ p) (lo₂ : 257 ≤ q) (lo₃ : 257 ≤ o)
    (room : ∀ i < xs.length, p+i*s < w.hi ∧ q+i*t < w.hi)
    (pa : p ≤ w.hi) (qa : q ≤ w.hi) (out : o < w.hi)
    (nw : n ≤ w.hi) (sw : s ≤ w.hi) (tw : t ≤ w.hi) (st : step ≤ w.hi) (kk : k+1 ≤ w.hi)
    (words : ∀ xy ∈ xs, xy.1.natAbs ≤ 2^T ∧ xy.2.natAbs ≤ 2^T)
    (growth : n*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w (columnCells o 1) productColumn m (10*n+11)
      (fun u => ColumnWork p (q+step) (o+1) k s t step n u ∧ u o = (xs.map (fun xy => xy.1*xy.2)).sum) := by
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  obtain ⟨u,l,prepare,hl,fu,ready⟩ := dot_start data ctlHi pa qa nw
  have rd : DotData u p q s t xs := by
    intro i hi
    rw [fu _ (by simp; omega),fu _ (by simp; omega)]
    exact read i hi
  obtain ⟨v,j,dot,hj,fv,ans⟩ := dot_loop xs (len.symm ▸ ready) lo₁ lo₂ ctlHi room sw tw
    (len.symm ▸ nw) rd words (by simpa only [len,Int.natAbs_zero,Nat.zero_add] using growth) width
  have stable := (fu.mono (by decide : ({85,86,87,88}:Finset ℕ) ⊆ dotCells)).trans fv
  have vp := column_work_keep data stable (by decide)
  let ys := xs.map (fun xy => xy.1*xy.2)
  have abs : ys.sum.natAbs ≤ n*2^(2*T) := by
    have h : ∀ z ∈ ys, z.natAbs ≤ 2^(2*T) := by
      intro z hz
      obtain ⟨xy,inList,rfl⟩ := List.mem_map.mp hz
      obtain ⟨a,b⟩ := words xy inList
      rw [Int.natAbs_mul,two_mul,pow_add]
      exact Nat.mul_le_mul a b
    simpa [ys,len] using sum_abs_le ys _ h
  have wv : bits ys.sum ≤ (w.env 0).width := expWord (abs.trans growth) (by omega)
  obtain ⟨z,e,put,he,fz,res,val⟩ := finish_column vp (by simpa [ys] using ans) wv lo₃ out qa st kk
  rw [len] at hj
  exact ⟨z,l+(j+e),prepare.seq (dot.seq put),by omega,(stable.mono dot_sub).trans fz,res,val⟩

end IntegerPreimage

namespace IntegerPreimage

private def entryEnd (w : Window) (xs : List ℤ) := w.ptr+xs.length+1

private def areaEnd (n base : ℕ) := base+4*(n*n)+2*n

private theorem workspace_capacity (a : Input) {w : Window} {xs : List ℤ}
    (fit : sized w a 2 xs) : areaEnd a.n (entryEnd w xs) ≤ w.hi := by
  let X := a.n+a.S+2
  have positive : 2 ≤ X := by dsimp [X]; omega
  have n : a.n ≤ X := by dsimp [X]; omega
  have n2 := Nat.mul_le_mul n n
  have xx : X ≤ X*X := Nat.le_mul_of_pos_left _ (by omega)
  have x4 : 6*(X*X) ≤ X^5 := by
    calc
      _ ≤ X^3 * X^2 := by
        rw [← pow_two]
        exact Nat.mul_le_mul_right _ ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left positive 3))
      _ = X^5 := by rw [← pow_add]
  have page : a.n*a.n*4+2*a.n ≤ Main.page a.n a.S := by
    calc
      _ ≤ 6*(X*X) := by omega
      _ ≤ X^5 := x4
      _ ≤ X^2048 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ Main.page a.n a.S := by
        unfold Main.page pageFactor
        exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have := fit.1
  change w.ptr+xs.length+1+2*Main.page a.n a.S ≤ w.hi at this
  unfold areaEnd entryEnd
  omega

private structure Workspace (w : Window) (n base : ℕ) (m : Memory) : Prop where
  mat : m 43 = base
  vector : m 44 = (base+n*n : ℕ)
  gram : m 45 = (base+n*n+n : ℕ)
  rhs : m 46 = (base+2*(n*n)+n : ℕ)
  adj : m 47 = (base+2*(n*n)+2*n : ℕ)
  prod : m 48 = (base+3*(n*n)+2*n : ℕ)
  den : m 49 = 1
  square : m 50 = (n*n : ℕ)
  raw : m 51 = (w.ptr+3 : ℕ)

private theorem start_workspace {a : Input} {w : Window} {xs : List ℤ} {m : Memory}
    (present : PacketData w xs m) (regs : UpdateRegs a w m)
    (fit : sized w a 2 xs) :
    Path w ({42,43,44,45,46,47,48,49,50,51}:Finset ℕ) (block scratchLayout) m 12
      (Workspace w a.n (entryEnd w xs)) := by
  let b := entryEnd w xs
  let n := a.n
  have h := workspace_capacity a fit
  change b+4*(n*n)+2*n ≤ w.hi at h
  have above := w.above
  have lo : w.ptr ≤ b := by unfold b entryEnd; omega
  have hl : xs.length ≤ b := by unfold b entryEnd; omega
  have pos : 0 < n := a.valid.1
  have room := present.room
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ a.valid.1
  have bh : 256 < w.hi := by omega
  have ptr := present.base
  have len := present.head
  have one := regs.one
  have two := regs.two
  have dim := regs.dim
  have W (j : ℕ) (hj : j ≤ w.hi) : bits (j:ℤ) ≤ (w.env 0).width := addressWord w hj
  have w0 := W w.ptr (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := W 1 (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := W 2 (by omega)
  have wN := W n (by omega)
  have wa : bits (a.n:ℤ) ≤ (w.env 0).width := wN
  have lw := W xs.length (by omega)
  have wn : bits ((a.n:ℤ)*a.n) ≤ (w.env 0).width := by exact_mod_cast W (n*n) (by omega)
  have wb : bits ((w.ptr:ℤ)+xs.length) ≤ (w.env 0).width := by
    exact_mod_cast W (w.ptr+xs.length) (by unfold b entryEnd at h; omega)
  have wb' : bits ((w.ptr:ℤ)+xs.length+1) ≤ (w.env 0).width := by
    exact_mod_cast W b (by omega)
  have w3 : bits ((w.ptr:ℤ)+2) ≤ (w.env 0).width := by unfold b entryEnd at h; exact_mod_cast W (w.ptr+2) (by omega)
  have wp1 : bits ((w.ptr:ℤ)+xs.length+1+(a.n:ℤ)*a.n) ≤ (w.env 0).width :=
    by exact_mod_cast W (b+n*n) (by omega)
  have wp2 : bits ((w.ptr:ℤ)+xs.length+1+(a.n:ℤ)*a.n+a.n) ≤ (w.env 0).width :=
    by exact_mod_cast W (b+n*n+n) (by omega)
  have wp3 : bits ((w.ptr:ℤ)+xs.length+1+(a.n:ℤ)*a.n+a.n+(a.n:ℤ)*a.n) ≤ (w.env 0).width :=
    by exact_mod_cast W (b+n*n+n+n*n) (by omega)
  have wp4 : bits ((w.ptr:ℤ)+xs.length+1+(a.n:ℤ)*a.n+a.n+(a.n:ℤ)*a.n+a.n) ≤ (w.env 0).width :=
    by exact_mod_cast W (b+n*n+n+n*n+n) (by omega)
  apply Path.block (paid := by decide)
  · unfold scratchLayout; candidate_eval
  · unfold scratchLayout; candidate_eval
  · unfold scratchLayout
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,ptr,len,dim,one,two,entryEnd]
    all_goals ring

end IntegerPreimage

namespace IntegerPreimage

private theorem counted {w : Window} {d : Finset ℕ} {r : Fin 256} {body : Text} {K N : ℕ}
    (ctlHi : ctl < w.hi) (control : ctl ∈ d) (counterWidth : N ≤ w.hi)
    (I : ℕ → Memory → Prop)
    (guard : ∀ i ≤ N, ∀ m, I i m → m r.val = ((N-i : ℕ) : ℤ))
    (transfer : ∀ i ≤ N, ∀ m, I i m → I i (m.update ctl 1))
    (bodyPath : ∀ i < N, ∀ m, I i m → Path w d body m K (I (i+1))) :
    ∀ i ≤ N, ∀ m, I i m → Path w d (.whilePos r body) m ((N-i)*(K+3)+3) (I N) := by
  suffices total : ∀ k i, i+k = N → ∀ m, I i m → Path w d (.whilePos r body) m (k*(K+3)+3) (I N) by
    intro i hi
    exact total (N-i) i (by omega)
  intro k
  induction k with
  | zero =>
    intro i eq m data
    have h : i = N := by omega
    subst i
    have off : m r.val = 0 := by rw [guard N le_rfl m data]; simp
    have word : bits (m r.val) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := r) (by simp [off]) ctlHi word,by simp,
      (SameOutside.refl _ _).update control _,transfer N le_rfl m data⟩
  | succ k ih =>
    intro i eq m data
    have live : i < N := by omega
    have value := guard i live.le m data
    have yes : 0 < m r.val := by rw [value]; omega
    have word := value ▸ addressWord w ((Nat.sub_le N i).trans counterWidth)
    obtain ⟨u,j,bodyRun,hj,fu,ready⟩ := bodyPath i live m data
    obtain ⟨z,l,loop,hl,fz,post⟩ := ih (i+1) (by omega) _ (transfer _ (by omega) _ ready)
    exact ⟨z,1+j+2+l,Steps.whileMore (r := r) yes ctlHi word bodyRun loop,by rw [Nat.succ_mul]; omega,
      (fu.update control _).trans fz,post⟩

private theorem in_product_cells {p n q k : ℕ} (lo : p ≤ q) (hi : q+k ≤ p+n) :
    columnCells q k ⊆ productCells p n := by
  intro i h
  simp only [columnCells,productCells,columnScratch,productScratch,Finset.mem_union,Finset.mem_Ico,
    Finset.mem_singleton] at h ⊢
  omega

private theorem in_column_cells {p n q k : ℕ} (lo : p ≤ q) (hi : q+k ≤ p+n) :
    columnCells q k ⊆ columnCells p n := by
  intro i h
  simp only [columnCells,Finset.mem_union,Finset.mem_Ico] at h ⊢
  exact h.imp_right (by intro h; omega)

end IntegerPreimage

namespace IntegerPreimage

private def denCells : Finset ℕ := {49,60,62,63,256}
private def DenState (p left value : ℕ) (m : Memory) :=
  m 60 = p ∧ m 62 = left ∧ m 49 = value ∧ m 4 = 1 ∧ m 6 = 2

private theorem den_item {w : Window} {m : Memory} {p k D T E : ℕ} (q : ℚ)
    (st : DenState p (k+1) D m) (val : m p = q.den) (lo : 257 ≤ p) (hi : p < w.hi)
    (ln : k+1 ≤ w.hi) (readW : q.den ≤ 2^T) (accW : D ≤ 2^E)
    (width : max T E+1 ≤ (w.env 0).width) :
    Path w denCells (block denProductItem) m 4 (DenState (p+2) k (D*q.den)) := by
  obtain ⟨ptr,count,acc,one,two⟩ := st
  have pW := addressWord w hi.le
  have lW := addressWord w ln
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := addressWord w (n := 2) (by omega)
  have wq := expWord (z := (q.den:ℤ)) readW (show T+1 ≤ (w.env 0).width by omega)
  have wd := expWord (z := (D:ℤ)) accW (show E+1 ≤ (w.env 0).width by omega)
  apply Path.block (paid := by decide)
  · unfold denProductItem; candidate_eval
  · unfold denProductItem denCells; candidate_eval
  · unfold denProductItem DenState; candidate_eval

private theorem den_loop {w : Window} {m : Memory} {p D T E : ℕ} (xs : List ℚ)
    (state : DenState p xs.length D m)
    (read : ∀ i (hi : i < xs.length), m (p+2*i) = xs[i].den)
    (bounds : ∀ i < xs.length, p+2*i < w.hi) (lo : 257 ≤ p) (room : xs.length ≤ w.hi)
    (input : ∀ q ∈ xs, q.den ≤ 2^T) (cap : D*(xs.map Rat.den).prod ≤ 2^E)
    (width : max T E+1 ≤ (w.env 0).width) (bh : ctl < w.hi) :
    Path w denCells (.whilePos 62 (block denProductItem)) m (7*xs.length+3)
      (fun u => u 49 = (D*(xs.map Rat.den).prod : ℕ)) := by
  have own : ctl ∈ denCells := by decide
  induction xs generalizing m p D with
  | nil =>
    have off : m 62 = 0 := state.2.1
    have ww : bits (m 62) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 62) (by simp [off]) bh ww,by decide,
      (SameOutside.refl _ _).update own _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,state.2.2.1]
  | cons q xs ih =>
    have Dp := (Nat.le_mul_of_pos_right D (den_positive (q::xs))).trans cap
    have pos : 0 < m 62 := by rw [state.2.1]; simp
    have ww : bits (m 62) ≤ (w.env 0).width := state.2.1 ▸ addressWord w room
    have atDen : m p = q.den := by
      have r := read 0 (by simp)
      change m (p+2*0) = q.den at r
      simpa using r
    have hi : p < w.hi := by simpa using bounds 0 (by simp)
    obtain ⟨u,k,step,hk,fu,out⟩ := den_item q state atDen lo hi room (input q (by simp)) Dp width
    have frame := fu.update own 1
    have next : DenState (p+2) xs.length (D*q.den) (u.update ctl 1) := by
      obtain ⟨p,c,d,o,t⟩ := out
      simp [DenState,Finsupp.update_apply,ctl_eq,p,c,d,o,t]
    have addr (i : ℕ) : p+2+2*i = p+2*(i+1) := by omega
    have tail (i : ℕ) (h : i < xs.length) : (u.update ctl 1) (p+2+2*i) = xs[i].den := by
      rw [frame _ (by simp [denCells]; omega),addr]
      have value := read (i+1) (by simp; omega)
      simpa only [List.getElem_cons_succ] using value
    obtain ⟨z,j,loop,hj,fz,endVal⟩ := ih next tail
      (fun i h => addr i ▸ bounds (i+1) (by simp; omega)) (by omega) (by simp at room; omega)
      (fun x hx => input x (by simp [hx])) (by simpa [Nat.mul_assoc] using cap)
    exact ⟨z,1+k+2+j,Steps.whileMore (r := 62) pos bh ww step loop,by simp; omega,
      frame.trans fz,by simpa [Nat.mul_assoc] using endVal⟩

private theorem den_setup {w : Window} {m : Memory} {p k D : ℕ} (source count : Fin 256)
    (sp : m source.val = p) (sl : m count.val = k) (keep : count.val ≠ 60)
    (o : m 4 = 1) (z : m 5 = 0) (t : m 6 = 2) (d : m 49 = D)
    (pW : p ≤ w.hi) (kW : k ≤ w.hi) (hi : 256 < w.hi) :
    Path w denCells (block [.add 60 source 4,move 62 count]) m 2 (DenState (p+1) k D) := by
  have wp := addressWord w pW
  have wk := addressWord w kW
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.block (paid := by simp [move])
  · unfold move; candidate_eval
  · unfold move denCells; candidate_eval
  · unfold move DenState; candidate_eval

private theorem denominator_product {w : Window} {m : Memory} {p D T E : ℕ}
    (qs : List ℚ) (source count : Fin 256) (sp : m source.val = p) (sl : m count.val = qs.length)
    (keep : count.val ≠ 60) (o : m 4 = 1) (z : m 5 = 0) (t : m 6 = 2) (d : m 49 = D)
    (read : Coordinates m p 2 qs) (lo : 257 ≤ p) (h₁ : p+2*qs.length ≤ w.hi) (h₂ : qs.length ≤ w.hi)
    (input : ∀ q ∈ qs, q.den ≤ 2^T) (cap : D*(qs.map Rat.den).prod ≤ 2^E)
    (width : max T E+1 ≤ (w.env 0).width) :
    Path w denCells (multiplyDenominators source count) m (7*qs.length+5)
      (fun u => u 49 = (D*(qs.map Rat.den).prod : ℕ)) := by
  have bh : ctl < w.hi := by rw [ctl_eq]; omega
  obtain ⟨u,k,start,hk,fu,st⟩ := den_setup source count sp sl keep o z t d (by omega) h₂ bh
  have vals (i : ℕ) (h : i < qs.length) : u (p+1+2*i) = qs[i].den := by
    rw [fu _ (by simp [denCells]; omega),show p+1+2*i = p+i*2+1 by omega]
    exact (read i h).2
  obtain ⟨v,j,loop,hj,fv,ans⟩ := den_loop qs st vals (by intro i h; omega) (by omega) h₂ input cap width bh
  exact ⟨v,k+j,start.seq loop,by omega,fu.trans fv,ans⟩

end IntegerPreimage

namespace IntegerPreimage

private def scaleScratch : Finset ℕ := Finset.Ico 60 66 ∪ {256}
private def scaleCells (p n : ℕ) := scaleScratch ∪ Finset.Ico p (p+n)

private def ScaleState (p q left D : ℕ) (m : Memory) :=
  m 60 = p ∧ m 61 = q ∧ m 62 = left ∧ m 49 = D ∧ m 4 = 1 ∧ m 6 = 2

private theorem scale_item {w : Window} {m : Memory} {p q k D T E : ℕ} (x : ℚ)
    (s : ScaleState p q (k+1) D m) (data : m p = x.num ∧ m (p+1) = x.den)
    (lo : 257 ≤ p) (sp : p+1 < q) (hi : q < w.hi) (left : k+1 ≤ w.hi)
    (sw : (Ratio.ofRat x).small T) (dw : D ≤ 2^E) (width : T+E+1 ≤ (w.env 0).width) :
    Path w (scaleCells q 1) (block scaleItem) m 9
      (fun u => ScaleState (p+2) (q+1) k D u ∧ u q = cleared D x) := by
  obtain ⟨p0,dst,count,pd,one,two⟩ := s
  obtain ⟨x0,x1⟩ := data
  have W (i : ℕ) (h : i ≤ w.hi) : bits (i:ℤ) ≤ (w.env 0).width := addressWord w h
  have pw := W p (by omega)
  have qw := W q hi.le
  have w1 : bits 1 ≤ (w.env 0).width := W 1 (by omega)
  have w2 : bits 2 ≤ (w.env 0).width := W 2 (by omega)
  have wk := W (k+1) left
  have wn := expWord sw.1 (show T+1 ≤ (w.env 0).width by omega)
  have wd := expWord (z := (x.den:ℤ)) sw.2 (show T+1 ≤ (w.env 0).width by omega)
  have wc := expWord (z := (D:ℤ)) dw (show E+1 ≤ (w.env 0).width by omega)
  have wq := expWord (z := ((D/x.den:ℕ):ℤ)) ((Nat.div_le_self ..).trans dw)
    (show E+1 ≤ (w.env 0).width by omega)
  have mul : (cleared D x).natAbs ≤ 2^(T+E) := by
    rw [cleared,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul sw.1 ((Nat.div_le_self ..).trans dw)
  have ws := expWord mul width
  have quotient : (D:ℤ)/(x.den:ℤ) = ((D/x.den:ℕ):ℤ) := by exact_mod_cast (rfl : D/x.den = D/x.den)
  have wp1 : bits ((p:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast W (p+1) (by omega)
  have qne (i : ℕ) (h : i ≤ 65) : i ≠ q := by omega
  have ps : p ≠ 62 := by omega
  have tt : ((p:ℤ)+1).toNat = p+1 := by omega
  have pn : p ≠ 63 := by omega
  have pn' : p+1 ≠ 63 := by omega
  have cr : bits (x.num*((D/x.den:ℕ):ℤ)) ≤ (w.env 0).width := ws
  clear quotient
  apply Path.block (paid := by decide)
  · unfold scaleItem; candidate_eval
  · unfold scaleItem scaleCells scaleScratch; candidate_eval
  · unfold scaleItem ScaleState cleared; candidate_eval

private theorem scale_loop {w : Window} {m : Memory} {p q D T E : ℕ} (xs : List ℚ)
    (state : ScaleState p q xs.length D m) (read : Coordinates m p 2 xs)
    (lo₁ : 257 ≤ p) (lo₂ : 257 ≤ q) (sep : p+2*xs.length ≤ q) (room : q+xs.length ≤ w.hi)
    (each : ∀ x ∈ xs, (Ratio.ofRat x).small T) (dw : D ≤ 2^E) (width : T+E+1 ≤ (w.env 0).width) :
    Path w (scaleCells q xs.length) (.whilePos 62 (block scaleItem)) m (12*xs.length+3)
      (fun u => ReadWords u q (xs.map (cleared D))) := by
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  have ctlIn (x y : ℕ) : ctl ∈ scaleCells x y := by simp [scaleCells,scaleScratch,ctl_eq]
  induction xs generalizing m p q with
  | nil =>
    have off : m 62 = 0 := state.2.2.1
    have eq : bits (m 62) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    exact ⟨_,3,Steps.whileDone (r := 62) (by simp [off]) ctlHi eq,by decide,
      (SameOutside.refl _ _).update (ctlIn _ _) _,by simp [ReadWords]⟩
  | cons x xs ih =>
    have sep' := sep
    simp only [List.length_cons] at sep' room
    have data : m p = x.num ∧ m (p+1) = x.den := by
      have e := read 0 (by simp)
      change m (p+0*2) = x.num ∧ m (p+0*2+1) = x.den at e
      simpa using e
    have count : m 62 = (xs.length+1:ℕ) := state.2.2.1
    have pos : 0 < m 62 := by rw [count]; positivity
    have ww : bits (m 62) ≤ (w.env 0).width := count ▸ addressWord w (by omega)
    obtain ⟨u,k,step,hk,fu,ready,out⟩ := scale_item x state data lo₁ (by omega) (by omega)
      (by omega) (each x (by simp)) dw width
    have next : ScaleState (p+2) (q+1) xs.length D (u.update ctl 1) := by
      obtain ⟨a,b,c,d,e,f⟩ := ready
      simp [ScaleState,Finsupp.update_apply,ctl_eq,a,b,c,d,e,f]
    have f := fu.update (ctlIn _ _) 1
    have source := read.tail.keep f (by
      intro i hi
      simp [scaleCells,scaleScratch]
      omega)
    obtain ⟨z,j,loop,hj,fz,val⟩ := ih next source (by omega) (by omega) (by omega) (by omega)
      (fun y hy => each y (by simp [hy]))
    refine ⟨z,1+k+2+j,Steps.whileMore (r := 62) pos ctlHi ww step loop,by simp; omega,?_,?_⟩
    · refine (f.mono ?_).trans (fz.mono ?_)
      all_goals
        intro i h
        simp only [scaleCells,Finset.mem_union,Finset.mem_Ico] at h ⊢
        exact h.imp_right (by intro h; simp; omega)
    · intro i hi
      cases i with
      | zero =>
        change z (q+0) = cleared D x
        rw [Nat.add_zero,fz _ (by simp [scaleCells,scaleScratch]; omega)]
        simpa [Finsupp.update_apply,ctl_eq,show q ≠ 256 by omega] using out
      | succ i =>
        have h : i < (xs.map (cleared D)).length := by simpa using hi
        simpa only [List.map_cons,List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 1] using val i h

end IntegerPreimage

namespace IntegerPreimage

private structure ProductPlan where
  left : ℕ
  right : ℕ
  out : ℕ
  leftRow : ℕ
  leftInner : ℕ
  rightCol : ℕ
  rightInner : ℕ
  rows : ℕ
  cols : ℕ
  inner : ℕ

private def ProductPlan.lhs (p : ProductPlan) (i k : ℕ) := p.left+i*p.leftRow+k*p.leftInner
private def ProductPlan.rhs (p : ProductPlan) (k j : ℕ) := p.right+j*p.rightCol+k*p.rightInner
private def ProductPlan.result (p : ProductPlan) (i j : ℕ) := p.out+i*p.cols+j

private def ProductPlan.area (p : ProductPlan) := Finset.Ico p.out (p.out+p.rows*p.cols)
private def ProductPlan.frame (p : ProductPlan) := productCells p.out (p.rows*p.cols)
private def ProductPlan.colFrame (p : ProductPlan) := columnCells p.out (p.rows*p.cols)

private def ProductPlan.terms (p : ProductPlan) (lhs rhs : ℕ → ℕ → ℤ) (i j : ℕ) :=
  List.ofFn fun k : Fin p.inner => (lhs i k.val,rhs k.val j)
private def ProductPlan.value (p : ProductPlan) (lhs rhs : ℕ → ℕ → ℤ) (i j : ℕ) :=
  ((p.terms lhs rhs i j).map fun e => e.1*e.2).sum

private structure ProductRoom (p : ProductPlan) (w : Window) : Prop where
  lb : 257 ≤ p.left
  rb : 257 ≤ p.right
  ob : 257 ≤ p.out
  inner : 0 < p.inner
  rows : p.rows ≤ w.hi
  cols : p.cols ≤ w.hi
  innerWidth : p.inner ≤ w.hi
  out : p.out+p.rows*p.cols ≤ w.hi
  leftAddr : ∀ i < p.rows, ∀ k < p.inner, p.lhs i k < w.hi ∧ p.lhs i k ∉ p.area
  rightAddr : ∀ j < p.cols, ∀ k < p.inner, p.rhs k j < w.hi ∧ p.rhs k j ∉ p.area
  lbase : p.left ≤ w.hi
  rbase : p.right ≤ w.hi
  lstep : p.leftRow ≤ w.hi
  rstep : p.rightCol ≤ w.hi
  li : p.leftInner ≤ w.hi
  ri : p.rightInner ≤ w.hi

private structure ProductData (p : ProductPlan) (lhs rhs : ℕ → ℕ → ℤ) (m : Memory) : Prop where
  left : ∀ i < p.rows, ∀ k < p.inner, m (p.lhs i k) = lhs i k
  right : ∀ j < p.cols, ∀ k < p.inner, m (p.rhs k j) = rhs k j

private def ProductOut (p : ProductPlan) (lhs rhs : ℕ → ℕ → ℤ) (i j : ℕ) (m : Memory) :=
  ∀ r < p.rows, ∀ c < p.cols, (r < i ∨ r = i ∧ c < j) →
    m (p.result r c) = p.value lhs rhs r c

private theorem ProductData.keep {p : ProductPlan} {w : Window} {m u : Memory} {lhs rhs}
    (args : ProductRoom p w) (d : ProductData p lhs rhs m)
    (frame : SameOutside p.frame m u) : ProductData p lhs rhs u := by
  have keep (a : ℕ) (ha : 257 ≤ a) (hb : a ∉ p.area) : u a = m a := by
    apply frame
    intro member
    rcases Finset.mem_union.mp member with scratch | arr
    · simp only [productScratch,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton] at scratch
      omega
    · exact hb arr
  refine ⟨?_,?_⟩
  · intro i hi k hk
    rw [keep _ (by (unfold ProductPlan.lhs; have := args.lb; omega)) (args.leftAddr i hi k hk).2]
    exact d.left i hi k hk
  · intro j hj k hk
    rw [keep _ (by (unfold ProductPlan.rhs; have := args.rb; omega)) (args.rightAddr j hj k hk).2]
    exact d.right j hj k hk

private theorem result_address {p : ProductPlan} {w : Window}
    (layout : ProductRoom p w) {i j : ℕ} (hi : i < p.rows) (hj : j < p.cols) :
    p.out ≤ p.result i j ∧ p.result i j < p.out+p.rows*p.cols ∧ p.result i j < w.hi := by
  have bb := Nat.mul_le_mul_right p.cols (show i+1 ≤ p.rows by omega)
  simp only [Nat.add_mul,Nat.one_mul] at bb
  unfold ProductPlan.result
  have := layout.out
  omega

private def InColumns (p : ProductPlan) (lhs rhs : ℕ → ℕ → ℤ) (i j : ℕ) (m : Memory) :=
  ColumnWork (p.left+i*p.leftRow) (p.right+j*p.rightCol) (p.result i j) (p.cols-j)
    p.leftInner p.rightInner p.rightCol p.inner m ∧
    ProductData p lhs rhs m ∧ ProductOut p lhs rhs i j m

private theorem transfer_columns {p : ProductPlan} {lhs rhs : ℕ → ℕ → ℤ} {i j : ℕ}
    {m : Memory} {w : Window} (layout : ProductRoom p w) (h : InColumns p lhs rhs i j m) :
    InColumns p lhs rhs i j (m.update ctl 1) := by
  obtain ⟨s,dat,out⟩ := h
  have ctrl : ctl ∈ p.frame := by simp [ProductPlan.frame,productCells,productScratch,ctl_eq]
  refine ⟨?_,ProductData.keep layout dat ((SameOutside.refl _ _).update ctrl 1),?_⟩
  · obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := s
    simp [ColumnWork,Finsupp.update_apply,ctl_eq,a,b,c,d,e,f,g,h,i,j]
  · intro r hr c hc hh
    have lo := (result_address layout hr hc).1
    have top := layout.ob
    rw [Finsupp.update_apply,ite_eq_right (by rw [ctl_eq]; omega)]
    exact out r hr c hc hh

private theorem next_product_column {p : ProductPlan} {lhs rhs : ℕ → ℕ → ℤ}
    {w : Window} {i j T E : ℕ} (room : ProductRoom p w) (hi : i < p.rows) (hj : j < p.cols)
    (lw : ∀ r < p.rows, ∀ k < p.inner, (lhs r k).natAbs ≤ 2^T)
    (rw : ∀ c < p.cols, ∀ k < p.inner, (rhs k c).natAbs ≤ 2^T)
    (grow : p.inner*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width)
    (m : Memory) (before : InColumns p lhs rhs i j m) :
    Path w p.colFrame productColumn m (10*p.inner+11) (InColumns p lhs rhs i (j+1)) := by
  let xs := p.terms lhs rhs i j
  have len : xs.length = p.inner := by simp [xs,ProductPlan.terms]
  obtain ⟨state,values,previous⟩ := before
  let pl := p.left+i*p.leftRow
  let pr := p.right+j*p.rightCol
  let po := p.result i j
  have sb : p.cols-j = (p.cols-(j+1))+1 := by omega
  rw [sb] at state
  have lists : DotData m pl pr p.leftInner p.rightInner xs := by
    intro t ht
    have lt : t < p.inner := len ▸ ht
    simpa [xs,ProductPlan.terms,pl,pr,ProductPlan.lhs,ProductPlan.rhs] using
      And.intro (values.left i hi t lt) (values.right j hj t lt)
  have hl := room.lb
  have hr := room.rb
  have ho := room.ob
  have ⟨lower,middle,upper⟩ := result_address room hi hj
  have l0 : pl < w.hi := by simpa [pl,ProductPlan.lhs] using (room.leftAddr i hi 0 room.inner).1
  have r0 : pr < w.hi := by simpa [pr,ProductPlan.rhs] using (room.rightAddr j hj 0 room.inner).1
  have ar (x : ℕ) (h : x < xs.length) : pl+x*p.leftInner < w.hi ∧ pr+x*p.rightInner < w.hi := by
    have h' := len ▸ h
    exact ⟨(room.leftAddr i hi x h').1,(room.rightAddr j hj x h').1⟩
  obtain ⟨u,k,step,hk,frame,post,word⟩ := product_column xs len state lists
    (by change 257 ≤ pl; dsimp [pl]; omega) (by change 257 ≤ pr; dsimp [pr]; omega)
    (by change 257 ≤ p.result i j; omega)
    ar l0.le r0.le upper room.innerWidth room.li room.ri room.rstep
    (by have hq := room.cols; omega)
    (by
      intro q h
      obtain ⟨x,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨lw i hi x.val x.isLt,rw j hj x.val x.isLt⟩)
    grow width
  have sub : columnCells po 1 ⊆ p.colFrame :=
    in_column_cells lower (by change po < p.out+p.rows*p.cols at middle; omega)
  have bigger : p.colFrame ⊆ p.frame := in_product_cells le_rfl le_rfl
  refine ⟨u,k,step,hk,frame.mono sub,?_,values.keep room ((frame.mono sub).mono bigger),?_⟩
  · have eq : pr+p.rightCol = p.right+(j+1)*p.rightCol := by dsimp [pr]; ring
    have eu : po+1 = p.result i (j+1) := by dsimp [po,ProductPlan.result]; omega
    rwa [eq,eu] at post
  · intro r hr c hc h
    by_cases em : r = i ∧ c = j
    · rcases em with ⟨rfl,rfl⟩
      exact word
    · have prev : r < i ∨ r = i ∧ c < j := by omega
      have distinct : p.result r c < po := by
        rcases prev with rr|⟨rfl,hc⟩
        · have note := Nat.mul_le_mul_right p.cols (show r+1 ≤ i by omega)
          simp only [Nat.add_mul,Nat.one_mul] at note
          unfold po ProductPlan.result
          omega
        · unfold po ProductPlan.result; omega
      have addr : p.out ≤ p.result r c := (result_address room hr hc).1
      rw [frame _ (by simp [columnCells,columnScratch]; omega)]
      exact previous r hr c hc prev

end IntegerPreimage

namespace IntegerPreimage

private theorem columns_product {p : ProductPlan} {lhs rhs : ℕ → ℕ → ℤ}
    {w : Window} {i T E : ℕ} {m : Memory}
    (room : ProductRoom p w) (hi : i < p.rows)
    (lw : ∀ r < p.rows, ∀ k < p.inner, (lhs r k).natAbs ≤ 2^T)
    (rw : ∀ c < p.cols, ∀ k < p.inner, (rhs k c).natAbs ≤ 2^T)
    (grow : p.inner*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width)
    (entry : InColumns p lhs rhs i 0 m) :
    Path w p.colFrame (.whilePos 83 productColumn) m (p.cols*(10*p.inner+14)+3)
      (InColumns p lhs rhs i p.cols) := by
  have below : ctl < w.hi := by rw [ctl_eq]; have := room.ob; have := room.out; omega
  have mem : ctl ∈ p.colFrame := by simp [ProductPlan.colFrame,columnCells,columnScratch,ctl_eq]
  have step (j : ℕ) (h : j < p.cols) (m) (a : InColumns p lhs rhs i j m) :=
    next_product_column room hi h lw rw grow width m a
  have exec := counted (r := 83) below mem room.cols (InColumns p lhs rhs i)
    (fun _ _ _ h => h.1.2.2.2.2.2.2.2.2.1)
    (fun _ _ _ h => transfer_columns room h) step 0 (Nat.zero_le _) m entry
  simpa [Nat.add_assoc] using exec

private structure ProductRegs (p : ProductPlan) (m : Memory) : Prop where
  one : m 4 = 1
  zero : m 5 = 0
  inner : m 7 = p.inner
  left : m 70 = p.left
  right : m 71 = p.right
  out : m 72 = p.out
  lstep : m 73 = p.leftRow
  li : m 74 = p.leftInner
  rstep : m 75 = p.rightCol
  ri : m 76 = p.rightInner
  rows : m 77 = p.rows
  cols : m 78 = p.cols

private structure RowCursor (p : ProductPlan) (i : ℕ) (m : Memory) : Prop where
  left : m 80 = (p.left+i*p.leftRow : ℕ)
  count : m 81 = ((p.rows-i : ℕ) : ℤ)
  ptr : m 84 = (p.result i 0 : ℕ)

private def InRows (p : ProductPlan) (lhs rhs : ℕ → ℕ → ℤ) (i : ℕ) (m : Memory) :=
  ProductRegs p m ∧ RowCursor p i m ∧ ProductData p lhs rhs m ∧ ProductOut p lhs rhs i 0 m

private theorem ProductRegs.keep {p : ProductPlan} {m u : Memory} {d : Finset ℕ}
    (r : ProductRegs p m) (h : SameOutside d m u) (safe : ∀ i ∈ d, 78 < i) : ProductRegs p u := by
  have keep (i : ℕ) (lo : i ≤ 78) := h i (fun hi => by have := safe i hi; omega)
  exact ⟨(keep 4 (by decide)).trans r.one,(keep 5 (by decide)).trans r.zero,(keep 7 (by decide)).trans r.inner,
    (keep 70 (by decide)).trans r.left,(keep 71 (by decide)).trans r.right,(keep 72 (by decide)).trans r.out,
    (keep 73 (by decide)).trans r.lstep,(keep 74 (by decide)).trans r.li,
    (keep 75 (by decide)).trans r.rstep,(keep 76 (by decide)).trans r.ri,
    (keep 77 (by decide)).trans r.rows,(keep 78 (by decide)).trans r.cols⟩

private theorem start_product_row {p : ProductPlan} {w : Window} {m : Memory}
    (room : ProductRoom p w) (g : ProductRegs p m) :
    Path w ({82,83}:Finset ℕ) (block [move 82 71,move 83 78]) m 2
      (fun u => u 82 = p.right ∧ u 83 = p.cols) := by
  have pW := addressWord w room.rbase
  have cW := addressWord w room.cols
  have top : 256 < w.hi := by have := room.ob; have := room.out; omega
  have z : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have ptr := g.right; have count := g.cols; have zero := g.zero
  apply Path.block (paid := by decide)
  · unfold move; candidate_eval
  · unfold move; candidate_eval
  · unfold move; candidate_eval

private theorem end_product_row {p : ProductPlan} {w : Window} {m : Memory} {i : ℕ}
    (room : ProductRoom p w) (r : ProductRegs p m) (hi : i < p.rows)
    (lp : m 80 = (p.left+i*p.leftRow : ℕ)) (co : m 81 = ((p.rows-i : ℕ) : ℤ))
    (op : m 84 = (p.result (i+1) 0 : ℕ)) (lr : p.left+i*p.leftRow ≤ w.hi) :
    Path w ({80,81}:Finset ℕ) (block [.add 80 80 73,.sub 81 81 4]) m 2 (RowCursor p (i+1)) := by
  have top : 256 < w.hi := by have := room.ob; have := room.out; omega
  have wp := addressWord w lr
  have wp' : bits ((p.left:ℤ)+i*p.leftRow) ≤ (w.env 0).width := by exact_mod_cast wp
  have wr := addressWord w room.lstep
  have wc := addressWord w ((Nat.sub_le p.rows i).trans room.rows)
  have wc' : bits ((p.rows:ℤ)-i) ≤ (w.env 0).width := by
    rw [← Nat.cast_sub hi.le]
    exact wc
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have one := r.one
  have stride := r.lstep
  apply Path.block (paid := by decide)
  · candidate_eval
  · candidate_eval
  · refine ⟨?_,?_,?_⟩
    all_goals candidate_eval
    all_goals ring

private theorem product_row {p : ProductPlan} {lhs rhs : ℕ → ℕ → ℤ}
    {w : Window} {i T E : ℕ}
    (room : ProductRoom p w) (hi : i < p.rows) (cols : 0 < p.cols)
    (lw : ∀ r < p.rows, ∀ k < p.inner, (lhs r k).natAbs ≤ 2^T)
    (rw : ∀ c < p.cols, ∀ k < p.inner, (rhs k c).natAbs ≤ 2^T)
    (grow : p.inner*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width)
    (m : Memory) (entry : InRows p lhs rhs i m) :
    Path w p.frame productRow m (p.cols*(10*p.inner+14)+7)
      (InRows p lhs rhs (i+1)) := by
  obtain ⟨cfg,cursor,data,result⟩ := entry
  have area (j : ℕ) (l : j < p.rows) (k : ℕ) (h : k < p.cols) :
      257 ≤ p.result j k := room.ob.trans (result_address room l h).1
  obtain ⟨u,k,setup,hk,fu,addr,ct⟩ := start_product_row room cfg
  have init : InColumns p lhs rhs i 0 u := by
    have keep := cfg.keep fu (by decide)
    have rd := data.keep room (fu.mono (by
      intro x h
      exact Finset.mem_union_left _ ((by decide : ({82,83}:Finset ℕ) ⊆ productScratch) h)))
    refine ⟨⟨keep.one,keep.zero,keep.inner,keep.li,keep.rstep,keep.ri,
      (fu 80 (by decide)).trans cursor.left,by simpa using addr,by simpa using ct,
      (fu 84 (by decide)).trans cursor.ptr⟩,rd,?_⟩
    intro r hr c hc h
    rw [fu _ (by have := area r hr c hc; simp; omega)]
    exact result r hr c hc h
  obtain ⟨v,l,colsRun,hl,fv,last,still,ans⟩ := columns_product room hi lw rw grow width init
  have static (x : ℕ) (hx : x ≤ 81) : v x = u x := by
    apply fv x
    have q := room.ob
    simp [ProductPlan.colFrame,columnCells,columnScratch]
    omega
  have regs := (cfg.keep fu (by decide)).keep fv (by
    intro x hx
    have b := room.ob
    simp [ProductPlan.colFrame,columnCells,columnScratch] at hx
    omega)
  have ce : v 84 = (p.result (i+1) 0 : ℕ) := by
    have z := last.2.2.2.2.2.2.2.2.2
    have e : p.result i p.cols = p.result (i+1) 0 := by unfold ProductPlan.result; ring
    rwa [e] at z
  have lptr : v 80 = (p.left+i*p.leftRow : ℕ) := (static 80 (by decide)).trans
    ((fu 80 (by decide)).trans cursor.left)
  have counter : v 81 = ((p.rows-i : ℕ) : ℤ) := (static 81 (by decide)).trans
    ((fu 81 (by decide)).trans cursor.count)
  have lr : p.left+i*p.leftRow ≤ w.hi := by
    simpa [ProductPlan.lhs] using (room.leftAddr i hi 0 room.inner).1.le
  obtain ⟨z,j,bump,hj,fz,new⟩ := end_product_row room regs hi lptr counter ce lr
  have liftU : ({82,83}:Finset ℕ) ⊆ p.frame := fun _ h =>
    Finset.mem_union_left _ ((by decide : ({82,83}:Finset ℕ) ⊆ productScratch) h)
  have liftZ : ({80,81}:Finset ℕ) ⊆ p.frame := fun _ h =>
    Finset.mem_union_left _ ((by decide : ({80,81}:Finset ℕ) ⊆ productScratch) h)
  have liftV : p.colFrame ⊆ p.frame := in_product_cells le_rfl le_rfl
  refine ⟨z,k+(l+j),setup.seq (colsRun.seq bump),by omega,
    (fu.mono liftU).trans ((fv.mono liftV).trans (fz.mono liftZ)),
    regs.keep fz (by decide),new,still.keep room (fz.mono liftZ),?_⟩
  intro r hr c hc h
  rw [fz _ (by have := area r hr c hc; simp; omega)]
  exact ans r hr c hc (by omega)

end IntegerPreimage

namespace IntegerPreimage

private theorem start_product {p : ProductPlan} {w : Window} {m : Memory}
    (room : ProductRoom p w) (r : ProductRegs p m) :
    Path w ({80,81,84}:Finset ℕ) (block [move 80 70,move 81 77,move 84 72]) m 3 (RowCursor p 0) := by
  have hi : 256 < w.hi := by have := room.ob; have := room.out; omega
  have wp := addressWord w room.lbase
  have wo := addressWord w (Nat.le_trans (Nat.le_add_right ..) room.out)
  have wr := addressWord w room.rows
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have left := r.left; have right := r.out; have rows := r.rows; have zero := r.zero
  apply Path.block (paid := by decide)
  · unfold move; candidate_eval
  · unfold move; candidate_eval
  · refine ⟨?_,?_,?_⟩ <;> (unfold move; candidate_eval)
    all_goals simp [ProductPlan.result]

private theorem transfer_rows {p : ProductPlan} {lhs rhs : ℕ → ℕ → ℤ}
    {w : Window} {m : Memory} {i : ℕ} (room : ProductRoom p w)
    (x : InRows p lhs rhs i m) : InRows p lhs rhs i (m.update ctl 1) := by
  have f : SameOutside ({256}:Finset ℕ) m (m.update ctl 1) :=
    (SameOutside.refl _ _).update (by decide) _
  have lift : ({256}:Finset ℕ) ⊆ p.frame := by
    intro a h
    simp [ProductPlan.frame,productCells,productScratch] at h ⊢
    omega
  obtain ⟨r,c,data,out⟩ := x
  refine ⟨r.keep f (by decide),⟨(f 80 (by decide)).trans c.left,
    (f 81 (by decide)).trans c.count,(f 84 (by decide)).trans c.ptr⟩,
    data.keep room (f.mono lift),?_⟩
  intro j hj k hk hl
  have x := (result_address room hj hk).1
  have above := room.ob
  rw [f _ (by simp; omega)]
  exact out j hj k hk hl

private theorem product_spec {p : ProductPlan} {lhs rhs : ℕ → ℕ → ℤ} {w : Window} {m : Memory} {T E : ℕ}
    (room : ProductRoom p w) (cols : 0 < p.cols) (r : ProductRegs p m) (read : ProductData p lhs rhs m)
    (lw : ∀ i < p.rows, ∀ k < p.inner, (lhs i k).natAbs ≤ 2^T)
    (rw : ∀ j < p.cols, ∀ k < p.inner, (rhs k j).natAbs ≤ 2^T)
    (grow : p.inner*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w p.frame product m (p.rows*(p.cols*(10*p.inner+14)+10)+6)
      (fun u => ProductRegs p u ∧ ProductData p lhs rhs u ∧ ProductOut p lhs rhs p.rows 0 u) := by
  have hi : ctl < w.hi := by rw [ctl_eq]; have h := room.ob; have h' := room.out; omega
  have ctrl : ctl ∈ p.frame := by simp [ProductPlan.frame,productCells,productScratch,ctl_eq]
  obtain ⟨u,j,init,hj,fu,out⟩ := start_product room r
  have lift : ({80,81,84}:Finset ℕ) ⊆ p.frame :=
    fun _ h => Finset.mem_union_left _ ((by decide : ({80,81,84}:Finset ℕ) ⊆ productScratch) h)
  have start : InRows p lhs rhs 0 u := ⟨r.keep fu (by decide),out,read.keep room (fu.mono lift),
    by intro _ _ _ _ h; omega⟩
  have body (i : ℕ) (hi : i < p.rows) (u : Memory) (a : InRows p lhs rhs i u) :=
    product_row room hi cols lw rw grow width u a
  obtain ⟨z,k,loop,hk,fz,regs,_,input,result⟩ := counted (r := 81) hi ctrl room.rows (InRows p lhs rhs)
    (fun _ _ _ h => h.2.1.count) (fun _ _ _ h => transfer_rows room h) body 0 (Nat.zero_le _) _ start
  exact ⟨z,j+k,init.seq loop,by simp [Nat.add_assoc] at hk; omega,(fu.mono lift).trans fz,regs,input,result⟩

end IntegerPreimage

namespace IntegerPreimage
open scoped Matrix

private theorem scale_setup {w : Window} {m : Memory} {p q k D : ℕ} (src dst cnt : Fin 256)
    (sc : src.val < 60) (dc : dst.val < 60) (cc : cnt.val < 60)
    (sp : m src.val = p) (dp : m dst.val = q) (kp : m cnt.val = k)
    (one : m 4 = 1) (two : m 6 = 2) (zero : m 5 = 0) (den : m 49 = D)
    (wp : p ≤ w.hi) (wq : q ≤ w.hi) (wk : k ≤ w.hi) (hi : 256 < w.hi) :
    Path w scaleScratch (block [move 60 src,move 61 dst,move 62 cnt]) m 3 (ScaleState p q k D) := by
  have s := addressWord w wp
  have d := addressWord w wq
  have k := addressWord w wk
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have dst0 : dst.val ≠ 60 := by omega
  have cnt0 : cnt.val ≠ 60 := by omega
  have cnt1 : cnt.val ≠ 61 := by omega
  apply Path.block (paid := by simp)
  · unfold move; candidate_eval
  · unfold move scaleScratch; candidate_eval
  · unfold move ScaleState; candidate_eval

private theorem scaled_array {w : Window} {m : Memory} {p q D T E : ℕ} (xs : List ℚ)
    (src dst cnt : Fin 256) (sc : src.val < 60) (dc : dst.val < 60) (cc : cnt.val < 60)
    (sp : m src.val = p) (dp : m dst.val = q) (kp : m cnt.val = xs.length)
    (one : m 4 = 1) (two : m 6 = 2) (zero : m 5 = 0) (den : m 49 = D)
    (read : Coordinates m p 2 xs) (lo : 257 ≤ p) (sep : p+2*xs.length ≤ q) (room : q+xs.length ≤ w.hi)
    (each : ∀ x ∈ xs, (Ratio.ofRat x).small T) (dw : D ≤ 2^E) (width : T+E+1 ≤ (w.env 0).width) :
    Path w (scaleCells q xs.length) (scaleArray src dst cnt) m (12*xs.length+6)
      (fun u => ReadWords u q (xs.map (cleared D))) := by
  obtain ⟨u,k,initial,hk,fu,ready⟩ := scale_setup (w := w) src dst cnt sc dc cc sp dp kp one two zero den
    (by omega) (by omega) (by omega) (by omega)
  have data := read.keep fu (by intro i hi; simp [scaleScratch]; omega)
  obtain ⟨z,j,loop,hj,fz,val⟩ := scale_loop xs ready data lo (by omega) sep room each dw width
  exact ⟨z,k+j,initial.seq loop,by omega,(fu.mono Finset.subset_union_left).trans fz,val⟩

private theorem fraction_coordinates {qs : List ℚ} {p : ℕ} {m : Memory}
    (read : ReadWords m p (fractionWords qs)) : Coordinates m p 2 qs := by
  intro i hi
  have x := fractionWords_get qs i hi
  have a := read (2*i) (by rw [fractionWords_length]; omega)
  have b := read (2*i+1) (by rw [fractionWords_length]; omega)
  rw [x.1] at a
  rw [x.2] at b
  convert And.intro a b using 2 <;> (congr 1; omega)

private theorem matrixRead {a : Input} {w : Window} {b : Candidate a.B} {v : Vec a.n} {m : Memory}
    (p : PacketData w (updateWords a b v) m) :
    Coordinates m (w.ptr+3) 2 (matrixValues a.B) := by
  let pre := [1,(a.n:ℤ)]
  let xs := fractionWords (matrixValues a.B)
  let tail := wordsV b.val++wordsV v
  have raw : updateWords a b v = pre ++ xs ++ tail := by
    simp [pre,xs,tail,updateWords,updatePrefix,basis_fraction,List.append_assoc]
  exact fraction_coordinates (in_packet pre xs tail (raw ▸ p))

private theorem den_product_bound {qs : List ℚ} {T : ℕ}
    (safe : ∀ q ∈ qs, (Ratio.ofRat q).small T) : (qs.map Rat.den).prod ≤ 2^(qs.length*T) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.add_mul,Nat.one_mul,pow_add]
    rw [mul_comm (q.den)]
    exact Nat.mul_le_mul (ih (fun r hr => safe r (by simp [hr]))) (safe q (by simp)).2

private theorem matrixValue_bits (a : Input) (q : ℚ) (h : q ∈ matrixValues a.B) :
    (Ratio.ofRat q).small (payloadBits a) := by
  obtain ⟨row,contains,mem⟩ := List.mem_flatten.mp h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp contains
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp mem
  exact hj ▸ seed_words a i j

private def denWidth (a : Input) := (a.n*a.n+a.n)*payloadBits a

private theorem common_den_bound (a : Input) (v : Vec a.n)
    (vw : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) : commonDen a v ≤ 2^denWidth a := by
  have wd : ((List.ofFn v).map Rat.den).prod ≤ 2^(a.n*payloadBits a) := by
    simpa using den_product_bound (qs := List.ofFn v) (T := payloadBits a) (by
      intro q h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact word_vec_rat v vw i)
  have md : ((matrixValues a.B).map Rat.den).prod ≤ 2^((a.n*a.n)*payloadBits a) := by
    simpa only [matrixValues_length] using den_product_bound (matrixValue_bits a)
  unfold commonDen matrixDen vectorDen denWidth
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul md wd

end IntegerPreimage

namespace IntegerPreimage

private def normalizationCells (p n : ℕ) := denCells ∪ scaleCells p (n*n+n)

private theorem normalize_packets {a : Input} {w : Window} {b : Candidate a.B} {v : Vec a.n} {m : Memory}
    (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (work : Workspace w a.n (entryEnd w (updateWords a b v)) m) (size : sized w a 2 (updateWords a b v))
    (vw : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) (width : payloadBits a+denWidth a+1 ≤ (w.env 0).width) :
    let p := entryEnd w (updateWords a b v)
    Path w (normalizationCells p a.n) clearFractions m (19*(a.n*a.n+a.n)+22)
      (fun u => ReadWords u p ((matrixValues a.B).map (cleared (commonDen a v))) ∧
        ReadWords u (p+a.n*a.n) ((List.ofFn v).map (cleared (commonDen a v)))) := by
  let p := entryEnd w (updateWords a b v)
  let mat := matrixValues a.B
  let vec := List.ofFn v
  let raw := w.ptr+3
  let cand := proposedAt w a
  have above := w.above
  have endAt : p = cand+2*a.n := by
    dsimp [p,cand,entryEnd,proposedAt,incumbentAt]
    rw [update_word_count]
    omega
  have mlen : mat.length = a.n*a.n := matrixValues_length _
  have vlen : vec.length = a.n := List.length_ofFn
  have aroom : p+4*(a.n*a.n)+2*a.n ≤ w.hi := workspace_capacity a size
  have rawEnd : raw+2*mat.length ≤ p := by
    rw [mlen,endAt]
    unfold raw cand proposedAt incumbentAt
    omega
  have atV : 257 ≤ cand := by unfold cand proposedAt incumbentAt; omega
  have vFit : cand+2*vec.length ≤ p := by rw [endAt,vlen]
  have rawRead : Coordinates m raw 2 mat := matrixRead data
  have vecRead : Coordinates m cand 2 vec := vector_coordinates v (read_update_new data)
  have vw' (q : ℚ) (h : q ∈ vec) : (Ratio.ofRat q).small (payloadBits a) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact word_vec_rat v vw i
  have denCap := common_den_bound a v vw
  have ca : 1*(mat.map Rat.den).prod ≤ 2^denWidth a := by
    rw [Nat.one_mul]
    exact (Nat.le_mul_of_pos_right _ (den_positive vec)).trans denCap
  have wd : max (payloadBits a) (denWidth a)+1 ≤ (w.env 0).width :=
    (Nat.add_le_add_right (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) 1).trans width
  obtain ⟨u,k,denB,hk,fu,pd⟩ := denominator_product mat 51 50 work.raw (mlen.symm ▸ work.square)
    (by decide) regs.one regs.zero regs.two work.den rawRead (by change 257 ≤ w.ptr+3; omega)
    (by omega) (by rw [mlen]; omega) (fun q h => (matrixValue_bits a q h).2) ca wd
  have keep (q : ℕ) (h : q ≤ 48) : u q = m q := fu q (by simp [denCells]; omega)
  have vc' := vecRead.keep fu (by intro i h; simp [denCells]; omega)
  have Bden : u 49 = matrixDen a := by simpa [matrixDen,mat] using pd
  obtain ⟨t,l,denV,hl,ft,fullDen⟩ := denominator_product vec 39 7
    ((keep 39 (by decide)).trans regs.proposed) ((keep 7 (by decide)).trans (vlen.symm ▸ regs.dim))
    (by decide) ((keep 4 (by decide)).trans regs.one) ((keep 5 (by decide)).trans regs.zero)
    ((keep 6 (by decide)).trans regs.two) Bden vc' atV (by omega) (by rw [vlen]; omega)
    (fun q h => (vw' q h).2) denCap wd
  have frame := fu.trans ft
  have rawNow := rawRead.keep frame (by intro i h; dsimp [raw]; simp [denCells]; omega)
  have keep' (x : ℕ) (h : x ∉ denCells) : t x = m x := frame x h
  obtain ⟨x,e,scaleB,he,fx,matOut⟩ := scaled_array mat 51 43 50 (by decide) (by decide) (by decide)
    ((keep' 51 (by decide)).trans work.raw) ((keep' 43 (by decide)).trans work.mat)
    ((keep' 50 (by decide)).trans (mlen.symm ▸ work.square))
    ((keep' 4 (by decide)).trans regs.one) ((keep' 6 (by decide)).trans regs.two)
    ((keep' 5 (by decide)).trans regs.zero) fullDen rawNow (by change 257 ≤ w.ptr+3; omega)
    rawEnd (by rw [mlen]; omega) (matrixValue_bits a) denCap width
  have hroom : 257 ≤ p := by rw [endAt]; omega
  have stable (r : ℕ) (lo : r ≤ 49) : x r = t r := fx r (by simp [scaleCells,scaleScratch]; omega)
  have rv := (vecRead.keep frame (by intro i h; simp [denCells]; omega)).keep fx (by
    intro i h
    simp [scaleCells,scaleScratch]
    have q : cand+i*2+1 < p := by rw [endAt]; rw [vlen] at h; omega
    omega)
  obtain ⟨z,j,scaleV,hj,fz,vecOut⟩ := scaled_array vec 39 44 7 (by decide) (by decide) (by decide)
    (((stable 39 (by decide)).trans (keep' 39 (by decide))).trans regs.proposed)
    (((stable 44 (by decide)).trans (keep' 44 (by decide))).trans work.vector)
    (((stable 7 (by decide)).trans (keep' 7 (by decide))).trans (vlen.symm ▸ regs.dim))
    (((stable 4 (by decide)).trans (keep' 4 (by decide))).trans regs.one)
    (((stable 6 (by decide)).trans (keep' 6 (by decide))).trans regs.two)
    (((stable 5 (by decide)).trans (keep' 5 (by decide))).trans regs.zero)
    ((stable 49 (by decide)).trans fullDen) rv atV (by omega) (by rw [vlen]; omega) vw' denCap width
  have include₁ : scaleCells p mat.length ⊆ normalizationCells p a.n := by
    intro i h
    simp only [scaleCells,normalizationCells,Finset.mem_union,Finset.mem_Ico,mlen] at h ⊢
    exact Or.inr (h.imp_right (by intro k; omega))
  have include₂ : scaleCells (p+a.n*a.n) vec.length ⊆ normalizationCells p a.n := by
    intro i h
    simp only [scaleCells,normalizationCells,Finset.mem_union,Finset.mem_Ico,vlen] at h ⊢
    exact Or.inr (h.imp_right (by intro k; omega))
  rw [mlen] at hk he
  rw [vlen] at hl hj
  refine ⟨z,k+(l+(e+j)),denB.seq (denV.seq (scaleB.seq scaleV)),by omega,
    (frame.mono Finset.subset_union_left).trans ((fx.mono include₁).trans (fz.mono include₂)),?_,vecOut⟩
  intro i hi
  have h := hi
  simp only [List.length_map,matrixValues_length] at h
  rw [fz _ (by simp [scaleCells,scaleScratch]; omega)]
  exact matOut i hi

end IntegerPreimage

namespace IntegerPreimage

private def productWithCells (p : ProductPlan) := Finset.Ico 70 79 ∪ p.frame

private theorem trio_spec {w : Window} {m : Memory} {x y z : ℤ}
    (da db dc a b c : Fin 256)
    (ha : 70 ≤ da.val) (hb : 70 ≤ db.val) (hc : 70 ≤ dc.val)
    (alo : a.val < 70) (blo : b.val < 70) (clo : c.val < 70)
    (ab : da.val ≠ db.val) (ac : da.val ≠ dc.val) (bc : db.val ≠ dc.val)
    (xa : m a.val = x) (ya : m b.val = y) (za : m c.val = z)
    (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width)
    (wz : bits z ≤ (w.env 0).width) (zero : m 5 = 0) (hi : 256 < w.hi) :
    Path w ({da.val,db.val,dc.val}:Finset ℕ) (block (moveTrio da db dc a b c)) m 3
      (fun u => u da.val = x ∧ u db.val = y ∧ u dc.val = z) := by
  have A := a.isLt; have B := b.isLt; have C := c.isLt
  have D := da.isLt; have E := db.isLt; have F := dc.isLt
  have a0 : a.val ≠ da.val := by omega
  have a1 : b.val ≠ da.val := by omega
  have a2 : c.val ≠ da.val := by omega
  have a3 : c.val ≠ db.val := by omega
  have d0 : 5 ≠ da.val := by omega
  have d1 : 5 ≠ db.val := by omega
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  apply Path.block (paid := by simp [moveTrio])
  · unfold moveTrio move; candidate_eval
  · unfold moveTrio move; candidate_eval
  · unfold moveTrio move; candidate_eval

private theorem product_with_setup {p : ProductPlan} {w : Window} {m : Memory}
    (a b c d e f g h j : Fin 256)
    (early : ∀ r ∈ [a,b,c,d,e,f,g,h,j], r.val < 70)
    (m_a : m a.val = p.left) (m_b : m b.val = p.right) (m_c : m c.val = p.out)
    (m_d : m d.val = p.leftRow) (m_e : m e.val = p.leftInner)
    (m_f : m f.val = p.rightCol) (m_g : m g.val = p.rightInner)
    (m_h : m h.val = p.rows) (m_j : m j.val = p.cols)
    (one : m 4 = 1) (zero : m 5 = 0) (inner : m 7 = p.inner) (room : ProductRoom p w) :
    Path w (Finset.Ico 70 79) (productSetup a b c d e f g h j) m 9 (ProductRegs p) := by
  have hi : 256 < w.hi := by have := room.ob; have := room.out; omega
  have baseW := addressWord w ((Nat.le_add_right ..).trans room.out)
  obtain ⟨u,k,first,hk,fu,x,y,z⟩ := trio_spec (w := w) 70 71 72 a b c
    (by decide) (by decide) (by decide) (early a (by simp)) (early b (by simp)) (early c (by simp))
    (by decide) (by decide) (by decide) m_a m_b m_c
    (addressWord w room.lbase) (addressWord w room.rbase) baseW zero hi
  have r1 (r : Fin 256) (lt : r.val < 70) : u r.val = m r.val := fu _ (by simp; omega)
  have zero' := (fu 5 (by decide)).trans zero
  obtain ⟨v,l,mid,hl,fv,pq,rs,st⟩ := trio_spec (w := w) 73 74 75 d e f
    (by decide) (by decide) (by decide) (early d (by simp)) (early e (by simp)) (early f (by simp))
    (by decide) (by decide) (by decide)
    ((r1 d (early d (by simp))).trans m_d) ((r1 e (early e (by simp))).trans m_e)
    ((r1 f (early f (by simp))).trans m_f)
    (addressWord w room.lstep) (addressWord w room.li) (addressWord w room.rstep) zero' hi
  have r2 (r : Fin 256) (lt : r.val < 70) : v r.val = m r.val :=
    (fv _ (by simp; omega)).trans (r1 r lt)
  obtain ⟨t,k',last,hk',ft,ex,ey,ez⟩ := trio_spec (w := w) 76 77 78 g h j
    (by decide) (by decide) (by decide) (early g (by simp)) (early h (by simp)) (early j (by simp))
    (by decide) (by decide) (by decide)
    ((r2 g (early g (by simp))).trans m_g) ((r2 h (early h (by simp))).trans m_h)
    ((r2 j (early j (by simp))).trans m_j)
    (addressWord w room.ri) (addressWord w room.rows) (addressWord w room.cols)
    ((fv 5 (by decide)).trans zero') hi
  have frame := (fu.mono (by decide : ({70,71,72}:Finset ℕ) ⊆ Finset.Ico 70 79)).trans
    ((fv.mono (by decide : ({73,74,75}:Finset ℕ) ⊆ Finset.Ico 70 79)).trans
      (ft.mono (by decide : ({76,77,78}:Finset ℕ) ⊆ Finset.Ico 70 79)))
  have keep (a : ℕ) (hi : a < 70) : t a = m a := frame a (by simp; omega)
  refine ⟨t,k+(l+k'),first.seq (mid.seq last),by omega,frame,?_,?_,?_,?_,?_,?_,?_,?_,?_,ex,ey,ez⟩
  · exact (keep 4 (by decide)).trans one
  · exact (keep 5 (by decide)).trans zero
  · exact (keep 7 (by decide)).trans inner
  · exact ((ft 70 (by decide)).trans (fv 70 (by decide))).trans x
  · exact ((ft 71 (by decide)).trans (fv 71 (by decide))).trans y
  · exact ((ft 72 (by decide)).trans (fv 72 (by decide))).trans z
  · exact (ft 73 (by decide)).trans pq
  · exact (ft 74 (by decide)).trans rs
  · exact (ft 75 (by decide)).trans st

private theorem product_with_spec {p : ProductPlan} {lhs rhs : ℕ → ℕ → ℤ}
    {w : Window} {m : Memory} {T E : ℕ}
    (a b c d e f g h j : Fin 256) (early : ∀ r ∈ [a,b,c,d,e,f,g,h,j], r.val < 70)
    (m_a : m a.val = p.left) (m_b : m b.val = p.right) (m_c : m c.val = p.out)
    (m_d : m d.val = p.leftRow) (m_e : m e.val = p.leftInner)
    (m_f : m f.val = p.rightCol) (m_g : m g.val = p.rightInner)
    (m_h : m h.val = p.rows) (m_j : m j.val = p.cols)
    (one : m 4 = 1) (zero : m 5 = 0) (inner : m 7 = p.inner)
    (room : ProductRoom p w) (cols : 0 < p.cols) (read : ProductData p lhs rhs m)
    (lw : ∀ i < p.rows, ∀ k < p.inner, (lhs i k).natAbs ≤ 2^T)
    (rw : ∀ j < p.cols, ∀ k < p.inner, (rhs k j).natAbs ≤ 2^T)
    (grow : p.inner*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w (productWithCells p) (productWith a b c d e f g h j) m
      (p.rows*(p.cols*(10*p.inner+14)+10)+15)
      (fun u => ProductData p lhs rhs u ∧ ProductOut p lhs rhs p.rows 0 u) := by
  obtain ⟨u,k,setup,hk,fu,regs⟩ := product_with_setup a b c d e f g h j early
    m_a m_b m_c m_d m_e m_f m_g m_h m_j one zero inner room
  have rd : ProductData p lhs rhs u := by
    refine ⟨?_,?_⟩
    · intro i hi k hk
      have low : 257 ≤ p.lhs i k := by unfold ProductPlan.lhs; have := room.lb; omega
      rw [fu _ (by simp; omega)]
      exact read.left i hi k hk
    · intro j hj k hk
      have low : 257 ≤ p.rhs k j := by unfold ProductPlan.rhs; have := room.rb; omega
      rw [fu _ (by simp; omega)]
      exact read.right j hj k hk
  obtain ⟨v,l,run,hl,final,_,read',out⟩ := product_spec room cols regs rd lw rw grow width
  exact ⟨v,k+l,setup.seq run,by omega,
    (fu.mono Finset.subset_union_left).trans (final.mono Finset.subset_union_right),read',out⟩

end IntegerPreimage

namespace IntegerPreimage
open scoped Matrix

private def traceCells : Finset ℕ := {60,62,63,64,108,256}
private def traceBody : Ops := [.load 63 60,.add 108 108 63,.add 60 60 64,.sub 62 62 4]
private def TraceState (p step left : ℕ) (acc : ℤ) (m : Memory) :=
  m 60 = p ∧ m 62 = left ∧ m 64 = step ∧ m 108 = acc ∧ m 4 = 1

private theorem trace_item {w : Window} {m : Memory} {p step k : ℕ} {acc x : ℤ}
    (st : TraceState p step (k+1) acc m) (read : m p = x)
    (lo : 257 ≤ p) (hi : p < w.hi) (sw : step ≤ w.hi) (kw : k+1 ≤ w.hi)
    (wx : bits x ≤ (w.env 0).width) (wa : bits acc ≤ (w.env 0).width) :
    Path w traceCells (block traceBody) m 4 (TraceState (p+step) step k (acc+x)) := by
  obtain ⟨p0,k0,s0,a0,one⟩ := st
  have wp := addressWord w hi.le
  have ws := addressWord w sw
  have wk := addressWord w kw
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  apply Path.block (paid := by decide)
  · unfold traceBody; candidate_eval
  · unfold traceBody traceCells; candidate_eval
  · unfold traceBody TraceState; candidate_eval

private theorem trace_loop {w : Window} {m : Memory} {p step T E : ℕ} {acc : ℤ} (xs : List ℤ)
    (st : TraceState p step xs.length acc m) (sw : step ≤ w.hi)
    (lo : 257 ≤ p) (hi : ∀ i < xs.length, p+i*step < w.hi) (kw : xs.length ≤ w.hi)
    (read : ∀ i (lt : i < xs.length), m (p+i*step) = xs[i])
    (each : ∀ x ∈ xs, x.natAbs ≤ 2^T) (cap : acc.natAbs+xs.length*2^T ≤ 2^E)
    (width : max T E+1 ≤ (w.env 0).width) (bh : ctl < w.hi) :
    Path w traceCells (.whilePos 62 (block traceBody)) m (7*xs.length+3)
      (fun u => u 108 = acc+xs.sum) := by
  have owns : ctl ∈ traceCells := by decide
  induction xs generalizing p m acc with
  | nil =>
    have off : m 62 = 0 := st.2.1
    have word : bits (m 62) ≤ (w.env 0).width := by rw [off]; exact Nat.zero_le _
    refine ⟨_,3,Steps.whileDone (r := 62) (by simp [off]) bh word,by decide,
      (SameOutside.refl _ _).update owns _,?_⟩
    simp [Finsupp.update_apply,ctl_eq,st.2.2.2.1]
  | cons x xs ih =>
    have mat : m p = x := by
      have r := read 0 (by simp)
      change m (p+0*step) = x at r
      simpa using r
    have pos : 0 < m 62 := by rw [st.2.1]; simp
    have gw : bits (m 62) ≤ (w.env 0).width := st.2.1 ▸ addressWord w kw
    have wx := expWord (each x (by simp)) (show T+1 ≤ (w.env 0).width by omega)
    have wa : bits acc ≤ (w.env 0).width := expWord (by omega : acc.natAbs ≤ 2^E) (by omega)
    obtain ⟨u,k,run,hk,fu,out⟩ := trace_item st mat lo (by simpa using hi 0 (by simp)) sw kw wx wa
    have next : TraceState (p+step) step xs.length (acc+x) (u.update ctl 1) := by
      obtain ⟨a,b,c,d,e⟩ := out
      simp [TraceState,Finsupp.update_apply,ctl_eq,a,b,c,d,e]
    have frame := fu.update owns 1
    have addresses (i : ℕ) : p+step+i*step = p+(i+1)*step := by ring
    have keep (i : ℕ) (h : i < xs.length) : (u.update ctl 1) (p+step+i*step) = xs[i] := by
      rw [frame _ (by simp [traceCells]; omega),addresses]
      have e := read (i+1) (by simp; omega)
      change m (p+(i+1)*step) = xs[i] at e
      exact e
    have cap' : (acc+x).natAbs+xs.length*2^T ≤ 2^E := by
      have z := Int.natAbs_add_le acc x
      have y := each x (by simp)
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at cap
      omega
    obtain ⟨z,j,loop,hj,fz,ans⟩ := ih next (by omega) (by intro i h; rw [addresses]; exact hi (i+1) (by simp; omega))
      (by simp at kw; omega) keep (fun y hy => each y (by simp [hy])) cap'
    exact ⟨z,1+k+2+j,Steps.whileMore (r := 62) pos bh gw run loop,by simp; omega,
      frame.trans fz,by simpa [add_assoc] using ans⟩

private theorem trace_start {w : Window} {m : Memory} {p n : ℕ}
    (base : m 48 = p) (dim : m 7 = n) (one : m 4 = 1) (zero : m 5 = 0)
    (pW : p ≤ w.hi) (nW : n ≤ w.hi) (hi : 256 < w.hi) :
    Path w traceCells (block [move 60 48,move 62 7,.const 108 0,.add 64 7 4]) m 4
      (TraceState p (n+1) n 0) := by
  have wp := addressWord w pW
  have wn := addressWord w nW
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  apply Path.block (paid := by decide)
  · unfold move; candidate_eval
  · unfold move traceCells; candidate_eval
  · unfold move TraceState; candidate_eval

private theorem trace_spec {w : Window} {m : Memory} {p T E : ℕ} (xs : List ℤ)
    (base : m 48 = p) (dim : m 7 = xs.length) (one : m 4 = 1) (zero : m 5 = 0)
    (lo : 257 ≤ p) (pW : p ≤ w.hi) (nW : xs.length+1 ≤ w.hi)
    (room : ∀ i < xs.length, p+i*(xs.length+1) < w.hi)
    (read : ∀ i (h : i < xs.length), m (p+i*(xs.length+1)) = xs[i])
    (each : ∀ x ∈ xs, x.natAbs ≤ 2^T) (cap : xs.length*2^T ≤ 2^E)
    (width : max T E+1 ≤ (w.env 0).width) :
    Path w traceCells adjTrace m (7*xs.length+7) (fun u => u 108 = xs.sum) := by
  have hi : ctl < w.hi := by rw [ctl_eq]; omega
  obtain ⟨u,k,head,hk,fu,st⟩ := trace_start base dim one zero pW (by omega) hi
  have words (i : ℕ) (h : i < xs.length) : u (p+i*(xs.length+1)) = xs[i] := by
    rw [fu _ (by simp [traceCells]; omega)]
    exact read i h
  obtain ⟨v,l,tail,hl,fv,res⟩ := trace_loop xs st nW lo room (by omega) words each
    (by simpa using cap) width hi
  exact ⟨v,k+l,head.seq tail,by omega,fu.trans fv,by simpa using res⟩

end IntegerPreimage

namespace IntegerPreimage

private def diagScratch : Finset ℕ := Finset.Ico 100 106 ∪ {256}
private def diagCells (p n : ℕ) := diagScratch ∪ Finset.Ico p (p+n*n)
private def passCells (p n : ℕ) := insert 109 (diagCells p n)

private def DiagCursor (p q n i : ℕ) (m : Memory) :=
  m 4 = 1 ∧ m 100 = ((n*n-i : ℕ) : ℤ) ∧ m 101 = i ∧ m 102 = (q+i : ℕ) ∧
  m 103 = (p+i : ℕ) ∧ m 109 = (n+1 : ℕ)

private def diagValue (n i : ℕ) (val trace : ℤ) :=
  if i%(n+1)=0 then val-trace else val

private theorem diag_rem {w : Window} {m : Memory} {n i : ℕ}
    (index : m 101 = i) (step : m 109 = (n+1 : ℕ))
    (hi : 256 < w.hi) (iW : i ≤ w.hi) (sW : n+1 ≤ w.hi) :
    Path w ({105}:Finset ℕ) (block diagTest) m 1 (fun u => u 105 = (i%(n+1) : ℕ)) := by
  have wi := addressWord w iW
  have ws := addressWord w sW
  have ws' : bits ((n:ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast ws
  apply Path.block (paid := by decide)
  · unfold diagTest; candidate_eval
  · unfold diagTest; candidate_eval
  · unfold diagTest; candidate_eval

private theorem diag_select {w : Window} {m : Memory} {n i : ℕ} {v t : ℤ}
    (test : m 105 = (i%(n+1) : ℕ)) (cur : m 104 = v) (trace : m 108 = t)
    (hi : ctl < w.hi) (h : n+1 ≤ w.hi)
    (vw : bits v ≤ (w.env 0).width) (tw : bits t ≤ (w.env 0).width) :
    Path w ({104,256}:Finset ℕ) (.ifPos 105 .skip (block diagSubtract)) m 4
      (fun u => u 104 = diagValue n i v t) := by
  have width : bits (m 105) ≤ (w.env 0).width := by
    rw [test]
    exact addressWord w ((Nat.mod_lt _ (by omega)).le.trans h)
  by_cases yes : i%(n+1)=0
  · have eq : ¬0 < m 105 := by simp [test,yes]
    have bh : 256 < w.hi := hi
    have safe : safeBlock w diagSubtract m := by unfold diagSubtract; candidate_eval
    have frame : writesIn ({104,256}:Finset ℕ) diagSubtract m := by unfold diagSubtract; candidate_eval
    refine ⟨_,4,Steps.ifFalse (r := 105) eq hi width (Steps.block _ safe),by decide,
      (evalBlock_frame frame).update (by decide) _,?_⟩
    simp [diagValue,yes,diagSubtract,evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,
      ctl_eq,cur,trace]
  · have pos : 0 < m 105 := by rw [test]; omega
    exact ⟨m,1,Steps.ifTrue (r := 105) pos hi width (Steps.skip _ _),by decide,SameOutside.refl _ _,
      by simpa [diagValue,yes] using cur⟩

private theorem advance_diag {w : Window} {m : Memory} {n i p q : ℕ} {val : ℤ}
    (cur : DiagCursor p q n i m) (word : m 104 = val)
    (hi : i < n*n) (top : q+n*n ≤ w.hi) (other : p+n*n ≤ w.hi)
    (lo : 257 ≤ q) (bound : n*n ≤ w.hi) (width : bits val ≤ (w.env 0).width) :
    Path w (diagScratch ∪ {q+i}) (block diagAdvance) m 5
      (fun u => DiagCursor p q n (i+1) u ∧ u (q+i) = val) := by
  obtain ⟨one,left,idx,dst,src,step⟩ := cur
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have wL := addressWord w ((Nat.sub_le (n*n) i).trans bound)
  have wLP : bits ((↑(n*n) : ℤ)-i) ≤ (w.env 0).width := by rw [← Nat.cast_sub hi.le]; exact wL
  have wp : bits ((p:ℤ)+i) ≤ (w.env 0).width := by exact_mod_cast addressWord w (show p+i ≤ w.hi by omega)
  have wq : bits ((q:ℤ)+i) ≤ (w.env 0).width := by exact_mod_cast addressWord w (show q+i ≤ w.hi by omega)
  have wi := addressWord w (hi.le.trans bound)
  have a : (↑(n*n-i):ℤ)-1 = (↑(n*n-(i+1)):ℤ) := by omega
  have addr (r : ℕ) (h : r ≤ 109) : r ≠ q+i := by omega
  have addr' : (↑q+↑i:ℤ).toNat = q+i := by omega
  apply Path.block (paid := by decide)
  · unfold diagAdvance; candidate_eval
  · unfold diagAdvance diagScratch; candidate_eval
  · unfold diagAdvance DiagCursor; candidate_eval
    all_goals omega

private theorem cursor_frame {p q n i : ℕ} {m u : Memory} {d : Finset ℕ}
    (c : DiagCursor p q n i m) (f : SameOutside d m u)
    (r : Disjoint d {4,100,101,102,103,109}) : DiagCursor p q n i u := by
  have get (j : ℕ) (h : j ∈ ({4,100,101,102,103,109}:Finset ℕ)) : u j = m j :=
    f j (fun a => Finset.disjoint_left.mp r a h)
  obtain ⟨a,b,c,d,e,f⟩ := c
  exact ⟨(get 4 (by decide)).trans a,(get 100 (by decide)).trans b,(get 101 (by decide)).trans c,
    (get 102 (by decide)).trans d,(get 103 (by decide)).trans e,(get 109 (by decide)).trans f⟩

private theorem diagonal_loop {w : Window} {m : Memory} {p q n : ℕ} (ops : Ops)
    (loaderCost : ℕ) (value : ℕ → ℤ) (tr : ℤ) (V : Memory → Prop)
    (zeros : m 108 = tr) (entry : DiagCursor p q n 0 m) (initial : V m)
    (frameV : ∀ m u, V m → SameOutside (passCells q n) m u → V u)
    (load : ∀ i < n*n, ∀ m, DiagCursor p q n i m → V m →
      Path w ({104}:Finset ℕ) (block ops) m loaderCost (fun u => u 104 = value i))
    (lq : 257 ≤ q) (h : q+n*n ≤ w.hi) (hp : p+n*n ≤ w.hi)
    (nW : n+1 ≤ w.hi) (tw : bits tr ≤ (w.env 0).width)
    (vw : ∀ i < n*n, bits (value i) ≤ (w.env 0).width)
    (ow : ∀ i < n*n, bits (diagValue n i (value i) tr) ≤ (w.env 0).width) :
    Path w (diagCells q n) (.whilePos 100 (diagItem ops)) m ((n*n)*(loaderCost+13)+3)
      (fun u => ∀ i < n*n, u (q+i) = diagValue n i (value i) tr) := by
  let I (i : ℕ) (u : Memory) := DiagCursor p q n i u ∧ u 108 = tr ∧ V u ∧
    ∀ j < i, u (q+j) = diagValue n j (value j) tr
  have hi : ctl < w.hi := by rw [ctl_eq]; omega
  have control : ctl ∈ diagCells q n := by simp [diagCells,diagScratch,ctl_eq]
  have slide (i : ℕ) (hl : i ≤ n*n) (u : Memory) (hs : I i u) : I i (u.update ctl 1) := by
    have f : SameOutside ({256}:Finset ℕ) u (u.update ctl 1) :=
      (SameOutside.refl _ _).update (by decide) _
    refine ⟨cursor_frame hs.1 f (by decide),(f 108 (by decide)).trans hs.2.1,?_,?_⟩
    · exact frameV _ _ hs.2.2.1 (f.mono (by
        intro r hr
        simp [passCells,diagCells,diagScratch] at hr ⊢
        omega))
    · intro j hj
      rw [f _ (by simp; omega)]
      exact hs.2.2.2 j hj
  have body (i : ℕ) (il : i < n*n) (u : Memory) (inv : I i u) :
      Path w (diagCells q n) (diagItem ops) u (loaderCost+10) (I (i+1)) := by
    obtain ⟨b,k,ingress,hk,fb,word⟩ := load i il u inv.1 inv.2.2.1
    have cur := cursor_frame inv.1 fb (by decide)
    obtain ⟨c,j,check,hj,fc,test⟩ := diag_rem cur.2.2.1 cur.2.2.2.2.2 hi
      (by omega) nW
    obtain ⟨d,l,choose,hl,fd,ans⟩ := diag_select test ((fc 104 (by decide)).trans word)
      (((fc 108 (by decide)).trans (fb 108 (by decide))).trans inv.2.1) hi nW (vw i il) tw
    have now := cursor_frame (cursor_frame cur fc (by decide)) fd (by decide)
    obtain ⟨z,e,put,he,fz,next,out⟩ := advance_diag now ans il h hp lq (by omega) (ow i il)
    have sub (r : ℕ) (hs : r ∈ diagScratch ∪ {q+i}) : r ∈ diagCells q n := by
      simp only [diagCells,Finset.mem_union,Finset.mem_singleton,Finset.mem_Ico] at hs ⊢
      exact hs.imp_right (by intro h; omega)
    have frame := (fb.mono (by decide : ({104}:Finset ℕ) ⊆ diagScratch)).trans
      ((fc.mono (by decide : ({105}:Finset ℕ) ⊆ diagScratch)).trans
        (fd.mono (by decide : ({104,256}:Finset ℕ) ⊆ diagScratch)))
    have all := (frame.mono (show diagScratch ⊆ diagCells q n from Finset.subset_union_left)).trans (fz.mono sub)
    refine ⟨z,k+(j+(l+e)),ingress.seq (check.seq (choose.seq put)),by omega,all,next,?_,?_,?_⟩
    · exact ((fz 108 (by simp [diagScratch]; omega)).trans (frame 108 (by decide))).trans inv.2.1
    · exact frameV _ _ inv.2.2.1 (all.mono (Finset.subset_insert ..))
    · intro j hj
      by_cases eq : i=j
      · subst j; exact out
      · rw [fz _ (by simp [diagScratch]; omega),frame _ (by simp [diagScratch]; omega)]
        exact inv.2.2.2 j (by omega)
  obtain ⟨z,k,run,hk,fr,post⟩ := counted (r := 100) hi control (by omega : n*n ≤ w.hi) I
    (fun _ _ _ hs => hs.1.2.1) slide body 0 (Nat.zero_le _) m ⟨entry,zeros,initial,by omega⟩
  exact ⟨z,k,run,by simpa [Nat.add_assoc] using hk,fr,post.2.2.2⟩

end IntegerPreimage

namespace IntegerPreimage
open scoped Matrix BigOperators

private theorem diagonal_start {w : Window} {m : Memory} {p q n : ℕ}
    (base : m 48 = p) (dst : m 47 = q) (dim : m 7 = n) (square : m 50 = (n*n:ℕ))
    (one : m 4 = 1) (zero : m 5 = 0)
    (pW : p ≤ w.hi) (qW : q ≤ w.hi) (nW : n ≤ w.hi) (nn : n*n ≤ w.hi) (hi : 256 < w.hi) :
    Path w ({100,101,102,103,109}:Finset ℕ) (block diagStart) m 5 (DiagCursor p q n 0) := by
  have wp := addressWord w pW
  have wq := addressWord w qW
  have wn := addressWord w nW
  have wt := addressWord w nn
  have wd : bits ((n:ℤ)*n) ≤ (w.env 0).width := by exact_mod_cast wt
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  apply Path.block (paid := by decide)
  · unfold diagStart move; candidate_eval
  · unfold diagStart move; candidate_eval
  · unfold diagStart move DiagCursor; candidate_eval

private theorem diagonal_pass {w : Window} {m : Memory} {p q n : ℕ} (ops : Ops)
    (loaderCost : ℕ) (value : ℕ → ℤ) (tr : ℤ) (V : Memory → Prop)
    (raw : m 108 = tr) (base : m 48 = p) (dst : m 47 = q) (dim : m 7 = n)
    (square : m 50 = (n*n:ℕ)) (one : m 4 = 1) (zero : m 5 = 0) (initial : V m)
    (frameV : ∀ m u, V m → SameOutside (passCells q n) m u → V u)
    (load : ∀ i < n*n, ∀ m, DiagCursor p q n i m → V m →
      Path w ({104}:Finset ℕ) (block ops) m loaderCost (fun u => u 104 = value i))
    (lq : 257 ≤ q) (h : q+n*n ≤ w.hi) (hp : p+n*n ≤ w.hi)
    (nW : n+1 ≤ w.hi) (tw : bits tr ≤ (w.env 0).width)
    (vw : ∀ i < n*n, bits (value i) ≤ (w.env 0).width)
    (ow : ∀ i < n*n, bits (diagValue n i (value i) tr) ≤ (w.env 0).width) :
    Path w (passCells q n) (diagonalPass ops) m ((n*n)*(loaderCost+13)+8)
      (fun u => ∀ i < n*n, u (q+i) = diagValue n i (value i) tr) := by
  have hi : 256 < w.hi := by omega
  obtain ⟨u,k,setup,hk,fu,entry⟩ := diagonal_start base dst dim square one zero (by omega) (by omega)
    (by omega) (by omega) hi
  have pack : ({100,101,102,103,109}:Finset ℕ) ⊆ passCells q n := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,passCells,diagCells,diagScratch,Finset.mem_union,
      Finset.mem_Ico] at hj ⊢
    omega
  have t := (fu 108 (by decide)).trans raw
  obtain ⟨z,l,run,hl,fz,out⟩ := diagonal_loop ops loaderCost value tr V t entry
    (frameV _ _ initial (fu.mono pack)) frameV load lq h hp nW tw vw ow
  exact ⟨z,k+l,setup.seq run,by omega,(fu.mono pack).trans (fz.mono (Finset.subset_insert ..)),out⟩

private theorem diagonal_index {n : ℕ} (i j : Fin n) :
    (i.val*n+j.val) % (n+1) = 0 ↔ i = j := by
  have e : ((i.val*n+j.val : ℕ):ℤ) - ((n+1:ℕ):ℤ)*(i.val:ℤ) = (j.val:ℤ)-i.val := by push_cast; ring
  constructor
  · intro h
    have hh : n+1 ∣ i.val*n+j.val := Nat.dvd_of_mod_eq_zero h
    have dd : (((n+1:ℕ):ℤ) ∣ ((i.val*n+j.val : ℕ):ℤ)) := by exact_mod_cast hh
    have small : ((j.val:ℤ)-i.val).natAbs < (((n+1:ℕ):ℤ)).natAbs := by
      have a := i.isLt; have b := j.isLt; simp; omega
    have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (e ▸ dvd_sub dd (dvd_mul_right ..)) small
    apply Fin.ext
    omega
  · intro eq
    subst j
    rw [Nat.mod_eq_zero_of_dvd]
    refine ⟨i.val,by ring⟩

private def MatrixAt {n : ℕ} (m : Memory) (p : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) :=
  ∀ i j, m (p+i.val*n+j.val) = A i j
private def VectorAt {n : ℕ} (m : Memory) (p : ℕ) (v : Fin n → ℤ) :=
  ∀ i, m (p+i.val) = v i

private theorem init_identity {w : Window} {m : Memory} {p q n : ℕ}
    (base : m 48 = p) (dst : m 47 = q) (dim : m 7 = n) (square : m 50 = (n*n:ℕ))
    (one : m 4 = 1) (zero : m 5 = 0) (lq : 257 ≤ q) (room : q+n*n ≤ w.hi) (hp : p+n*n ≤ w.hi)
    (nW : n+1 ≤ w.hi) :
    Path w (insert 108 (passCells q n)) (.seq (block [.const 108 (-1)]) (diagonalPass identityValue)) m ((n*n)*14+9)
      (fun u => MatrixAt u q (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  have hi : 256 < w.hi := by omega
  have boundary : 1 ≤ (w.env 0).width := by simp [Window.env]
  have a : Path w ({108}:Finset ℕ) (block [.const 108 (-1)]) m 1 (fun u => u 108 = -1) := by
    apply Path.block (paid := by decide) <;> candidate_eval
  obtain ⟨u,k,set,hk,fu,trace⟩ := a
  have load (i : ℕ) (hi : i < n*n) (u : Memory) (_ : DiagCursor p q n i u) (_ : True) :
      Path w ({104}:Finset ℕ) (block identityValue) u 1 (fun z => z 104 = (0:ℤ)) := by
    have ww : bits 0 ≤ (w.env 0).width := Nat.zero_le _
    apply Path.block (paid := by decide) <;> unfold identityValue <;> candidate_eval
  obtain ⟨z,j,fill,hj,fz,read⟩ := diagonal_pass identityValue 1 (fun _ => 0) (-1) (fun _ => True)
    trace ((fu 48 (by decide)).trans base) ((fu 47 (by decide)).trans dst)
    ((fu 7 (by decide)).trans dim) ((fu 50 (by decide)).trans square)
    ((fu 4 (by decide)).trans one) ((fu 5 (by decide)).trans zero) trivial
    (by intros; trivial) load lq room hp nW boundary (by intros; exact Nat.zero_le _)
    (by
      intro i _
      unfold diagValue
      split
      · change 1 ≤ (w.env 0).width
        exact boundary
      · exact Nat.zero_le _)
  refine ⟨z,k+j,set.seq fill,by omega,?_,?_⟩
  · exact (fu.mono (by simp)).trans (fz.mono (Finset.subset_insert ..))
  · intro i j
    have r := read (i.val*n+j.val) (matrix_index i j)
    rw [show q+i.val*n+j.val = q+(i.val*n+j.val) by omega,r]
    unfold diagValue
    by_cases eq : i=j
    · rw [ite_eq_left ((diagonal_index i j).mpr eq)]
      simp [Matrix.one_apply,eq]
    · rw [ite_eq_right ((diagonal_index i j).not.mpr eq)]
      simp [Matrix.one_apply,eq]

end IntegerPreimage

namespace IntegerPreimage
open scoped Matrix BigOperators

private def magnitude {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (F : ℕ) : Prop :=
  ∀ i j, (B i j).natAbs ≤ 2^F

private def clearedWidth (a : Input) := payloadBits a+denWidth a
private def gramWidth (a : Input) := 2*clearedWidth a+a.n
private def adjWidth (G n : ℕ) := G+2*n+2
private def arithmeticWidth (a : Input) := (a.n+2)*adjWidth (gramWidth a) a.n

private theorem within_power {F G : ℕ} {z : ℤ} (h : z.natAbs ≤ 2^F) (up : F ≤ G) :
    z.natAbs ≤ 2^G := h.trans (Nat.pow_le_pow_right (by decide) up)

private theorem magnitude_sum {n E : ℕ} (f : Fin n → ℤ) (each : ∀ i, (f i).natAbs ≤ 2^E) :
    (∑ i, f i).natAbs ≤ n*2^E := by
  have bound : ∀ z ∈ List.ofFn f, z.natAbs ≤ 2^E := by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact each i
  simpa [List.sum_ofFn] using sum_abs_le (List.ofFn f) _ bound

private theorem times_power (n E : ℕ) : n*2^E ≤ 2^(E+n) := by
  calc
    _ ≤ 2^n * 2^E := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = _ := by rw [← pow_add,Nat.add_comm]

private theorem multiply_magnitude {n A B : ℕ} {L R : Matrix (Fin n) (Fin n) ℤ}
    (lo : magnitude L A) (hi : magnitude R B) : magnitude (L*R) (A+B+n) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (magnitude_sum _ (fun k => ?_)).trans (times_power _ _)
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul (lo i k) (hi k j)

private theorem trace_magnitude {n E : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (B : magnitude H E) : H.trace.natAbs ≤ 2^(E+n) :=
  (magnitude_sum _ (fun i => B i i)).trans (times_power _ _)

private theorem scaled_magnitude {n G : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (base : magnitude A G) (k : ℕ) (hk : k ≤ n) :
    magnitude (scaledAdj A k) (k*adjWidth G n) := by
  induction k with
  | zero => intro i j; simp [scaledAdj,Matrix.one_apply]; split <;> decide
  | succ k ih =>
    let H := A * scaledAdj A k
    let E := G+k*adjWidth G n+n
    have hh : magnitude H E := multiply_magnitude base (ih (by omega))
    intro i j
    have hp : (((k+1:ℕ):ℤ)*H i j).natAbs ≤ 2^(E+n) := by
      rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
      exact Nat.mul_le_mul (hk.trans Nat.lt_two_pow_self.le) (hh i j)
        |>.trans_eq (Nat.mul_comm ..)
    have hz : (H.trace*(1 : Matrix (Fin n) (Fin n) ℤ) i j).natAbs ≤ 2^(E+n) := by
      by_cases eq : i=j <;> simp [Matrix.one_apply,eq,trace_magnitude hh]
    change ((((k+1:ℕ):ℤ)*H i j) - H.trace*(1 : Matrix (Fin n) (Fin n) ℤ) i j).natAbs ≤ _
    have both : _ ≤ 2^(E+n)+2^(E+n) := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hp hz)
    refine both.trans ?_
    rw [← two_mul,← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul,Nat.one_mul]
    unfold E adjWidth
    omega

private theorem kernel_word_room (a : Input) {w : Window} (width : stdWidth a ≤ w.width) :
    2*arithmeticWidth a+a.n+1 ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have pos : 2 ≤ X := by dsimp [X]; omega
  have n : a.n ≤ X := by dsimp [X]; omega
  have np : a.n+2 ≤ X := by dsimp [X]; omega
  have T : payloadBits a ≤ X := by dsimp [X]; omega
  have xx : X ≤ X^2 := Nat.le_self_pow (by decide) _
  have cube : X^2 ≤ X^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have cube' : X ≤ X^3 := xx.trans cube
  have nn : a.n*a.n ≤ X^2 := (Nat.mul_le_mul n n).trans (pow_two _).symm.le
  have den : denWidth a ≤ 2*X^3 := by
    unfold denWidth
    have nn' : a.n*a.n+a.n ≤ 2*X^2 := by omega
    calc _ ≤ (2*X^2)*X := Nat.mul_le_mul nn' T
         _ = _ := by ring
  have clear : clearedWidth a ≤ 3*X^3 := by unfold clearedWidth; omega
  have gram : gramWidth a ≤ 7*X^3 := by unfold gramWidth; omega
  have ad : adjWidth (gramWidth a) a.n ≤ 11*X^3 := by
    have x3 : 1 ≤ X^3 := Nat.one_le_pow _ _ (by omega)
    unfold adjWidth
    omega
  have cap : arithmeticWidth a ≤ 11*X^4 := by
    unfold arithmeticWidth
    calc _ ≤ X*(11*X^3) := Nat.mul_le_mul np ad
         _ = _ := by ring
  have big : X^4 ≤ X^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have s := cube'.trans (Nat.pow_le_pow_right (by omega : 1 ≤ X) (by decide : 3 ≤ 6))
  have unit : 1 ≤ X^6 := Nat.one_le_pow _ _ (by omega)
  change 100*X^6 ≤ w.width at width
  change _ ≤ w.width + addressBits (max w.hi 0)+2
  omega

end IntegerPreimage

namespace IntegerPreimage
open scoped Matrix BigOperators

private def RectAt {n c : ℕ} (m : Memory) (p : ℕ) (B : Matrix (Fin n) (Fin c) ℤ) :=
  ∀ i j, m (p+i.val*c+j.val) = B i j

private def rectanglePlan (n c r s p q o : ℕ) (trans : Bool) : ProductPlan where
  left := p
  right := q
  out := o
  leftRow := if trans then 1 else n
  leftInner := if trans then n else 1
  rightCol := 1
  rightInner := c
  rows := r
  cols := s
  inner := n

private theorem rectangular_room {w : Window} {n c r s p q o : ℕ} (trans : Bool)
    (hn : 0 < n) (hr : r ≤ n) (hs : s ≤ c) (cW : c ≤ w.hi) (nW : n ≤ w.hi)
    (lo₁ : 257 ≤ p) (lo₂ : 257 ≤ q) (lo₃ : 257 ≤ o)
    (e₁ : p+n*n ≤ w.hi) (e₂ : q+n*c ≤ w.hi) (e₃ : o+r*s ≤ w.hi)
    (no₁ : p+n*n ≤ o ∨ o+r*s ≤ p) (no₂ : q+n*c ≤ o ∨ o+r*s ≤ q) :
    ProductRoom (rectanglePlan n c r s p q o trans) w := by
  refine ⟨lo₁,lo₂,lo₃,hn,hr.trans nW,hs.trans cW,nW,e₃,?_,?_,(Nat.le_add_right ..).trans e₁,
    (Nat.le_add_right ..).trans e₂,?_,?_,?_,cW⟩
  · intro i hi k hk
    change i < r at hi
    change k < n at hk
    have a : i*n+k < n*n := matrix_index (⟨i,hi.trans_le hr⟩:Fin n) ⟨k,hk⟩
    have b : k*n+i < n*n := matrix_index (⟨k,hk⟩:Fin n) ⟨i,hi.trans_le hr⟩
    cases trans <;> simp [ProductPlan.lhs,ProductPlan.area,rectanglePlan] <;> omega
  · intro j hj k hk
    change j < s at hj
    change k < n at hk
    have a := Nat.mul_le_mul_right c (show k+1≤n by omega)
    simp only [Nat.add_mul,Nat.one_mul] at a
    simp [ProductPlan.rhs,ProductPlan.area,rectanglePlan]
    omega
  · cases trans <;> simp [rectanglePlan,nW] <;> omega
  · change 1 ≤ w.hi
    omega
  · cases trans <;> simp [rectanglePlan,nW] <;> omega

private theorem rectangle_product {w : Window} {m : Memory} {n c r s p q o T E : ℕ}
    (trans : Bool) (a b d cReg rReg sReg : Fin 256)
    (sourceRegs : ∀ q ∈ [a,b,d,cReg,rReg,sReg], q.val < 70)
    (ap : m a.val = p) (bp : m b.val = q) (op : m d.val = o)
    (cp : m cReg.val = c) (rp : m rReg.val = r) (sp : m sReg.val = s)
    (one : m 4 = 1) (zero : m 5 = 0) (dim : m 7 = n)
    (layout : ProductRoom (rectanglePlan n c r s p q o trans) w)
    (hr : r ≤ n) (hs : s ≤ c) (positive : 0 < s)
    (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin c) ℤ)
    (inputA : MatrixAt m p A) (inputB : RectAt m q B)
    (aw : magnitude A T) (bw : ∀ i j, (B i j).natAbs ≤ 2^T)
    (sum : n*2^(2*T) ≤ 2^E) (width : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w (productWithCells (rectanglePlan n c r s p q o trans))
      (productWith a b d (if trans then 4 else 7) (if trans then 7 else 4) 4 cReg rReg sReg)
      m (r*(s*(10*n+14)+10)+15)
      (fun u => ∀ (i : Fin n) (j : Fin c), i.val < r → j.val < s →
        u (o+i.val*s+j.val) = ((if trans then Aᵀ else A)*B) i j) := by
  let P := rectanglePlan n c r s p q o trans
  let L (i k : ℕ) : ℤ :=
    if hi : i < n then if hk : k < n then (if trans then Aᵀ else A) ⟨i,hi⟩ ⟨k,hk⟩ else 0 else 0
  let R (k j : ℕ) : ℤ :=
    if hk : k < n then if hj : j < c then B ⟨k,hk⟩ ⟨j,hj⟩ else 0 else 0
  have read : ProductData P L R m := by
    constructor
    · intro i hi k hk
      change k < n at hk
      have iW : i < n := hi.trans_le hr
      cases trans <;> simp [L,iW,hk,P,ProductPlan.lhs,rectanglePlan] <;>
        first | exact inputA ⟨i,iW⟩ ⟨k,hk⟩
              | simpa [Nat.add_left_comm i (k*n),Nat.add_assoc,Nat.add_comm i (k*n)] using inputA ⟨k,hk⟩ ⟨i,iW⟩
    · intro j hj k hk
      change k < n at hk
      have jW : j < c := hj.trans_le hs
      simpa [R,jW,hk,P,ProductPlan.rhs,rectanglePlan,Nat.add_assoc,Nat.add_comm j (k*c)] using inputB ⟨k,hk⟩ ⟨j,jW⟩
  have lw (i : ℕ) (hi : i < r) (k : ℕ) (hk : k < n) : (L i k).natAbs ≤ 2^T := by
    have lt := hi.trans_le hr
    cases trans <;> simp [L,lt,hk] <;> first | exact aw ⟨i,lt⟩ ⟨k,hk⟩ | exact aw ⟨k,hk⟩ ⟨i,lt⟩
  have vW (j : ℕ) (hj : j < s) (k : ℕ) (hk : k < n) : (R k j).natAbs ≤ 2^T := by
    simpa [R,hk,hj.trans_le hs] using bw ⟨k,hk⟩ ⟨j,hj.trans_le hs⟩
  have list : ∀ q' ∈ [a,b,d,(if trans then (4:Fin 256) else 7),
      (if trans then (7:Fin 256) else 4),4,cReg,rReg,sReg], q'.val < 70 := by
    intro q' h
    have oa := sourceRegs a (by simp); have ob := sourceRegs b (by simp); have od := sourceRegs d (by simp)
    have oc := sourceRegs cReg (by simp); have or := sourceRegs rReg (by simp); have os := sourceRegs sReg (by simp)
    cases trans <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at h
    all_goals rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | decide
  have lp : m (if trans then (4:Fin 256) else 7).val = P.leftRow := by cases trans <;> simp [P,rectanglePlan,one,dim]
  have li : m (if trans then (7:Fin 256) else 4).val = P.leftInner := by cases trans <;> simp [P,rectanglePlan,one,dim]
  obtain ⟨z,k,run,hk,fr,_,out⟩ := product_with_spec a b d _ _ 4 cReg rReg sReg list ap bp op lp li one cp rp sp one zero dim
    layout positive read lw vW sum width
  refine ⟨z,k,run,hk,fr,?_⟩
  intro i j hi hj
  have e := out i.val hi j.val hj (Or.inl hi)
  have val : P.value L R i.val j.val = ((if trans then Aᵀ else A)*B) i j := by
    simp [P,ProductPlan.value,ProductPlan.terms,rectanglePlan,List.map_ofFn,List.sum_ofFn,L,R,Matrix.mul_apply]
  rw [val] at e
  exact e

end IntegerPreimage

namespace IntegerPreimage
open scoped Matrix BigOperators

private def matrixFlat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) (i : ℕ) :=
  if h : i < n*n then H ⟨i/n,(Nat.div_lt_iff_lt_mul hn).mpr h⟩ ⟨i%n,Nat.mod_lt _ hn⟩ else 0

private theorem matrixFlat_at {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) (i j : Fin n) :
    matrixFlat H hn (i.val*n+j.val) = H i j := by
  unfold matrixFlat
  rw [dite_eq_left (matrix_index i j)]
  have row : (i.val*n+j.val)/n = i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  rw [show (⟨(i.val*n+j.val)/n,_⟩ : Fin n) = i by exact Fin.ext row,
    show (⟨(i.val*n+j.val)%n,_⟩ : Fin n) = j by exact Fin.ext (by simp [Nat.mod_eq_of_lt j.isLt])]

private theorem matrixFlat_read {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    {m : Memory} {p : ℕ} (hn : 0 < n) (read : MatrixAt m p H) (i : ℕ) (h : i < n*n) :
    m (p+i) = matrixFlat H hn i := by
  unfold matrixFlat
  rw [dite_eq_left h]
  have eq : p+i/n*n+i%n = p+i := by have e := Nat.mod_add_div i n; nlinarith
  rw [← eq]
  exact read ⟨i/n,(Nat.div_lt_iff_lt_mul hn).mpr h⟩ ⟨i%n,Nat.mod_lt _ hn⟩

private theorem load_adj_value {w : Window} {m : Memory} {p k : ℕ} {x : ℤ}
    (src : m 103 = p) (factor : m 106 = k) (word : m p = x)
    (lo : 257 ≤ p) (hi : p < w.hi) (kw : k ≤ w.hi) (xw : bits x ≤ (w.env 0).width) :
    Path w ({104}:Finset ℕ) (block adjValue) m 2 (fun u => u 104 = x*k) := by
  have wp := addressWord w hi.le
  have wk := addressWord w kw
  apply Path.block (paid := by decide)
  · unfold adjValue; candidate_eval
  · unfold adjValue; candidate_eval
  · unfold adjValue; candidate_eval

private theorem adj_pass_spec {w : Window} {m : Memory} {p q n k : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) (read : MatrixAt m p H)
    (base : m 48 = p) (dst : m 47 = q) (dim : m 7 = n) (square : m 50 = (n*n:ℕ))
    (one : m 4 = 1) (zero : m 5 = 0) (factor : m 106 = k) (trace : m 108 = H.trace)
    (lp : 257 ≤ p) (lq : 257 ≤ q) (qroom : q+n*n ≤ w.hi) (proom : p+n*n ≤ w.hi)
    (apart : q+n*n ≤ p ∨ p+n*n ≤ q) (nW : n+1 ≤ w.hi) (kW : k ≤ w.hi)
    (hw : ∀ i j, bits (H i j) ≤ (w.env 0).width)
    (tr : bits H.trace ≤ (w.env 0).width)
    (vw : ∀ i j, bits (H i j * (k:ℤ)) ≤ (w.env 0).width)
    (dw : ∀ i j, bits (H i j * (k:ℤ) - H.trace) ≤ (w.env 0).width) :
    Path w (passCells q n) (diagonalPass adjValue) m (n*n*15+8)
      (fun u => MatrixAt u q ((k:ℤ) • H - H.trace • 1)) := by
  let f := matrixFlat H hn
  let V (u : Memory) := u 106 = k ∧ MatrixAt u p H
  have stay (u z : Memory) (h : V u) (frame : SameOutside (passCells q n) u z) : V z := by
    refine ⟨(frame 106 (by simp [passCells,diagCells,diagScratch]; omega)).trans h.1,?_⟩
    intro i j
    have ad := matrix_index i j
    rw [frame _ (by simp [passCells,diagCells,diagScratch]; omega)]
    exact h.2 i j
  have load (i : ℕ) (h : i < n*n) (u : Memory) (st : DiagCursor p q n i u) (hu : V u) :
      Path w ({104}:Finset ℕ) (block adjValue) u 2 (fun z => z 104 = f i * (k:ℤ)) := by
    have word := matrixFlat_read hn hu.2 _ h
    have width : bits (f i) ≤ (w.env 0).width := by simp [f,matrixFlat,h,hw]
    exact load_adj_value st.2.2.2.2.1 hu.1 word (by omega) (by omega) kW width
  have small (i : ℕ) (h : i < n*n) : bits (f i * (k:ℤ)) ≤ (w.env 0).width := by
    simp [f,matrixFlat,h,vw]
  have wide (i : ℕ) (h : i < n*n) : bits (diagValue n i (f i*(k:ℤ)) H.trace) ≤ (w.env 0).width := by
    unfold diagValue
    split
    · simp [f,matrixFlat,h,dw]
    · exact small i h
  obtain ⟨u,j,exec,hj,fu,res⟩ := diagonal_pass adjValue 2 (fun i => f i*(k:ℤ)) H.trace V
    trace base dst dim square one zero ⟨factor,read⟩ stay load lq qroom proom nW tr small wide
  refine ⟨u,j,exec,hj,fu,?_⟩
  intro i j
  rw [show q+i.val*n+j.val = q+(i.val*n+j.val) by omega,res _ (matrix_index i j)]
  rw [show f (i.val*n+j.val) = H i j from matrixFlat_at H hn i j]
  unfold diagValue
  change _ = (k:ℤ)*H i j - H.trace * (1 : Matrix (Fin n) (Fin n) ℤ) i j
  by_cases eq : i=j
  · rw [ite_eq_left ((diagonal_index i j).mpr eq),eq,Matrix.one_apply_eq,mul_one,mul_comm (H j j)]
  · rw [ite_eq_right ((diagonal_index i j).not.mpr eq),Matrix.one_apply_ne eq,mul_zero,sub_zero,mul_comm]

private theorem matrix_trace_spec {w : Window} {m : Memory} {p n T E : ℕ}
    (H : Matrix (Fin n) (Fin n) ℤ) (read : MatrixAt m p H)
    (base : m 48 = p) (dim : m 7 = n) (one : m 4 = 1) (zero : m 5 = 0)
    (lo : 257 ≤ p) (room : p+n*n ≤ w.hi) (nw : n+1 ≤ w.hi) (each : magnitude H T)
    (cap : n*2^T ≤ 2^E) (width : max T E+1 ≤ (w.env 0).width) :
    Path w traceCells adjTrace m (7*n+7) (fun u => u 108 = H.trace) := by
  let xs := List.ofFn fun i => H i i
  have len : xs.length = n := List.length_ofFn
  have readDiag (i : ℕ) (h : i < xs.length) : m (p+i*(xs.length+1)) = xs[i] := by
    have h' : i < n := len ▸ h
    have eq : p+i*(xs.length+1) = p+i*n+i := by rw [len]; ring
    rw [eq]
    simpa only [xs,List.getElem_ofFn] using read ⟨i,h'⟩ ⟨i,h'⟩
  have safe (i : ℕ) (hi : i < xs.length) : p+i*(xs.length+1) < w.hi := by
    rw [len] at hi ⊢
    have e : i*n+i < n*n := matrix_index (⟨i,hi⟩:Fin n) ⟨i,hi⟩
    rw [show p+i*(n+1) = p+(i*n+i) by ring]
    omega
  have words (x : ℤ) (hi : x ∈ xs) : x.natAbs ≤ 2^T := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
    exact each i i
  obtain ⟨u,k,run,hk,fr,trace⟩ := trace_spec xs base (len.symm ▸ dim) one zero lo (by omega)
    (by rwa [len]) safe readDiag words (by rwa [len]) width
  refine ⟨u,k,run,by rwa [len] at hk,fr,?_⟩
  simpa [xs,List.sum_ofFn,Matrix.trace,Matrix.diag] using trace

end IntegerPreimage

namespace IntegerPreimage
open scoped Matrix BigOperators

private def gramAddr (b n : ℕ) := b+n*n+n
private def normalAddr (b n : ℕ) := b+2*(n*n)+n
private def adjAddr (b n : ℕ) := b+2*(n*n)+2*n
private def productAddr (b n : ℕ) := b+3*(n*n)+2*n

private structure KernelRegs (n b : ℕ) (m : Memory) : Prop where
  one : m 4 = 1
  zero : m 5 = 0
  dim : m 7 = n
  matrix : m 43 = b
  vector : m 44 = (b+n*n : ℕ)
  gram : m 45 = gramAddr b n
  normal : m 46 = normalAddr b n
  adj : m 47 = adjAddr b n
  product : m 48 = productAddr b n
  square : m 50 = (n*n : ℕ)

private theorem KernelRegs.keep {n b : ℕ} {m u : Memory} {d : Finset ℕ}
    (r : KernelRegs n b m) (same : SameOutside d m u) (clear : ∀ i ∈ d, 50 < i) :
    KernelRegs n b u := by
  have get (i : ℕ) (h : i ≤ 50) := same i (fun hi => by have := clear i hi; omega)
  exact ⟨(get 4 (by decide)).trans r.one,(get 5 (by decide)).trans r.zero,(get 7 (by decide)).trans r.dim,
    (get 43 (by decide)).trans r.matrix,(get 44 (by decide)).trans r.vector,
    (get 45 (by decide)).trans r.gram,(get 46 (by decide)).trans r.normal,(get 47 (by decide)).trans r.adj,
    (get 48 (by decide)).trans r.product,(get 50 (by decide)).trans r.square⟩

private theorem product_after_bank {p : ProductPlan} (h : 257 ≤ p.out) :
    ∀ x ∈ productWithCells p, 50 < x := by
  intro x hx
  simp only [productWithCells,ProductPlan.frame,productCells,productScratch,Finset.mem_union,
    Finset.mem_Ico,Finset.mem_singleton] at hx
  omega

private def fullKernelCells (b n : ℕ) := Finset.Ico 41 110 ∪ {256} ∪ Finset.Ico b (areaEnd n b)
private def adjustCells (b n : ℕ) := Finset.Ico 60 110 ∪ {256} ∪ Finset.Ico (adjAddr b n) (areaEnd n b)

private theorem fullKernel_footprint {w : Window} {b n : ℕ} (lo : w.ptr ≤ b) (hi : areaEnd n b ≤ w.hi) :
    fullKernelCells b n ⊆ footprint w := by
  intro x hx
  simp only [fullKernelCells,footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range,Finset.mem_singleton] at hx ⊢
  omega

private theorem product_in_kernel {p : ProductPlan} {b n : ℕ}
    (lo : b ≤ p.out) (hi : p.out+p.rows*p.cols ≤ areaEnd n b) :
    productWithCells p ⊆ fullKernelCells b n := by
  intro x hx
  simp only [productWithCells,ProductPlan.frame,productCells,productScratch,fullKernelCells,Finset.mem_union,
    Finset.mem_Ico,Finset.mem_singleton] at hx ⊢
  omega

private theorem product_in_adjust {p : ProductPlan} {b n : ℕ}
    (lo : adjAddr b n ≤ p.out) (hi : p.out+p.rows*p.cols ≤ areaEnd n b) :
    productWithCells p ⊆ adjustCells b n := by
  intro x hx
  simp only [productWithCells,ProductPlan.frame,productCells,productScratch,adjustCells,Finset.mem_union,
    Finset.mem_Ico,Finset.mem_singleton] at hx ⊢
  omega

private theorem matrixAt_keep {n : ℕ} {b : ℕ} {m u : Memory} {H : Matrix (Fin n) (Fin n) ℤ}
    {d : Finset ℕ} (h : MatrixAt m b H) (f : SameOutside d m u)
    (separate : ∀ x, b ≤ x → x < b+n*n → x ∉ d) : MatrixAt u b H := by
  intro i j
  have idx := matrix_index i j
  rw [f _ (separate _ (by omega) (by omega))]
  exact h i j

private theorem vectorAt_keep {n : ℕ} {b : ℕ} {m u : Memory} {v : Fin n → ℤ}
    {d : Finset ℕ} (h : VectorAt m b v) (f : SameOutside d m u)
    (separate : ∀ x, b ≤ x → x < b+n → x ∉ d) : VectorAt u b v := by
  intro i
  rw [f _ (separate _ (by omega) (by have := i.isLt; omega))]
  exact h i

private theorem rect_vector {n : ℕ} {m : Memory} {p : ℕ} {v : Fin n → ℤ}
    (read : VectorAt m p v) : RectAt m p (fun i (_ : Fin 1) => v i) := by
  intro i j
  simpa [(by (have := j.isLt; omega))] using read i

private theorem normal_matrix {w : Window} {m : Memory} {n b T E : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
    (hn : 0 < n) (lo : 257 ≤ b) (room : areaEnd n b ≤ w.hi)
    (r : KernelRegs n b m) (read : MatrixAt m b C) (bound : magnitude C T)
    (grow : n*2^(2*T) ≤ 2^E) (word : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w (productWithCells (rectanglePlan n n n n b b (gramAddr b n) true)) makeGram m
      (n*(n*(10*n+14)+10)+15) (fun u => MatrixAt u (gramAddr b n) (gram C)) := by
  have h := room
  unfold areaEnd at h
  have cfg : ProductRoom (rectanglePlan n n n n b b (gramAddr b n) true) w :=
    rectangular_room true hn le_rfl le_rfl (by omega) (by omega) lo lo
      (by unfold gramAddr; omega) (by omega) (by omega) (by unfold gramAddr; omega)
      (Or.inl (by unfold gramAddr; omega)) (Or.inl (by unfold gramAddr; omega))
  obtain ⟨u,k,run,hk,f,out⟩ := rectangle_product true 43 43 45 7 7 7 (by decide) r.matrix r.matrix r.gram
    r.dim r.dim r.dim r.one r.zero r.dim cfg le_rfl le_rfl hn C C read read bound bound grow word
  exact ⟨u,k,run,hk,f,fun i j => out i j i.isLt j.isLt⟩

private theorem normal_vector {w : Window} {m : Memory} {n b T E : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
    (y : Fin n → ℤ) (hn : 0 < n) (lo : 257 ≤ b) (room : areaEnd n b ≤ w.hi)
    (r : KernelRegs n b m) (read : MatrixAt m b C) (yv : VectorAt m (b+n*n) y)
    (bound : magnitude C T) (yb : ∀ i, (y i).natAbs ≤ 2^T)
    (grow : n*2^(2*T) ≤ 2^E) (word : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w (productWithCells (rectanglePlan n 1 n 1 b (b+n*n) (normalAddr b n) true))
      makeNormalRhs m (n*(10*n+24)+15) (fun u => VectorAt u (normalAddr b n) (Cᵀ.mulVec y)) := by
  have h := room
  unfold areaEnd at h
  have cfg : ProductRoom (rectanglePlan n 1 n 1 b (b+n*n) (normalAddr b n) true) w :=
    rectangular_room true hn le_rfl le_rfl (by omega) (by omega) lo (by omega)
      (by unfold normalAddr; omega) (by omega) (by simp; omega) (by simp [normalAddr]; omega)
      (Or.inl (by unfold normalAddr; omega)) (Or.inl (by simp [normalAddr]; omega))
  obtain ⟨u,k,run,hk,f,out⟩ := rectangle_product true 43 44 46 4 7 4 (by decide) r.matrix r.vector r.normal
    r.one r.dim r.one r.one r.zero r.dim cfg le_rfl le_rfl (by decide) C (fun i _ => y i)
    read (rect_vector yv) bound (fun i _ => yb i) grow word
  refine ⟨u,k,run,by simpa using hk,f,?_⟩
  intro i
  have e := out i (0:Fin 1) i.isLt (by decide)
  change u (normalAddr b n+i.val*1+0) = Cᵀ.mulVec y i at e
  simpa only [Nat.mul_one,Nat.add_zero] using e

private def squarePlan (n b : ℕ) :=
  rectanglePlan n n n n (gramAddr b n) (adjAddr b n) (productAddr b n) false

private theorem adj_product_spec {w : Window} {m : Memory} {n b T E : ℕ}
    (A Q : Matrix (Fin n) (Fin n) ℤ) (hn : 0 < n) (lo : 257 ≤ b) (room : areaEnd n b ≤ w.hi)
    (r : KernelRegs n b m) (aa : MatrixAt m (gramAddr b n) A) (qq : MatrixAt m (adjAddr b n) Q)
    (wa : magnitude A T) (wq : magnitude Q T) (grow : n*2^(2*T) ≤ 2^E)
    (word : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w (productWithCells (squarePlan n b)) adjProduct m (n*(n*(10*n+14)+10)+15)
      (fun u => MatrixAt u (productAddr b n) (A*Q)) := by
  have h := room
  unfold areaEnd at h
  have bound : ProductRoom (squarePlan n b) w :=
    rectangular_room false hn le_rfl le_rfl (by omega) (by omega)
      (by unfold gramAddr; omega) (by unfold adjAddr; omega) (by unfold productAddr; omega)
      (by unfold gramAddr; omega) (by unfold adjAddr; omega) (by unfold productAddr; omega)
      (Or.inl (by unfold gramAddr productAddr; omega)) (Or.inl (by unfold adjAddr productAddr; omega))
  obtain ⟨u,k,run,hk,f,out⟩ := rectangle_product false 45 47 48 7 7 7 (by decide) r.gram r.adj r.product
    r.dim r.dim r.dim r.one r.zero r.dim bound le_rfl le_rfl hn A Q aa qq wa wq grow word
  exact ⟨u,k,run,hk,f,fun i j => out i j i.isLt j.isLt⟩

private theorem adjust_low {b n : ℕ} (h : 257 ≤ b) : ∀ r ∈ adjustCells b n, 50 < r := by
  intro i hi
  simp only [adjustCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton,adjAddr] at hi
  omega

private theorem adjust_gram {b n : ℕ} (h : 257 ≤ b) :
    ∀ x, gramAddr b n ≤ x → x < gramAddr b n+n*n → x ∉ adjustCells b n := by
  intro i lo hi
  simp [adjustCells,gramAddr,adjAddr,areaEnd] at lo hi ⊢
  omega

private theorem pass_adjust {b n : ℕ} : passCells (adjAddr b n) n ⊆ adjustCells b n := by
  intro i hi
  simp only [passCells,diagCells,diagScratch,adjustCells,Finset.mem_insert,Finset.mem_union,Finset.mem_Ico,
    Finset.mem_singleton,adjAddr,areaEnd] at hi ⊢
  omega

private theorem init_adjust {b n : ℕ} : insert 108 (passCells (adjAddr b n) n) ⊆ adjustCells b n := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|h
  · simp [adjustCells]
  · exact pass_adjust h

private def adjustFee (n : ℕ) :=
  n*(n*(10*n+14)+10)+15 + (7*n+7) + (n*n*15+8) + 2

private def AdjustState {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) (m : Memory) :=
  KernelRegs n b m ∧ MatrixAt m (gramAddr b n) A ∧ MatrixAt m (adjAddr b n) (scaledAdj A i) ∧
    m 106 = ((i+1:ℕ):ℤ) ∧ m 107 = ((n-1-i:ℕ):ℤ)

private theorem adjust_bump {w : Window} {m : Memory} {n i : ℕ}
    (one : m 4 = 1) (cur : m 106 = ((i+1:ℕ):ℤ)) (left : m 107 = ((n-1-i:ℕ):ℤ))
    (hi : i < n-1) (top : 256 < w.hi) (bound : n ≤ w.hi) :
    Path w ({106,107}:Finset ℕ) (block [.add 106 106 4,.sub 107 107 4]) m 2
      (fun u => u 106 = ((i+1+1:ℕ):ℤ) ∧ u 107 = ((n-1-(i+1):ℕ):ℤ)) := by
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have a := addressWord w (show i+1 ≤ w.hi by omega)
  have bb := addressWord w (show n-1-i ≤ w.hi by omega)
  have w : bits ((n:ℤ)-1-i) ≤ (w.env 0).width := by
    rw [← Nat.cast_one,← Nat.cast_sub (by omega : 1 ≤ n),← Nat.cast_sub (by omega : i ≤ n-1)]
    exact bb
  apply Path.block (paid := by decide) <;> candidate_eval

private theorem adjust_step {w : Window} {n b G i : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (aSmall : magnitude A G)
    (first : 0 < n) (lo : 257 ≤ b) (room : areaEnd n b ≤ w.hi)
    (iW : i < n-1) (cost : 2*((n+2)*adjWidth G n)+n+1 ≤ (w.env 0).width)
    (m : Memory) (st : AdjustState b A i m) :
    Path w (adjustCells b n) (.seq adjProduct (.seq adjTrace (.seq (diagonalPass adjValue)
      (block [.add 106 106 4,.sub 107 107 4])))) m (adjustFee n) (AdjustState b A (i+1)) := by
  let U := (n+2)*adjWidth G n
  let Q := scaledAdj A i
  let H := A*Q
  let F := G+i*adjWidth G n+n
  have wa : magnitude A U := fun j k => within_power (aSmall j k) (by
    unfold U; have := Nat.le_mul_of_pos_left (adjWidth G n) (show 0 < n+2 by omega)
    unfold adjWidth at *; omega)
  have wq : magnitude Q U := fun j k => within_power (scaled_magnitude A aSmall i (by omega) j k)
    (Nat.mul_le_mul_right _ (by omega))
  have h0 := room
  unfold areaEnd at h0
  have qHi : adjAddr b n+n*n ≤ w.hi := by unfold adjAddr; omega
  have pHi : productAddr b n+n*n ≤ w.hi := by unfold productAddr; omega
  have nHi : n ≤ n*n := Nat.le_mul_of_pos_right _ first
  have nn : n+1 ≤ w.hi := by omega
  have tf : F+n+1 ≤ U := by
    calc
      _ ≤ i*adjWidth G n + adjWidth G n := by unfold F adjWidth; omega
      _ = (i+1)*adjWidth G n := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have cost' : max (2*U) (2*U+n)+1 ≤ (w.env 0).width := by change _ at cost; omega
  obtain ⟨r,g,q,cur,left⟩ := st
  obtain ⟨u,k,prod,hk,fu,prodH⟩ := adj_product_spec A Q first lo room r g q wa wq (times_power _ _) cost'
  have fsub : productWithCells (squarePlan n b) ⊆ adjustCells b n :=
    product_in_adjust (by simp [squarePlan,rectanglePlan,productAddr,adjAddr]; omega)
      (by simp [squarePlan,rectanglePlan,productAddr,areaEnd]; omega)
  have fu' := fu.mono fsub
  have up := r.keep fu' (adjust_low lo)
  have Hbound : magnitude H F := multiply_magnitude aSmall (scaled_magnitude A aSmall _ (by omega))
  have Hroom : 257 ≤ productAddr b n := by unfold productAddr; omega
  obtain ⟨v,j,trace,ht,fr,res⟩ := matrix_trace_spec H prodH up.product up.dim up.one up.zero
    Hroom pHi nn Hbound (times_power _ _) (by omega)
  have subTrace : traceCells ⊆ adjustCells b n := by
    intro a ha
    simp [traceCells,adjustCells] at ha ⊢
    omega
  have pre := fu'.trans (fr.mono subTrace)
  have vp := r.keep pre (adjust_low lo)
  have h106 : 106 ∉ productWithCells (squarePlan n b) := by
    simp [productWithCells,squarePlan,rectanglePlan,ProductPlan.frame,productCells,productScratch,productAddr]
    omega
  have curb : v 106 = ((i+1:ℕ):ℤ) := ((fr 106 (by decide)).trans (fu 106 h106)).trans cur
  have view : MatrixAt v (productAddr b n) H := matrixAt_keep prodH fr (by
    intro a lo hi; simp [traceCells]; omega)
  have traceB := trace_magnitude Hbound
  have hw (j k : Fin n) : bits (H j k) ≤ (w.env 0).width := expWord (Hbound j k) (by omega)
  have sizeMul (j k : Fin n) : (H j k*((i+1:ℕ):ℤ)).natAbs ≤ 2^(F+n) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
    exact Nat.mul_le_mul (Hbound j k) ((show i+1 ≤ n by omega).trans Nat.lt_two_pow_self.le)
  have vw (j k : Fin n) : bits (H j k*((i+1:ℕ):ℤ)) ≤ (w.env 0).width := expWord (sizeMul j k) (by omega)
  have dw (j k : Fin n) : bits (H j k*((i+1:ℕ):ℤ)-H.trace) ≤ (w.env 0).width := by
    apply expWord (E := F+n+1) _ (by omega)
    rw [pow_succ',two_mul]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (sizeMul j k) traceB)
  obtain ⟨z,l,pass,hl,fz,rr⟩ := adj_pass_spec H first view vp.product vp.adj vp.dim vp.square vp.one vp.zero
    curb res Hroom (by unfold adjAddr; omega) qHi pHi (Or.inl (by unfold productAddr adjAddr; omega)) nn
    (by omega) hw (expWord traceB (by omega : F+n+1 ≤ (w.env 0).width)) vw dw
  have hold106 : z 106 = ((i+1:ℕ):ℤ) := (fz 106 (by simp [passCells,diagCells,diagScratch,adjAddr]; omega)).trans curb
  have h107 : 107 ∉ productWithCells (squarePlan n b) := by
    simp [productWithCells,squarePlan,rectanglePlan,ProductPlan.frame,productCells,productScratch,productAddr]
    omega
  have hold107 : z 107 = ((n-1-i:ℕ):ℤ) := by
    rw [fz 107 (by simp [passCells,diagCells,diagScratch,adjAddr]; omega),fr 107 (by decide),fu 107 h107]
    exact left
  have priorFrame := pre.trans (fz.mono pass_adjust)
  have pz := r.keep priorFrame (adjust_low lo)
  obtain ⟨t,e,bump,he,fe,a,c⟩ := adjust_bump (w := w) pz.one hold106 hold107 iW (by omega) (by omega)
  have frame := priorFrame.trans (fe.mono (by (intro i h; simp [adjustCells] at h ⊢; omega)))
  have afterQ := matrixAt_keep rr fe (by
    intro x lx hx
    have h : 257 ≤ adjAddr b n := by unfold adjAddr; omega
    simp
    omega)
  refine ⟨t,k+(j+(l+e)),prod.seq (trace.seq (pass.seq bump)),by unfold adjustFee; omega,
    frame,r.keep frame (adjust_low lo),matrixAt_keep g frame (adjust_gram lo),?_,a,c⟩
  exact afterQ

private theorem adjust_start {w : Window} {m : Memory} {n : ℕ}
    (one : m 4 = 1) (dim : m 7 = n) (hn : 0 < n) (nw : n ≤ w.hi) (hi : 256 < w.hi) :
    Path w ({106,107}:Finset ℕ) (block [.const 106 1,.sub 107 7 4]) m 2
      (fun u => u 106 = 1 ∧ u 107 = ((n-1:ℕ):ℤ)) := by
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  have wn := addressWord w nw
  apply Path.block (paid := by decide) <;> candidate_eval

private theorem adjust_transfer {w : Window} {n b i : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {m : Memory}
    (lo : 257 ≤ b) (st : AdjustState b A i m) : AdjustState b A i (m.update ctl 1) := by
  have f : SameOutside ({256}:Finset ℕ) m (m.update ctl 1) :=
    (SameOutside.refl _ _).update (by decide) _
  obtain ⟨r,g,q,k,left⟩ := st
  exact ⟨r.keep f (by decide),matrixAt_keep g f (by intro a ha hb; simp [gramAddr] at ha ⊢; omega),
    matrixAt_keep q f (by intro a ha hb; simp [adjAddr] at ha ⊢; omega),
    (f 106 (by decide)).trans k,(f 107 (by decide)).trans left⟩

private def buildFee (n : ℕ) := n*n*14+14+(n-1)*(adjustFee n+3)

private theorem build_adj_spec {w : Window} {m : Memory} {n b G : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (small : magnitude A G) (hn : 0 < n) (lo : 257 ≤ b) (room : areaEnd n b ≤ w.hi)
    (cost : 2*((n+2)*adjWidth G n)+n+1 ≤ (w.env 0).width)
    (r : KernelRegs n b m) (input : MatrixAt m (gramAddr b n) A) :
    Path w (adjustCells b n) buildAdj m (buildFee n)
      (fun u => MatrixAt u (adjAddr b n) (scaledAdj A (n-1))) := by
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ hn
  have top : 256 < w.hi := by unfold areaEnd at room; omega
  have qp : adjAddr b n+n*n ≤ w.hi := by unfold adjAddr areaEnd at *; omega
  have pp : productAddr b n+n*n ≤ w.hi := by unfold productAddr areaEnd at *; omega
  obtain ⟨u,k,fill,hk,fu,mat⟩ := init_identity r.product r.adj r.dim r.square r.one r.zero
    (by unfold adjAddr; omega) qp pp (by (unfold areaEnd at room; omega))
  have f := fu.mono (init_adjust (b := b) (n := n))
  have regs := r.keep f (adjust_low lo)
  obtain ⟨z,j,setup,hj,fz,next,left⟩ := adjust_start regs.one regs.dim hn (by omega) top
  have all := f.trans (fz.mono (by (intro a h; simp [adjustCells] at h ⊢; omega)))
  have state : AdjustState b A 0 z := ⟨r.keep all (adjust_low lo),matrixAt_keep input all (adjust_gram lo),
    matrixAt_keep mat fz (by intro a ap ax; simp [adjAddr] at ap ⊢; omega),next,by simpa using left⟩
  have control : ctl ∈ adjustCells b n := by simp [adjustCells,ctl_eq]
  obtain ⟨v,l,loop,hl,fv,post⟩ := counted (r := 107) top control (by omega) (AdjustState b A)
    (fun _ _ _ h => h.2.2.2.2) (fun _ _ _ h => adjust_transfer (w := w) lo h)
    (fun _ hi m h => adjust_step A small hn lo room hi cost m h) 0 (Nat.zero_le _) z state
  refine ⟨v,k+(j+l),fill.seq (setup.seq loop),?_,all.trans fv,post.2.2.1⟩
  simp only [Nat.sub_zero] at hl
  unfold buildFee
  omega

private theorem matrix_vec_magnitude {n A B : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {v : Fin n → ℤ}
    (m : magnitude M A) (w : ∀ i, (v i).natAbs ≤ 2^B) :
    ∀ i, (M.mulVec v i).natAbs ≤ 2^(A+B+n) := by
  intro i
  unfold Matrix.mulVec dotProduct
  refine (magnitude_sum _ (fun j => ?_)).trans (times_power ..)
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul (m i j) (w j)

private theorem load_factor {w : Window} {m : Memory} {p : ℕ} {v : ℤ}
    (src : m 48 = p) (lo : 257 ≤ p) (hi : p < w.hi)
    (read : m p = v) (word : bits v ≤ (w.env 0).width) :
    Path w ({54}:Finset ℕ) (block [.load 54 48]) m 1 (fun u => u 54 = v) := by
  have wp := addressWord w hi.le
  apply Path.block (paid := by decide) <;> candidate_eval

private theorem start_remainders {w : Window} {m : Memory} {p n : ℕ} {d : ℤ}
    (src : m 48 = p) (dim : m 7 = n) (one : m 4 = 1) (zero : m 5 = 0) (v : m 54 = d)
    (pW : p ≤ w.hi) (nW : n ≤ w.hi) (hi : 256 < w.hi) :
    Path w ({41,60,62}:Finset ℕ) (block [move 60 48,move 62 7,.const 41 1]) m 3 (CheckState p n d) := by
  have wp := addressWord w pW
  have wn := addressWord w nW
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := addressWord w (n := 1) (by omega)
  apply Path.block (paid := by decide) <;> unfold move <;> try unfold CheckState
  all_goals candidate_eval

private theorem divide_spec {w : Window} {m : Memory} {n b G U : ℕ}
    (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (hn : 0 < n) (det : C.det ≠ 0)
    (lo : 257 ≤ b) (room : areaEnd n b ≤ w.hi) (r : KernelRegs n b m)
    (gramData : MatrixAt m (gramAddr b n) (gram C))
    (adjData : MatrixAt m (adjAddr b n) (scaledAdj (gram C) (n-1)))
    (rhsData : VectorAt m (normalAddr b n) (Cᵀ.mulVec y))
    (gramSmall : magnitude (gram C) G) (rhsSmall : ∀ i, ((Cᵀ.mulVec y) i).natAbs ≤ 2^G)
    (uB : (n+2)*adjWidth G n ≤ U) (word : 2*U+n+1 ≤ (w.env 0).width) :
    Path w (fullKernelCells b n) divideTest m (10*n*n+45*n+61)
      (fun u => u 41 = if ∀ i, numerator C y i % scaleFactor C hn = 0 then 1 else 0) := by
  let A := gram C
  let Q := scaledAdj A (n-1)
  let R := Cᵀ.mulVec y
  let d := scaleFactor C hn
  let a := gramAddr b n
  let q := adjAddr b n
  let p := productAddr b n
  let rhs := normalAddr b n
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ hn
  have pb : b ≤ p := by unfold p productAddr; omega
  have pl := lo.trans pb
  have ql := lo.trans (show b ≤ q by unfold q adjAddr; omega)
  have al := lo.trans (show b ≤ a by unfold a gramAddr; omega)
  have rl := lo.trans (show b ≤ rhs by unfold rhs normalAddr; omega)
  have endA : a+n*n ≤ rhs := by unfold a rhs gramAddr normalAddr; omega
  have endR : rhs+n ≤ q := by unfold rhs q normalAddr adjAddr; omega
  have endQ : q+n*n ≤ p := by unfold q p adjAddr productAddr; omega
  have endP : p+n*n = areaEnd n b := by unfold p productAddr areaEnd; ring
  have hiP : p+n*n ≤ w.hi := endP ▸ room
  have hw : n ≤ w.hi := by omega
  have K := scaled_magnitude A gramSmall (n-1) (by omega)
  have small : G+(n-1)*adjWidth G n+n ≤ U := by
    have p : G+n ≤ adjWidth G n := by unfold adjWidth; omega
    calc _ ≤ (n-1)*adjWidth G n+adjWidth G n := by omega
         _ = n*adjWidth G n := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
         _ ≤ _ := (Nat.mul_le_mul_right _ (by omega)).trans uB
  have boundQ : magnitude Q U := fun i j => within_power (K i j) (by omega)
  have boundR (i : Fin n) : (R i).natAbs ≤ 2^U := within_power (rhsSmall i) (by omega)
  have width : max (2*U) (2*U+n)+1 ≤ (w.env 0).width := by omega
  have room₁ : ProductRoom (rectanglePlan n n 1 1 a q p false) w :=
    rectangular_room false hn (by omega) (by omega) hw hw al ql pl
      (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl endQ)
  obtain ⟨u,k,prod,hk,fu,out⟩ := rectangle_product (w := w) false 45 47 48 7 4 4 (by decide) r.gram r.adj r.product
    r.dim r.one r.one r.one r.zero r.dim room₁ (show 1 ≤ n from hn) (show 1 ≤ n from hn) (by decide) A Q gramData adjData
    (fun i j => within_power (gramSmall i j) (by omega)) boundQ (times_power _ _) width
  have scalar : u p = d := by
    simpa [d,scaleFactor,Q,A] using out (⟨0,hn⟩:Fin n) (⟨0,hn⟩:Fin n) (by change 0<1; decide) (by change 0<1; decide)
  have dSmall : d.natAbs ≤ 2^U :=
    within_power (multiply_magnitude gramSmall K ⟨0,hn⟩ ⟨0,hn⟩) small
  have uR := r.keep fu (product_after_bank pl)
  obtain ⟨v,j,read,hl,fv,fac⟩ := load_factor (w := w) uR.product pl (by omega) scalar (expWord dSmall (by omega))
  have keep (z : ℕ) (lz : 257 ≤ z) (sp : z < p) : v z = m z := by
    rw [fv z (by simp; omega),fu z (by
      simp [productWithCells,ProductPlan.frame,productCells,productScratch,rectanglePlan]
      omega)]
  have qRead : MatrixAt v q Q := by
    intro i j
    have idx := matrix_index i j
    rw [keep _ (by omega) (by omega)]
    exact adjData i j
  have rRead : VectorAt v rhs R := by
    intro i
    have idx := i.isLt
    rw [keep _ (by omega) (by omega)]
    exact rhsData i
  have vR := uR.keep fv (by decide)
  have room₂ : ProductRoom (rectanglePlan n 1 n 1 q rhs p false) w :=
    rectangular_room false hn le_rfl le_rfl (by omega) hw ql rl pl
      (by omega) (by simp; omega) (by simp; omega) (Or.inl endQ) (Or.inl (by simp; omega))
  obtain ⟨t,l,mul,hm,ft,vec⟩ := rectangle_product false 47 46 48 4 7 4 (by decide)
    vR.adj vR.normal vR.product vR.one vR.dim vR.one vR.one vR.zero vR.dim room₂
    le_rfl le_rfl (by decide) Q (fun i _ => R i) qRead (rect_vector rRead) boundQ (fun i _ => boundR i)
    (times_power _ _) width
  have keep54 : t 54 = d := (ft 54 (by
    simp [productWithCells,ProductPlan.frame,productCells,productScratch,rectanglePlan]; omega)).trans fac
  have reg := vR.keep ft (product_after_bank pl)
  let answers := List.ofFn (numerator C y)
  have length : answers.length = n := List.length_ofFn
  have below : p+answers.length ≤ w.hi := by rw [length]; omega
  have lookup : ReadWords t p answers := by
    intro i hi
    have iW : i < n := length ▸ hi
    have line := vec ⟨i,iW⟩ (0:Fin 1) iW (by decide)
    change t (p+i*1+0) = numerator C y ⟨i,iW⟩ at line
    simpa only [answers,List.getElem_ofFn,Nat.mul_one,Nat.add_zero] using line
  obtain ⟨z,e,prepare,he,fz,initial⟩ := start_remainders (w := w) reg.product (length.symm ▸ reg.dim)
    reg.one reg.zero keep54 (by omega) (by rw [length]; omega) (by omega)
  have live : ReadWords z p answers := by
    intro i hi
    rw [fz _ (by simp; omega)]
    exact lookup i hi
  have adjBound (x : ℤ) (hx : x ∈ answers) : x.natAbs ≤ 2^U := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact within_power (matrix_vec_magnitude K rhsSmall i) (by omega)
  have nz := (scaled_gram C det hn).1
  obtain ⟨endState,f,loop,hf,ff,res⟩ := remainder_loop answers initial live pl below nz adjBound dSmall (by omega)
  have f1 : productWithCells (rectanglePlan n n 1 1 a q p false) ⊆ fullKernelCells b n :=
    product_in_kernel pb
      (by change p+1*1 ≤ areaEnd n b; rw [← endP]; omega)
  have f2 : productWithCells (rectanglePlan n 1 n 1 q rhs p false) ⊆ fullKernelCells b n :=
    product_in_kernel pb
      (by change p+n*1 ≤ areaEnd n b; rw [← endP]; omega)
  have check : checkCells ⊆ fullKernelCells b n := by intro i h; simp [fullKernelCells,checkCells] at h ⊢; omega
  have factor : ({54}:Finset ℕ) ⊆ fullKernelCells b n := by intro i h; simp [fullKernelCells] at h ⊢; omega
  refine ⟨endState,k+(j+(l+(e+f))),prod.seq (read.seq (mul.seq (prepare.seq loop))),?_,
    (fu.mono f1).trans ((fv.mono factor).trans ((ft.mono f2).trans
      ((fz.mono (by (intro i h; simp [fullKernelCells] at h ⊢; omega))).trans (ff.mono check)))),?_⟩
  · rw [length] at hf
    ring_nf at hk hm ⊢
    omega
  · have eq : (∀ x ∈ answers, x%d=0) ↔ (∀ i, numerator C y i % scaleFactor C hn = 0) := by
      simp [answers,List.mem_ofFn,d]
    rw [ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)] at res
    exact res

private theorem cleared_magnitude {D T E : ℕ} (x : ℚ) (d : D ≤ 2^E) (q : (Ratio.ofRat x).small T) :
    (cleared D x).natAbs ≤ 2^(T+E) := by
  rw [cleared,Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul q.1 ((Nat.div_le_self ..).trans d)

private def solveFee (n : ℕ) :=
  (n*(n*(10*n+14)+10)+15)+(n*(10*n+24)+15)+buildFee n+(10*n*n+45*n+61)

private def coreFee (n : ℕ) := 19*(n*n+n)+34+solveFee n

private theorem core_paid (a : Input) : coreFee a.n ≤ memberBudget a := by
  let n := a.n
  have h : coreFee n ≤ 1000*(n+1)^4 := by
    have m := Nat.mul_le_mul_right (adjustFee n+3) (Nat.sub_le n 1)
    simp only [coreFee,solveFee,buildFee,adjustFee] at *
    ring_nf at m ⊢
    omega
  unfold memberBudget
  apply h.trans
  apply Nat.mul_le_mul (by decide)
  exact (Nat.pow_le_pow_left (show n+1 ≤ a.X by dsimp [n,Input.X]; omega) _).trans
    (Nat.pow_le_pow_right a.positive (by decide))

private theorem normalized_reads (a : Input) (v : Vec a.n) (m : Memory) (b : ℕ)
    (mout : ReadWords m b ((matrixValues a.B).map (cleared (commonDen a v))))
    (vout : ReadWords m (b+a.n*a.n) ((List.ofFn v).map (cleared (commonDen a v)))) :
    MatrixAt m b (integralMatrix a v) ∧ VectorAt m (b+a.n*a.n) (integralRhs a v) := by
  constructor
  · intro i j
    have value := mout (i.val*a.n+j.val) (by simpa [matrixValues_length] using matrix_index i j)
    rw [List.getElem_map,matrix_fraction_val] at value
    simpa [Nat.add_assoc,integralMatrix] using value
  · intro i
    simpa [integralRhs] using vout i.val (by simp)

private theorem start_and_normalize (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n)
    (m : Memory) (size : sized w a 2 (updateWords a b v))
    (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (vw : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) (dw : clearedWidth a+1 ≤ (w.env 0).width) :
    let p := entryEnd w (updateWords a b v)
    Path w (fullKernelCells p a.n) (.seq (block scratchLayout) clearFractions) m (19*(a.n*a.n+a.n)+34)
      (fun u => KernelRegs a.n p u ∧ MatrixAt u p (integralMatrix a v) ∧
        VectorAt u (p+a.n*a.n) (integralRhs a v)) := by
  let p := entryEnd w (updateWords a b v)
  have above := w.above
  have low : 257 ≤ p := by unfold p entryEnd; omega
  obtain ⟨u,k,start,hk,fu,setup⟩ := start_workspace data regs size
  have read := keep_packet data fu (by decide)
  have ru := update_regs_keep regs fu (by decide)
  obtain ⟨z,j,normalize,hj,fz,mout,vout⟩ := normalize_packets read ru setup size vw dw
  have fix₀ : ({42,43,44,45,46,47,48,49,50,51}:Finset ℕ) ⊆ fullKernelCells p a.n := by
    intro i h
    simp [fullKernelCells] at h ⊢
    omega
  have fix₁ : normalizationCells p a.n ⊆ fullKernelCells p a.n := by
    intro i h
    simp [normalizationCells,denCells,scaleCells,scaleScratch,fullKernelCells,areaEnd] at h ⊢
    omega
  have keep (r : ℕ) (lo : r ≤ 51) (neq : r ≠ 49) : z r = u r := by
    apply fz
    simp [normalizationCells,denCells,scaleCells,scaleScratch]
    omega
  have pos : KernelRegs a.n p z :=
    ⟨(keep 4 (by decide) (by decide)).trans ru.one,(keep 5 (by decide) (by decide)).trans ru.zero,
      (keep 7 (by decide) (by decide)).trans ru.dim,(keep 43 (by decide) (by decide)).trans setup.mat,
      (keep 44 (by decide) (by decide)).trans setup.vector,(keep 45 (by decide) (by decide)).trans setup.gram,
      (keep 46 (by decide) (by decide)).trans setup.rhs,(keep 47 (by decide) (by decide)).trans setup.adj,
      (keep 48 (by decide) (by decide)).trans setup.prod,(keep 50 (by decide) (by decide)).trans setup.square⟩
  exact ⟨z,k+j,start.seq normalize,by omega,(fu.mono fix₀).trans (fz.mono fix₁),
    pos,normalized_reads a v z p mout vout⟩

private theorem gram_and_rhs {n b T E : ℕ} {w : Window} {m : Memory}
    (C : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ)
    (hn : 0 < n) (lo : 257 ≤ b) (room : areaEnd n b ≤ w.hi) (r : KernelRegs n b m)
    (mat : MatrixAt m b C) (vec : VectorAt m (b+n*n) v)
    (mw : magnitude C T) (vw : ∀ i, (v i).natAbs ≤ 2^T)
    (grow : n*2^(2*T) ≤ 2^E) (word : max (2*T) E+1 ≤ (w.env 0).width) :
    Path w (fullKernelCells b n) (.seq makeGram makeNormalRhs) m
      (n*(n*(10*n+14)+10)+15+(n*(10*n+24)+15))
      (fun u => KernelRegs n b u ∧ MatrixAt u (gramAddr b n) (gram C) ∧
        VectorAt u (normalAddr b n) (Cᵀ.mulVec v)) := by
  obtain ⟨u,k,gramRun,hk,fu,gram⟩ := normal_matrix C hn lo room r mat mw grow word
  have ru := r.keep fu (product_after_bank (by simp [rectanglePlan,gramAddr]; omega))
  have keep (a : ℕ) (alo : 257 ≤ a) (ahi : a < gramAddr b n) : a ∉
      productWithCells (rectanglePlan n n n n b b (gramAddr b n) true) := by
    simp [productWithCells,ProductPlan.frame,rectanglePlan,productCells,productScratch]
    omega
  obtain ⟨z,j,rhsRun,hj,fz,rhs⟩ := normal_vector C v hn lo room ru
    (matrixAt_keep mat fu (by intro a alo ahi; exact keep a (by omega) (by unfold gramAddr; omega)))
    (vectorAt_keep vec fu (by intro a alo ahi; exact keep a (by omega) (by unfold gramAddr; omega)))
    mw vw grow word
  have matRead := matrixAt_keep gram fz (by
    intro a alo ahi
    simp [productWithCells,ProductPlan.frame,productCells,productScratch,rectanglePlan]
    unfold gramAddr normalAddr at *
    omega)
  have fr₁ := product_in_kernel (b := b) (n := n) (p := rectanglePlan n n n n b b (gramAddr b n) true)
    (by simp [rectanglePlan,gramAddr]; omega) (by simp [rectanglePlan,gramAddr,areaEnd]; omega)
  have fr₂ := product_in_kernel (b := b) (n := n) (p := rectanglePlan n 1 n 1 b (b+n*n) (normalAddr b n) true)
    (by simp [rectanglePlan,normalAddr]; omega) (by simp [rectanglePlan,normalAddr,areaEnd]; omega)
  exact ⟨z,k+j,gramRun.seq rhsRun,by omega,(fu.mono fr₁).trans (fz.mono fr₂),
    ru.keep fz (product_after_bank (by simp [rectanglePlan,normalAddr]; omega)),matRead,rhs⟩

private theorem normalization_magnitude (a : Input) (v : Vec a.n)
    (vw : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) :
    magnitude (integralMatrix a v) (clearedWidth a) ∧
      ∀ i, ((integralRhs a v) i).natAbs ≤ 2^clearedWidth a := by
  have den : commonDen a v ≤ 2^denWidth a := common_den_bound a v vw
  constructor
  · intro i j
    change (cleared (commonDen a v) (a.B i j)).natAbs ≤ 2^(payloadBits a+denWidth a)
    exact cleared_magnitude (a.B i j) den (seed_words a i j)
  · intro i
    change (cleared (commonDen a v) (v i)).natAbs ≤ 2^(payloadBits a+denWidth a)
    exact cleared_magnitude (v i) den (word_vec_rat v vw i)

private theorem solve_integers {w : Window} {m : Memory} {n p T : ℕ}
    (C : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) (hn : 0 < n) (det : C.det ≠ 0)
    (lo : 257 ≤ p) (cap : areaEnd n p ≤ w.hi) (regs : KernelRegs n p m)
    (read : MatrixAt m p C) (vec : VectorAt m (p+n*n) y)
    (cW : magnitude C T) (yW : ∀ i, (y i).natAbs ≤ 2^T)
    (cost : 2*((n+2)*adjWidth (2*T+n) n)+n+1 ≤ (w.env 0).width) :
    Path w (fullKernelCells p n) (.seq (.seq makeGram makeNormalRhs) (.seq buildAdj divideTest)) m
      (solveFee n) (fun u => u 41 = if ∀ i, numerator C y i % scaleFactor C hn = 0 then 1 else 0) := by
  let G := 2*T+n
  let U := (n+2)*adjWidth G n
  have cost' : 2*U+n+1 ≤ (w.env 0).width := cost
  have gW : G ≤ U := by
    have g : G ≤ adjWidth G n := by unfold adjWidth; omega
    exact g.trans (Nat.le_mul_of_pos_left (adjWidth G n) (show 0 < n+2 by omega))
  obtain ⟨z,j,normal,hj,fz,r2,gramData,rhs⟩ := gram_and_rhs C y hn lo cap regs read vec cW yW
    (times_power n (2*T)) (by (rw [max_eq_right (Nat.le_add_right _ _)]; omega))
  have transposeW : magnitude Cᵀ T := fun i j => cW j i
  have gramW : magnitude (gram C) G := by
    unfold G
    rw [two_mul]
    exact multiply_magnitude transposeW cW
  have rhsW : ∀ i, ((Cᵀ.mulVec y) i).natAbs ≤ 2^G := by
    unfold G
    rw [two_mul]
    exact matrix_vec_magnitude transposeW yW
  obtain ⟨t,l,adj,hl,ft,Q⟩ := build_adj_spec (gram C) gramW hn lo cap cost' r2 gramData
  have r3 := r2.keep ft (adjust_low lo)
  have gram' := matrixAt_keep gramData ft (adjust_gram lo)
  have rhs' := vectorAt_keep rhs ft (by intro j lo hi; simp [adjustCells,normalAddr,adjAddr,areaEnd] at *; omega)
  obtain ⟨q,e,divide,he,fq,out⟩ := divide_spec C y hn det lo cap r3 gram' Q rhs'
    gramW rhsW (show (n+2)*adjWidth G n ≤ U from le_rfl) cost'
  have sub : adjustCells p n ⊆ fullKernelCells p n := by
    intro i hi
    simp [adjustCells,fullKernelCells,adjAddr] at hi ⊢
    omega
  exact ⟨q,j+(l+e),normal.seq (adj.seq divide),by unfold solveFee; omega,
    fz.trans ((ft.mono sub).trans fq),out⟩

private theorem core_path (a : Input) (w : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory)
    (size : sized w a 2 (updateWords a b v)) (data : PacketData w (updateWords a b v) m) (regs : UpdateRegs a w m)
    (vw : ∀ z ∈ wordsV v, bits z ≤ payloadBits a) :
    let p := entryEnd w (updateWords a b v)
    Path w (fullKernelCells p a.n) code m (coreFee a.n)
      (fun u => u 41 = if v ∈ lattice a.B then 1 else 0) := by
  let p := entryEnd w (updateWords a b v)
  let n := a.n
  let U := arithmeticWidth a
  have pos : 257 ≤ p := by unfold p entryEnd; have := w.above; omega
  have cost : 2*U+n+1 ≤ (w.env 0).width := kernel_word_room a size.2
  have gW : gramWidth a ≤ U := by
    have g : gramWidth a ≤ adjWidth (gramWidth a) n := by unfold adjWidth; omega
    exact g.trans (Nat.le_mul_of_pos_left (adjWidth (gramWidth a) n) (show 0 < n+2 by omega))
  have dom : clearedWidth a ≤ gramWidth a := by unfold gramWidth; omega
  have big : U ≤ 2*U+n :=
    (Nat.le_mul_of_pos_left U (by decide : 0 < 2)).trans (Nat.le_add_right _ _)
  have roomM : clearedWidth a+1 ≤ (w.env 0).width :=
    (Nat.add_le_add_right (dom.trans (gW.trans big)) 1).trans cost
  obtain ⟨u,k,initial,hk,fu,state,mat,vec⟩ := start_and_normalize a w b v m size data regs vw roomM
  obtain ⟨cW,yW⟩ := normalization_magnitude a v vw
  obtain ⟨q,e,solve,he,fq,out⟩ := solve_integers (integralMatrix a v) (integralRhs a v) a.valid.1
    (integral_matrix_det a v) pos (workspace_capacity a size) state mat vec cW yW cost
  refine ⟨q,k+e,initial.seq solve,by unfold coreFee; omega,fu.trans fq,?_⟩
  have law := remainders_iff a v
  by_cases h : v ∈ lattice a.B
  · simpa only [ite_eq_left h,ite_eq_left (law.mpr h)] using out
  · simpa only [ite_eq_right h,ite_eq_right (law.not.mpr h)] using out

/-- The charged preimage test for every represented update call. -/
theorem kernel : MembershipKernel code := by
  intro a w b v m size width packet regs prior _ _
  let p := entryEnd w (updateWords a b v)
  have below := packet.room
  have high := w.above
  have atPayload (z : ℤ) (h : z ∈ wordsV v) : bits z ≤ payloadBits a :=
    width _ (List.mem_append_right _ h)
  obtain ⟨u,k,run,cnt,keep,flag⟩ := core_path a w b v m size packet regs atPayload
  have sep (i : ℕ) (hi : i < p) (lo : i < 41 ∨ 256 < i) : i ∉ fullKernelCells p a.n := by
    simp [fullKernelCells]
    omega
  have preserve : PacketData w (updateWords a b v) u := by
    refine ⟨(keep 0 (sep _ (by unfold p entryEnd; omega) (by decide))).trans packet.base,
      (keep 1 (sep _ (by unfold p entryEnd; omega) (by decide))).trans packet.brkReg,
      (keep 2 (sep _ (by unfold p entryEnd; omega) (by decide))).trans packet.top,
      (keep 257 (sep _ (by unfold p entryEnd; omega) (by decide))).trans packet.brk,
      below,(keep w.ptr (sep _ (by unfold p entryEnd; omega) (by omega))).trans packet.head,?_⟩
    intro i hi
    exact (keep _ (sep _ (by unfold p entryEnd; omega) (by omega))).trans (packet.word i hi)
  have still : UpdateRegs a w u := update_regs_keep regs keep (by
    apply Finset.disjoint_left.mpr
    intro i hi lo
    simp at lo
    exact sep i (by unfold p entryEnd; omega) (by omega) hi)
  have same : u 40 = incumbentAt w a := (keep _ (sep _ (by unfold p entryEnd; omega) (by decide))).trans prior
  have frame : fullKernelCells p a.n ⊆ footprint w :=
    fullKernel_footprint (by unfold p entryEnd; omega) (workspace_capacity a size)
  exact ⟨u,k,run,cnt.trans (core_paid a),keep.mono frame,preserve,still,same,flag⟩

end IntegerPreimage

def localCertificate (s : Image) : CodeCert s .candidate code :=
  localCertificateWith s IntegerPreimage.kernel

def certificate (s : Image) (part : s.part .candidate = code) : SlotCert s .candidate :=
  install part (localCertificate s)

end LinftySVP.Layered.Main.Impl.Candidate
