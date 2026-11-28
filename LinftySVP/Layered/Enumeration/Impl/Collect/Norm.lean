import LinftySVP.Layered.Enumeration.Impl.Collect.Journal

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open Implementation (rationalInfNorm rationalInfNorm_cast)
open scoped Classical
open private Candidate.Ratio.ofRat Candidate.Ratio.ofRat_value Candidate.Ratio.keepMax
  Candidate.Ratio.zero Candidate.Ratio.small Candidate.Ratio.small_zero
  Candidate.startVector Candidate.norm_scan Candidate.NormState
  Candidate.Coordinates.keep Candidate.vector_coordinates Candidate.word_vec_rat Candidate.norm_of_vector
  from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

private theorem chosenMagnitude (xs : List ℚ) (q : ℚ) :
    ∃ r ∈ q::xs, xs.foldl Candidate.Ratio.keepMax (Candidate.Ratio.ofRat q) = Candidate.Ratio.ofRat r := by
  induction xs generalizing q with
  | nil => exact ⟨q,by simp,rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, Candidate.Ratio.keepMax]; split
    · obtain ⟨r,hr,out⟩ := ih x; exact ⟨r,List.mem_cons_of_mem _ hr,out⟩
    · obtain ⟨r,hr,out⟩ := ih q
      exact ⟨r,by simpa [or_assoc,or_left_comm,or_comm] using Or.inr (a := r = x) hr,out⟩

private theorem chosenNorm {n : ℕ} (x : Vec n) :
    ∃ q ∈ (0 : ℚ)::List.ofFn x,
      (List.ofFn x).foldl Candidate.Ratio.keepMax Candidate.Ratio.zero = Candidate.Ratio.ofRat q ∧
      rationalInfNorm x = |q| := by
  obtain ⟨q,mem,h⟩ := chosenMagnitude (List.ofFn x) 0
  have r := Candidate.norm_of_vector x
  rw [show Candidate.Ratio.zero = Candidate.Ratio.ofRat 0 from rfl,h,Candidate.Ratio.ofRat_value,← rationalInfNorm_cast] at r
  exact ⟨q,mem,h,by exact_mod_cast r.symm⟩

theorem normWordBound (a : Input) (x : Vec a.n) (h : WordBound a (wordsV x)) :
    WordBound a (wordsQ (rationalInfNorm x)) := by
  obtain ⟨q,mem,_,norm⟩ := chosenNorm x
  intro z hz
  simp only [norm,wordsQ,Rat.num_abs_eq_abs_num,Rat.den_abs_eq_den,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases List.mem_cons.mp mem with rfl | mem
  · rcases hz with rfl | rfl
    · exact Nat.zero_le _
    · change 1 ≤ payloadBits a; have := a.valid.1; unfold payloadBits bootstrapBits; omega
  · have words : ∀ y ∈ wordsQ q, bits y ≤ payloadBits a := fun y hy =>
      h y (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ((List.mem_ofFn.mp mem).imp fun i hi => congrArg wordsQ hi),hy⟩)
    rcases hz with rfl | rfl
    · have r := words q.num (by simp [wordsQ])
      rcases le_total 0 q.num with h | h
      · simpa only [abs_of_nonneg h] using r
      · simpa [abs_of_nonpos h,bits,FasterSVP.RAM.bits] using r
    · exact words q.den (by simp [wordsQ])

theorem journalRadiusBound {p : Prices} {a : Input} {j : Journal a.n} {h : Heap}
    (rep : journalRep p a j h) : WordBound a (wordsQ j.rho) := by
  have first := rep.2.1; let v := j.rows[j.first]
  have active : v ∈ j.active := List.mem_toFinset.mpr <| List.mem_iff_getElem.mpr
    ⟨0,by simp; omega,by simpa [v] using List.getElem_drop (i := 0)⟩
  have words := normWordBound a v (rep.2.2.1 v (List.getElem_mem first)).2.2.1
  rwa [rep.2.2.2.1 v active] at words

theorem ratio_cross_gt (q r : ℚ) :
    0 < q.num * r.den - r.num * q.den ↔ r < q := by rw [sub_pos, Rat.lt_iff]

theorem ratio_cross_lt (q r : ℚ) :
    q.num * r.den - r.num * q.den < 0 ↔ q < r := by rw [sub_neg, Rat.lt_iff]

def normWrites : Finset ℕ := Finset.Ico 20 30 ∪ {256}

private theorem normalizeNum {W : Window} {m : Memory} {z d : ℤ}
    (lo : 256 < W.hi) (zero : m 5 = 0) (num : m 23 = z) (den : m 24 = d)
    (word : bits z ≤ (W.env 0).width) :
    Path W normWrites (.seq (.atom (.sub 25 5 23)) (.ifPos 25 (.atom (.add 23 25 5)) .skip)) m 4
      (fun u => u 23 = |z| ∧ u 24 = d) := by
  have safe : safeOp W m ((Named.Op.sub (25 : Fin 256) 5 23).lower bank 0) := by collect_eval [zero,num,word]
  let u := m.update 25 (-z)
  have init : Steps W (.atom (.sub 25 5 23)) m u 1 := by
    simpa [u,Named.Op.lower,regAddr,Op.eval,zero,num] using Steps.atom (Named.Op.sub (25 : Fin 256) 5 23) (by intro a h; cases h) safe
  have f : SameOutside normWrites m u := (SameOutside.refl _ _).update (by decide) _
  have u25 : u 25 = -z := by simp [u]
  have wb : bits (u 25) ≤ (W.env 0).width := by simpa [u25,bits,FasterSVP.RAM.bits] using word
  by_cases h : z < 0
  · have u5 : u 5 = 0 := by simp [u,zero]
    have safe : safeOp W u ((Named.Op.add (23 : Fin 256) 25 5).lower bank 0) := by collect_eval [u5,wb]
    have step : Steps W (.atom (.add 23 25 5)) u (u.update 23 (-z)) 1 := by
      simpa [Named.Op.lower,regAddr,Op.eval,u25,u5] using Steps.atom (Named.Op.add (23 : Fin 256) 25 5) (by intro a h; cases h) safe
    exact ⟨_,3,init.seq (Steps.ifTrue (r := 25) (by change 0 < u 25; omega) lo wb step),by decide,
      f.update (by decide) _,by simp [u,den,abs_of_neg h]⟩
  · exact ⟨_,4,init.seq (Steps.ifFalse (r := 25) (a := .atom (.add 23 25 5)) (by change ¬0 < u 25; omega) lo wb (Steps.skip W u)),
      le_rfl,f.update (by decide) _,by simp [u,control_eq,num,den,abs_of_nonneg (le_of_not_gt h)]⟩

theorem normFrom_path {p : Prices} {a : Input} {m : Memory} {b : ℕ}
    (r : Fin 256) (rh : 24 < r.val) (x : Vec a.n)
    (lo : 257 < b) (room : b+2*a.n ≤ (p.window a).hi)
    (source : m r.val = b) (dim : m 7 = a.n) (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2)
    (read : Stored m b (wordsV x)) (word : WordBound a (wordsV x)) :
    Path (p.window a) normWrites (normFrom r) m (16*a.n+12)
      (fun u => u 23 = (rationalInfNorm x).num ∧ u 24 = (rationalInfNorm x).den) := by
  let qs := List.ofFn x; let r0 := Candidate.Ratio.zero
  let init := Candidate.startVector r; let t := evalBlock init m
  have ctrl : ctl < (p.window a).hi := by rw [control_eq]; omega
  have reg : r.val < (p.window a).hi := by have := r.isLt; omega
  have safe : safeBlock (p.window a) init m := by collect_eval [init,Candidate.startVector,source,dim,zero,two,(by omega)]
  have frame := evalBlock_frame (by collect_eval [init,Candidate.startVector,normWrites] : writesIn normWrites init m)
  have len : qs.length = a.n := List.length_ofFn
  have ready : Candidate.NormState b 2 qs.length r0 t := by
    collect_eval [Candidate.NormState,r0,Candidate.Ratio.zero,t,init,Candidate.startVector,source,dim,zero,two,one,(by omega),len]
  have each (q : ℚ) (hq : q ∈ qs) : Candidate.Ratio.small (payloadBits a) (Candidate.Ratio.ofRat q) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq; exact Candidate.word_vec_rat x word i
  have roomWord := payload_width p a
  obtain ⟨u,k,scan,paid,fu,un,ud,width⟩ := Candidate.norm_scan qs r0 ready (by omega) ctrl
    (by rw [len]; intro i hi; omega) (by omega) (by rw [len]; omega)
    (Candidate.Coordinates.keep (Candidate.vector_coordinates x read) frame (by intro i _; simp [normWrites]; omega))
    (Candidate.Ratio.small_zero _) each (by omega)
  obtain ⟨q,_,eq,norm⟩ := chosenNorm x
  change (qs.foldl Candidate.Ratio.keepMax r0) = _ at eq
  rw [eq] at un ud width
  obtain ⟨z,j,absRun,bound,fz,rnum,rden⟩ := normalizeNum ctrl
    (((frame.trans (fu.mono (by decide))) 5 (by decide)).trans zero) un ud (bits_of_natAbs width.1 (by omega))
  exact ⟨z,5+(k+j),(Steps.block _ safe).seq (scan.seq absRun),by omega,
    frame.trans ((fu.mono (by decide)).trans fz),
    by rw [norm,Rat.num_abs_eq_abs_num,Rat.den_abs_eq_den]; exact ⟨rnum,rden⟩⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
