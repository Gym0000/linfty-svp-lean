import LinftySVP.Layered.Enumeration.Impl.Small.Journal
import LinftySVP.Layered.Enumeration.Impl.Amplify.Handle
import LinftySVP.Layered.Impl.Amplify.Layout

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Small

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Merge Main.Impl.Leaf
open Amplify (addr_word)
set_option linter.unusedSimpArgs false

def appendWrites (b : ℕ) : Finset ℕ := {12,13,14,15,25,26,40,41,42,43,44,45,b+1,b+7,b+8,b+9}

private def appendTrace (w b : ℕ) (x y z : ℤ) : List Signed.Line :=
  [.lit 12 0, .lit 13 1, .lit 14 2, .lit 15 3, .lit 25 7, .lit 26 4,
    .add 40 0 25 w 7, .load 40 40 (w+7) b,
    .add 41 40 26 b 4, .add 42 41 15 (b+4 : ℕ) 3,
    .load 43 41 (b+4) x, .add 41 41 13 (b+4 : ℕ) 1,
    .load 44 41 (b+5) y, .add 41 41 13 (b+5 : ℕ) 1, .load 45 41 (b+6) z,
    .sub 43 12 43 0 x, .sub 45 12 45 0 z,
    .store 42 43 (b+7) (-x), .add 42 42 13 (b+7 : ℕ) 1, .store 42 44 (b+8) y,
    .add 42 42 13 (b+8 : ℕ) 1, .store 42 45 (b+9) (-z),
    .add 41 40 13 b 1, .store 41 14 (b+1) 2]

private def appendedMemory (m : Memory) (b : ℕ) (x y z : ℤ) : Memory :=
  (((m.update (b+7) (-x)).update (b+8) y).update (b+9) (-z)).update (b+1) 2

private theorem replay_log {m : Memory} {w b : ℕ} {x y z : ℤ} (hb : 257 < b) (i : ℕ) (hi : b ≤ i) :
    Signed.replay (appendTrace w b x y z) m i = appendedMemory m b x y z i := by
  have low (j : ℕ) (hj : j ≤ 45) : i ≠ j := by omega
  simp only [appendTrace,appendedMemory,Signed.replay,Signed.Line.put,Signed.Line.dest,
    Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply,Fin.coe_ofNat_eq_mod,
    Nat.reduceMod,zero_sub]
  simp only [low 12 (by decide), low 13 (by decide), low 14 (by decide), low 15 (by decide), low 25 (by decide), low 26 (by decide), low 40 (by decide), low 41 (by decide), low 42 (by decide), low 43 (by decide), low 44 (by decide), low 45 (by decide),ite_false]

private theorem append_valid {W : Window} {m : Memory} {w b : ℕ} {x y z : ℤ}
    (base : m 0 = w) (addr : m (w+7) = b)
    (vx : m (b+4) = x) (vy : m (b+5) = y) (vz : m (b+6) = z)
    (wLow : 257 < w) (bLow : 257 < b) (wHigh : w+7 < W.hi) (bHigh : b+9 < W.hi)
    (logWidth : bits (b : ℤ) ≤ (W.env 0).width)
    (hx : bits x ≤ (W.env 0).width) (hy : bits y ≤ (W.env 0).width)
    (hz : bits z ≤ (W.env 0).width) :
    Signed.valid W (appendWrites b) (appendTrace w b x y z) m := by
  have lo (k r : ℕ) (hr : r ≤ 45) : b+k ≠ r := by omega
  have headNe (r : ℕ) (hr : r ≤ 45) : w+7 ≠ r := by omega
  have small (i : ℕ) (h : i ≤ 7) : bits (i : ℤ) ≤ (W.env 0).width := addr_word (by omega)
  have high (i : ℕ) (h : i ≤ 9) : bits ((b+i : ℕ) : ℤ) ≤ (W.env 0).width := addr_word (by omega)
  have bw : bits (w : ℤ) ≤ (W.env 0).width := addr_word (by omega)
  have nx : bits (-x) ≤ (W.env 0).width := bits_neg_word x ▸ hx
  have nz : bits (-z) ≤ (W.env 0).width := bits_neg_word z ▸ hz
  have b4 : (b : ℤ)+4 = (b+4 : ℕ) := by omega
  have b5 : ((b+4 : ℕ) : ℤ)+1 = (b+5 : ℕ) := by omega
  have b6 : ((b+5 : ℕ) : ℤ)+1 = (b+6 : ℕ) := by omega
  have b7' : ((b+4 : ℕ) : ℤ)+3 = (b+7 : ℕ) := by omega
  have b8 : ((b+7 : ℕ) : ℤ)+1 = (b+8 : ℕ) := by omega
  have b9 : ((b+8 : ℕ) : ℤ)+1 = (b+9 : ℕ) := by omega
  have b1 : (b : ℤ)+1 = (b+1 : ℕ) := by omega
  have w7 : (w : ℤ)+7 = (w+7 : ℕ) := by omega
  simp only [appendTrace,appendWrites,Signed.valid,Signed.Line.allowed,
    Signed.Line.dest,Signed.Line.put,Signed.Line.value,
    Layered.Refines.Arithmetic.eval,Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
    Finset.mem_insert,Finset.mem_singleton,zero_sub,Int.toNat_natCast,
    b4,b5,b6,b7',b8,b9,b1,w7,Nat.reduceEqDiff,ite_false,ite_true,base,eq_self,or_true,true_or,false_or,or_false,true_and,and_true,
    headNe 12 (by decide), headNe 13 (by decide), headNe 14 (by decide), headNe 15 (by decide), headNe 25 (by decide), headNe 26 (by decide), headNe 40 (by decide), headNe 41 (by decide), headNe 42 (by decide), headNe 43 (by decide), headNe 44 (by decide), headNe 45 (by decide)]
  simp (config := {failIfUnchanged := false}) only [
    lo 4 12 (by decide), lo 4 13 (by decide), lo 4 14 (by decide), lo 4 15 (by decide), lo 4 25 (by decide), lo 4 26 (by decide), lo 4 40 (by decide), lo 4 41 (by decide), lo 4 42 (by decide), lo 4 43 (by decide), lo 4 44 (by decide), lo 4 45 (by decide),
    lo 5 12 (by decide), lo 5 13 (by decide), lo 5 14 (by decide), lo 5 15 (by decide), lo 5 25 (by decide), lo 5 26 (by decide), lo 5 40 (by decide), lo 5 41 (by decide), lo 5 42 (by decide), lo 5 43 (by decide), lo 5 44 (by decide), lo 5 45 (by decide),
    lo 6 12 (by decide), lo 6 13 (by decide), lo 6 14 (by decide), lo 6 15 (by decide), lo 6 25 (by decide), lo 6 26 (by decide), lo 6 40 (by decide), lo 6 41 (by decide), lo 6 42 (by decide), lo 6 43 (by decide), lo 6 44 (by decide), lo 6 45 (by decide),
    ite_false,ite_true,addr,vx,vy,vz]
  repeat' apply And.intro
  all_goals first
    | trivial
    | rfl
    | exact small _ (by decide)
    | exact high _ (by decide)
    | exact addr_word wHigh.le
    | assumption
    | omega
    | (simp; omega)

private theorem append_stored {m : Memory} {b : ℕ} {num den x y z : ℤ}
    (rows : Copy.Stored m b [0,1,num,den,x,y,z]) :
    Copy.Stored (appendedMemory m b x y z) b [0,2,num,den,x,y,z,-x,y,-z] := by
  intro j hj
  have k : j < 10 := hj
  have r0 : m b = 0 := by simpa using rows 0 (by simp)
  have r3 : m (b+3) = den := rows 3 (by simp)
  have r4 : m (b+4) = x := rows 4 (by simp)
  have r5 : m (b+5) = y := rows 5 (by simp)
  have r6 : m (b+6) = z := rows 6 (by simp)
  interval_cases j <;> simp [appendedMemory,Finsupp.update_apply,r0,(rows 2 (by simp)),r3,r4,r5,r6]

private theorem seed_words (a : Input) (hn : a.n = 1) :
    journalWords a (.seed a) =
      [0,1,(Journal.seed a).rho.num,(Journal.seed a).rho.den,
        (seedVector a (firstIndex a)).num,(seedVector a (firstIndex a)).den,
        coord a.B (seedVector a) (firstIndex a)] := by
  simp only [journalWords,Journal.seed,List.length_cons,List.length_nil,Nat.reduceAdd,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,wordsQ,record_one a hn]
  rfl

private theorem opposite_words (a : Input) (hn : a.n = 1) :
    journalWords a (oppositeJournal a) =
      [0,2,(Journal.seed a).rho.num,(Journal.seed a).rho.den,
        (seedVector a (firstIndex a)).num,(seedVector a (firstIndex a)).den,
        coord a.B (seedVector a) (firstIndex a),
        -(seedVector a (firstIndex a)).num,(seedVector a (firstIndex a)).den,
        -coord a.B (seedVector a) (firstIndex a)] := by
  simp only [journalWords,oppositeJournal,List.length_cons,List.length_nil,Nat.reduceAdd,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,wordsQ,record_one a hn,
    record_opposite a hn (initial a.B a.valid).property.1,Pi.neg_apply,
    Rat.num_neg_eq_neg_num,Rat.den_neg_eq_den,coord_neg a (initial a.B a.valid).property.1]
  rfl

theorem logBounds (p : Prices) (a : Input) (hn : a.n = 1) :
    (rootWindow a).hi ≤ p.logBase a ∧ 257 < p.logBase a ∧
      p.logBase a+9 < p.indexA a ∧ p.indexA a < (p.window a).hi := by
  have slots : 2 ≤ p.slots a := Nat.le_add_right .. 
  have localTop : 258 ≤ (rootWindow a).hi := by change 258 ≤ cap _ _; unfold cap; omega
  have base : (rootWindow a).hi ≤ p.logBase a := Nat.le_add_right .. 
  refine ⟨base,by omega,?_,(p.handle_addresses_lt a).2.1⟩
  rw [Prices.indexA, hn]
  omega

theorem append_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    (hn : a.n = 1) (hi : w.hi ≤ (rootWindow a).hi)
    (pk : PacketData w (wordsB a.B ++ p.handle a) m)
    (seed : holds (journalRep p a (.seed a)) m) :
    ∃ u, Steps (p.window a) (block appendOpposite) m u 24 ∧
      SameOutside (appendWrites (p.logBase a)) m u ∧
      Copy.Stored u (p.logBase a) (journalWords a (oppositeJournal a)) := by
  let b := p.logBase a
  let W := p.window a
  let v := seedVector a
  let i := firstIndex a
  let x := (v i).num
  let y : ℤ := (v i).den
  let z := coord a.B v i
  have bounds := logBounds p a hn
  have high : w.hi ≤ W.hi := hi.trans (Image.windowBounds p a).1
  have basisLen : (wordsB a.B).length = 3 := by
    rw [Main.Impl.Amplify.wordsB_len,hn]
  have hp : (wordsB a.B ++ p.handle a).length = 9 := by
    simp [basisLen,Amplify.handle_length]
  have hd := pk.word 6 (by rw [hp]; decide)
  have off : 6 - (wordsB a.B).length = 3 := by rw [basisLen]
  have hlog : m (w.ptr+7) = b := by
    rw [List.getElem_append_right (by omega)] at hd
    simpa only [off,show w.ptr+1+6 = w.ptr+7 by omega,Prices.handle,List.getElem_cons_succ,
      List.getElem_cons_zero] using hd
  have rows := journal_stored seed
  rw [seed_words a hn] at rows
  have rx : m (b+4) = x := rows 4 (by simp)
  have ry : m (b+5) = y := rows 5 (by simp)
  have rz : m (b+6) = z := rows 6 (by simp)
  obtain ⟨d,hd⟩ := seed
  have facts := hd.2.2.1 (seedVector a) (by simp [Journal.seed])
  have wq : ∀ t ∈ wordsQ (v i), bits t ≤ (W.env 0).width := fun t ht =>
    Main.Impl.Amplify.payload_word (Image.windowBounds p a).2 (facts.2.2.1 t
      (by simp only [wordsV,List.mem_flatten,List.mem_ofFn]; exact ⟨_,⟨i,rfl⟩,ht⟩))
  have wk : p.coordinate.atInput a ≤ W.width := by
    have h := Nat.le_mul_of_pos_left (p.coordinate.atInput a + 2) a.valid.1
    change _ ≤ stdWidth a + a.n * (p.coordinate.atInput a+2) + 8
    omega
  have wz : bits z ≤ (W.env 0).width :=
    (facts.2.2.2 i).trans (wk.trans (show W.width ≤ W.width + addressBits (max W.hi 0) + 2 by omega))
  have pa := pk.room
  rw [hp] at pa
  have above := w.above
  have valid := append_valid (W := W) pk.base hlog rx ry rz w.above bounds.2.1
    (by omega) (bounds.2.2.1.trans bounds.2.2.2)
    (p.handle_bits_zero a (by dsimp only [b]; simp [Prices.handle]))
    (wq x (by simp [x,wordsQ])) (wq y (by simp [y,wordsQ])) wz
  obtain ⟨hSafe,hWrite,hEval⟩ := Signed.trace (w := W) (by omega) valid
  have codeEq : (appendTrace w.ptr b x y z).map Signed.Line.op = appendOpposite := rfl
  rw [codeEq] at hSafe hWrite hEval
  let u := evalBlock appendOpposite m
  refine ⟨u,Steps.block _ hSafe,evalBlock_frame hWrite,?_⟩
  rw [opposite_words a hn]
  intro j hj
  change u (b+j) = _
  rw [show u = Signed.replay (appendTrace w.ptr b x y z) m from hEval, replay_log bounds.2.1 _ (by omega)]
  exact (append_stored rows) j hj

end LinftySVP.Layered.Enumeration.Impl.Small
