import LinftySVP.Layered.Impl.ReduceBasis.MVSortRuns
import LinftySVP.Layered.Impl.ReduceBasis.MVRationalAccess
import LinftySVP.Layered.Impl.ReduceBasis.MVPosition

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel

def atRecord (p i : ℕ) := p+3*i
structure Record (v : Memory) (p : ℕ) (k : Key) : Prop where
  value : Rational.Pair v p k.1
  ptr : v (p+2)=k.2

def Buffer (v : Memory) (p : ℕ) (xs : List Key) := ∀ j : Fin xs.length, Record v (atRecord p j.val) xs[j]

theorem Record.keep {v u p k D} (h : Record v p k) (fr : SameOutside D v u)
    (safe : ∀ i≤2,p+i∉D) : Record u p k :=
  ⟨keepPair fr (by simpa using safe 0 (by decide)) (safe 1 (by decide)) h.value,(fr _ (safe 2 (by decide))).trans h.ptr⟩
theorem Buffer.keep {v u p xs D} (h : Buffer v p xs) (fr : SameOutside D v u)
    (safe : ∀ i∈Finset.Ico p (p+3*xs.length),i∉D) : Buffer u p xs := by
  intro j; apply (h j).keep fr
  intro i low; apply safe; simp [atRecord]; have := j.isLt; omega
theorem Buffer.head {a p x xs} (h : Buffer a p (x::xs)) : Record a p x := h ⟨0,by simp⟩
theorem Buffer.tail {a p x xs} (h : Buffer a p (x::xs)) : Buffer a (p+3) xs := by
  intro i
  have old := h (⟨i.val+1,by simp⟩ : Fin (x::xs).length)
  change Record a (atRecord p (i.val+1)) (x::xs)[i.val+1] at old
  simpa [atRecord,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old
theorem Buffer.cons {a p x xs} (h : Record a p x) (t : Buffer a (p+3) xs) : Buffer a p (x::xs) := by
  intro j; cases j using Fin.cases with
  | zero => exact h
  | succ i => simpa [atRecord,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using t i
theorem Buffer.append {a p xs ys} (h : Buffer a p xs) (g : Buffer a (atRecord p xs.length) ys) : Buffer a p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa [atRecord] using g
  | cons x xs ih =>
    apply Buffer.cons h.head
    apply ih h.tail
    simpa [atRecord,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using g

theorem Buffer.split {a p xs ys} (h : Buffer a p (xs++ys)) : Buffer a p xs ∧ Buffer a (atRecord p xs.length) ys := by
  induction xs generalizing p with
  | nil => exact ⟨fun i => Fin.elim0 i,by simpa [atRecord] using h⟩
  | cons x xs ih =>
    obtain ⟨before,after⟩ := ih h.tail
    exact ⟨Buffer.cons h.head before,by simpa [atRecord,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using after⟩

theorem address_path (dst source ix : R) (v : Memory) (p i : ℕ) (fromP : v source.val=(p : ℤ))
    (input : v ix.val=(i : ℤ)) (safe : source.val≠48) (safeI : ix.val≠48) :
    ∃ u, Physical (record dst source ix) v u ∧ SameOutside {48,dst.val} v u ∧ u dst.val=(atRecord p i : ℤ) := by
  let os : Ops := [.add addr ix ix,.add addr addr ix,.add dst source addr]
  have exec := Physical.blockRun os v (by simp [os,Named.Op.lower])
  have fr := evalBlock_frame (ops := os) (m := v) (d := ({48,dst.val} : Finset ℕ)) (by
    simp [os,addr,writesIn,Op.writeAddress,Named.Op.lower,bank])
  exact ⟨_,exec,fr,by simp [os,addr,atRecord,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,safe,safeI,fromP,input]; ring⟩

theorem fetch_score (dst src : R) (v : Memory) (p : ℕ) (q : ℚ) (ph : 257<p) (dh : 49<dst.val) (rp : v src.val=(p : ℤ))
    (no : src.val≠dst.val) (dn : (dst+1).val=dst.val+1) (oneV : v 45=1) (val : Rational.Pair v p q) :
    let u := evalBlock (qread dst src) v
    SameOutside {48,dst.val,dst.val+1} v u ∧ Rational.Pair u dst.val q := by
  refine ⟨evalBlock_frame ?_,?_⟩
  · simp [qread,addr,writesIn,Op.writeAddress,Named.Op.lower,bank,dn]
  · constructor <;> simp (disch := omega) [qread,addr,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      dn,no,rp,oneV,(by omega),val.num,val.den,ite_eq_right] <;> omega

theorem save_score (dst src : R) (v : Memory) (p : ℕ) (q : ℚ) (ph : 257<p) (sh : 49 < src.val) (dp : v dst.val=(p : ℤ))
    (sn : (src+1).val=src.val+1) (oneV : v 45=1) (data : Rational.Pair v src.val q) :
    let u := evalBlock (qwrite dst src) v
    SameOutside {48,p,p+1} v u ∧ Rational.Pair u p q := by
  have next : ((p : ℤ)+1).toNat=p+1 := by omega
  refine ⟨evalBlock_frame ?_,?_⟩
  · simp (disch := omega) [qwrite,addr,one,writesIn,Op.writeAddress,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dp,next,oneV,ite_eq_right]
  · constructor <;> simp (disch := omega) [qwrite,addr,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      dp,sn,next,oneV,data.num,data.den,ite_eq_right] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
