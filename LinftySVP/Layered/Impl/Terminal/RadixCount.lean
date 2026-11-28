import LinftySVP.Layered.Impl.Terminal.RecordLabels
import LinftySVP.Layered.Impl.Terminal.GroupLayout

/-! Count the zero digits in one pass over the actual interleaved key/ID
stream. The pointers can be either of the terminal's two sort buffers. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
open Algorithm Structured Kit Termination Search.Terminal

def Pairs (m : Memory) : ℕ → List Radix.Record → Prop
  | _, [] => True
  | p, x::xs => m p=x.key ∧ m (p+1)=x.id ∧ Pairs m (p+2) xs

theorem Pairs.keep {m u p xs} (old : Pairs m p xs)
    (keep : ∀ i, p ≤ i → i < p+2*xs.length → u i=m i) : Pairs u p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    simp only [List.length_cons] at keep
    exact ⟨(keep _ le_rfl (by omega)).trans old.1,(keep _ (by omega) (by omega)).trans old.2.1,
      ih old.2.2 (fun i lo hi => keep i (by omega) (by omega))⟩

theorem Pairs.append {m p xs ys} (a : Pairs m p xs) (b : Pairs m (p+2*xs.length) ys) : Pairs m p (xs++ys) := by
  induction xs generalizing p with
  | nil => simpa using b
  | cons x xs ih =>
    simp only [List.length_cons] at b
    exact ⟨a.1,a.2.1,ih a.2.2 (by rwa [show p+2+2*xs.length=p+2*(xs.length+1) by omega])⟩

def readBit : Ops := [.load 155 152,.ediv 156 155 151,.emod 156 156 Machine.two,.add 152 152 Machine.two]
def countBody := Machine.seqs [block readBit,.ifPos 156 .skip (.atom (.add 154 154 Machine.one))]
def countRegs : Finset ℕ := {152,154,155,156,ctl}
def countWrites := insert 153 (insert ctl countRegs)

private theorem count_one (m : Memory) (p acc : ℕ) (x : Radix.Record) (D : ℤ) (low : 257 < p)
    (src : m 152=p) (value : m p=x.key) (c : m 154=acc) (div : m 151=D) (one : m 241=1) (two : m 242=2) :
    ∃ u k, RawPath countBody m u k ∧ k ≤ 8 ∧ SameOutside countRegs m u ∧
      u 152=((p+2 : ℕ) : ℤ) ∧ u 154=((acc+if Radix.digit D x=0 then 1 else 0 : ℕ) : ℤ) := by
  let v := evalBlock readBit m
  have part := raw_block readBit m (by decide)
  have f := block_frame (D := {152,155,156}) readBit m (by decide)
  have read : v 156=Radix.digit D x ∧ v 152=((p+2 : ℕ) : ℤ) := by
    simp [v,readBit,Radix.digit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,src,value,div,two]
  have counter := (f 154 (by decide)).trans c
  have literal := (f 241 (by decide)).trans one
  have first := f.mono (by decide : ({152,155,156}:Finset ℕ) ⊆ countRegs)
  rcases Radix.digit_cases D x with z|z
  · have inc : RawPath (.atom (.add 154 154 Machine.one)) v (v.update 154 ((acc+1 : ℕ) : ℤ)) 1 := by
      change v 154=(acc : ℤ) at counter
      change v 241=1 at literal
      simpa [Named.Op.lower,bank,Op.eval,counter,literal] using RawPath.atom v (.add 154 154 Machine.one) (by intro d h; cases h)
    have off : ¬0 < v 156 := by rw [read.1,z]; omega
    refine ⟨_,_,part.seq ((RawPath.no (r := (156 : Fin 256)) (a := .skip) off inc).seq (.skip _)),by decide,
      (first.update (a := 154) (by decide) _).update (by decide) 1,?_,?_⟩ <;>
      simp [Finsupp.update_apply,show ctl=256 by rfl,z,read.2]
  · have pos : 0 < v 156 := by rw [read.1,z]; decide
    exact ⟨v,_,part.seq ((RawPath.yes (r := (156 : Fin 256)) pos (.skip v)).seq (.skip v)),by decide,first,read.2,
      by simpa [z] using counter⟩

theorem count_loop (xs : List Radix.Record) (D : ℤ) (m : Memory) (p acc : ℕ) (low : 257 < p)
    (data : Pairs m p xs) (src : m 152=p) (c : m 154=acc) (div : m 151=D) (one : m 241=1) (two : m 242=2)
    (cnt : m 153=xs.length) :
    ∃ u k, RawPath (Machine.counted 153 countBody) m u k ∧ k ≤ 12*xs.length+3 ∧
      SameOutside countWrites m u ∧ u 154=((acc+(Radix.bucket D false xs).length : ℕ) : ℤ) := by
  induction xs generalizing m p acc with
  | nil =>
    exact ⟨_,3,.done (r := (153 : Fin 256)) (by change ¬0 < m 153; rw [cnt]; decide),by simp,
      (SameOutside.refl _ _).update (by decide) 1,by simpa [Radix.bucket,Finsupp.update_apply,show ctl=256 by rfl] using c⟩
  | cons x xs ih =>
    let next := acc+if Radix.digit D x=0 then 1 else 0
    obtain ⟨v,k,cell,paid,f,ptr,sum⟩ := count_one m p acc x D low src data.1 c div one two
    have count := (f 153 (by decide)).trans cnt
    have lit := (f 241 (by decide)).trans one
    let t := (v.update 153 xs.length).update ctl 1
    have dec : RawPath (.atom (.sub 153 153 Machine.one)) v (v.update 153 xs.length) 1 := by
      simpa [Named.Op.lower,bank,Op.eval,count,lit] using RawPath.atom v (.sub 153 153 Machine.one) (by intro d h; cases h)
    have frame : SameOutside countWrites m t := ((f.mono (by decide : countRegs ⊆ countWrites)).update
      (a := 153) (by decide) _).update (a := ctl) (by decide) _
    have tail := data.2.2.keep (u := t) (fun i lo _ => frame i (by simp [countWrites,countRegs,show ctl=256 by rfl]; omega))
    obtain ⟨u,j,rest,bj,g,out⟩ := ih t (p+2) next (by omega) tail (by simpa [t,Finsupp.update_apply,show ctl=256 by rfl] using ptr)
      (by simpa [t,next,Finsupp.update_apply,show ctl=256 by rfl] using sum) ((frame 151 (by decide)).trans div)
      ((frame 241 (by decide)).trans one) ((frame 242 (by decide)).trans two) (by simp [t,Finsupp.update_apply,show ctl=256 by rfl])
    refine ⟨u,_,.more (r := (153 : Fin 256)) (by change 0 < m 153; rw [cnt]; simp) (cell.seq dec) rest,
      by simp only [List.length_cons,Nat.mul_succ]; omega,frame.trans g,?_⟩
    by_cases z : Radix.digit D x=0 <;> simpa [next,Radix.bucket,List.filter_cons,z,add_assoc,add_comm,add_left_comm] using out

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
