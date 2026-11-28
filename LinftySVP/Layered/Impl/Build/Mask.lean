import LinftySVP.Layered.Impl.Build.RightWire
import LinftySVP.Layered.Impl.Build.SignedTrace

/-! Turn the quotient numerators into sign bits in place, preserving the
unread suffix and every earlier decision, including a zero numerator. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Merge.Signed
open private Controller.maskStep from LinftySVP.Layered.Impl.Build.RightWire
open private Candidate.IntegerPreimage.counted Candidate.Path from LinftySVP.Layered.Impl.Candidate

def bit (z d : ℤ) : ℕ := if z*d < 0 then 1 else 0
def maskCells (p n : ℕ) := Finset.Ico 20 25 ∪ {194,197,256} ∪ Finset.Ico p (p+n)
abbrev maskCode := Controller.maskStep

private theorem mask_load {w : Window} {m : Memory} (p : ℕ) (z d : ℤ)
    (lo : 257 ≤ p) (hi : p < w.hi) (ptr : m 194 = p) (input : m p = z)
    (scalar : m 54 = d) (zero : m 149 = 0) (width : bits z+bits d ≤ (w.env 0).width) :
    ∃ u, Steps w (block [.load 20 194,Controller.copy 21 54]) m u 2 ∧ SameOutside ({20,21} : Finset ℕ) m u ∧
      u 20 = z ∧ u 21 = d := by
  let tr : List Line := [.load 20 194 p z,.add 21 54 149 d 0]
  have ok : SignedTrace.check w {20,21} tr (PageTrace.initial m) := by
    simp [tr,SignedTrace.check,SignedTrace.legal,SignedTrace.advance,SignedTrace.destReg,Line.add,Line.dest,
      PageTrace.initial,ptr,input,scalar,zero,show bits (0:ℤ)=0 from rfl]; omega
  obtain ⟨path,fr,rec⟩ := SignedTrace.run (by change 256 < _; omega) ok
  have keep : (evalBlock (tr.map Line.op) m) 21 = d+0 := rec.1 21
  rw [add_zero] at keep
  exact ⟨_,path,fr,rec.1 20,keep⟩

private theorem mask_store {w : Window} {m : Memory} (p k b : ℕ)
    (lo : 257 ≤ p) (hi : p < w.hi) (kr : k+1 ≤ w.hi) (small : b ≤ 1) (ptr : m 194 = p)
    (cnt : m 197 = (k+1 : ℕ)) (flag : m 23 = b) (one : m 150 = 1) :
    ∃ u, Steps w (block [.store 194 23,.add 194 194 150,.sub 197 197 150]) m u 3 ∧
      SameOutside ({194,197,p} : Finset ℕ) m u ∧ u 194 = (p+1 : ℕ) ∧ u 197 = k ∧ u p = b := by
  let tr : List Merge.Words.Instruction := [.store 194 23 p b,.add 194 194 150 p 1,.sub 197 197 150 (k+1) 1]
  have ok : PageTrace.check w {194,197,p} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Merge.Words.Instruction.dest,
      PageTrace.initial,ptr,cnt,flag,one] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨path,fr,rec⟩ := PageTrace.run (by change 256 < _; omega) ok
  have e := rec.2 p lo
  change _ = (if p=p then (b:ℤ) else m p) at e
  rw [ite_eq_left (rfl : p=p)] at e
  exact ⟨_,path,fr,rec.1 194,rec.1 197,e⟩

private theorem mask_item {w : Window} {m : Memory} (p k : ℕ) (z d : ℤ)
    (lo : 257 ≤ p) (hi : p < w.hi) (kr : k+1 ≤ w.hi) (ptr : m 194 = p) (count : m 197 = (k+1 : ℕ))
    (input : m p = z) (den : m 54 = d) (zero : m 149 = 0) (one : m 150 = 1)
    (width : bits z+bits d ≤ (w.env 0).width) :
    ∃ u j, Steps w maskCode m u j ∧ j ≤ 12 ∧ SameOutside (maskCells p 1) m u ∧
      u 194 = (p+1 : ℕ) ∧ u 197 = k ∧ u p = bit z d := by
  obtain ⟨a,read,fa,left,right⟩ := mask_load p z d lo hi ptr input den zero width
  obtain ⟨b,j,sign,paid,fb,flag⟩ := RightCoset.sign_path z d left right (by change 256 < _; omega) width
  have target : b 23 = (bit z d : ℤ) := by split_ifs at flag ⊢ <;> simp_all [bit]
  have small : bit z d ≤ 1 := by unfold bit; split <;> decide
  have use (r : ℕ) (s : 24 < r) (t : r < 256) := (fb r (by simp; omega)).trans (fa r (by simp; omega))
  obtain ⟨u,store,fc,pointer,remaining,out⟩ := mask_store p k (bit z d) lo hi kr small
    ((use 194 (by decide) (by decide)).trans ptr) ((use 197 (by decide) (by decide)).trans count) target
    ((use 150 (by decide) (by decide)).trans one)
  refine ⟨u,_,read.seq (sign.seq (store.seq (Steps.skip w u))),by omega,
    (fa.mono ?_).trans ((fb.mono ?_).trans (fc.mono ?_)),pointer,remaining,out⟩
  all_goals intro a ha
  all_goals simp only [maskCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
  all_goals omega

private structure MaskState {n : ℕ} (p : ℕ) (nums : Fin n → ℤ) (D : ℤ) (j : ℕ) (m : Memory) : Prop where
  ptr : m 194 = (p+j : ℕ)
  count : m 197 = (n-j : ℕ)
  den : m 54 = D
  zero : m 149 = 0
  one : m 150 = 1
  prefixWords : ∀ i : Fin n, i.val < j → m (p+i.val) = bit (nums i) D
  suffixWords : ∀ i : Fin n, j ≤ i.val → m (p+i.val) = nums i

theorem mask_loop {n : ℕ} {w : Window} {m : Memory} (p : ℕ) (nums : Fin n → ℤ) (D : ℤ)
    (lo : 257 ≤ p) (room : p+n ≤ w.hi) (ptr : m 194 = p) (count : m 197 = n)
    (den : m 54 = D) (zero : m 149 = 0) (one : m 150 = 1)
    (data : ∀ i : Fin n, m (p+i.val) = nums i) (width : ∀ i, bits (nums i)+bits D ≤ (w.env 0).width) :
    ∃ u j, Steps w (.whilePos 197 maskCode) m u j ∧ j ≤ 15*n+3 ∧ SameOutside (maskCells p n) m u ∧
      ∀ i : Fin n, u (p+i.val) = bit (nums i) D := by
  have start : MaskState p nums D 0 m := ⟨by simpa using ptr,by simpa using count,den,zero,one,
    by intro i hi; omega,fun i _ => data i⟩
  have move (j : ℕ) (_ : j ≤ n) (u : Memory) (s : MaskState p nums D j u) :
      MaskState p nums D j (u.update ctl 1) := by
    have keep (r : ℕ) (ne : r ≠ 256) : (u.update ctl 1) r = u r := by simp [Finsupp.update_apply,show ctl=256 from rfl,ne]
    exact ⟨(keep _ (by decide)).trans s.ptr,(keep _ (by decide)).trans s.count,(keep _ (by decide)).trans s.den,
      (keep _ (by decide)).trans s.zero,(keep _ (by decide)).trans s.one,fun i h => (keep _ (by omega)).trans (s.prefixWords i h),
      fun i h => (keep _ (by omega)).trans (s.suffixWords i h)⟩
  have step (j : ℕ) (lt : j < n) (u : Memory) (s : MaskState p nums D j u) :
      Candidate.Path w (maskCells p n) maskCode u 12 (MaskState p nums D (j+1)) := by
    let i : Fin n := ⟨j,lt⟩
    obtain ⟨v,k,path,le,fr,ptr',count',out⟩ := mask_item (w := w) (p+j) (n-(j+1)) (nums i) D
      (by omega) (by omega) (by omega) s.ptr (by rw [s.count]; omega) (s.suffixWords i le_rfl) s.den s.zero s.one (width i)
    have keep (r : ℕ) (hi : 24 < r) (neq : r ≠ 194 ∧ r ≠ 197 ∧ r ≠ 256 ∧ r ≠ p+j) := fr r (by simp [maskCells]; omega)
    refine ⟨v,k,path,le,fr.mono ?_,⟨by simpa only [Nat.add_assoc] using ptr',count',
      (keep 54 (by decide) (by omega)).trans s.den,(keep 149 (by decide) (by omega)).trans s.zero,
      (keep 150 (by decide) (by omega)).trans s.one,?_,?_⟩⟩
    · intro q h; simp [maskCells] at h ⊢; omega
    · intro a ha; by_cases h : a.val = j
      · obtain rfl : a = i := Fin.ext h; exact out
      · exact (keep _ (by omega) (by omega)).trans (s.prefixWords a (by omega))
    · intro a ha; exact (keep _ (by omega) (by omega)).trans (s.suffixWords a (by omega))
  obtain ⟨u,j,run,paid,fr,out⟩ := Candidate.IntegerPreimage.counted (r := 197)
    (w := w) (by change 256 < _; omega) (show ctl ∈ maskCells p n by simp [maskCells,show ctl=256 from rfl])
    (show n ≤ w.hi by omega) (MaskState p nums D) (fun _ _ _ s => s.count) move step 0 (Nat.zero_le _) _ start
  exact ⟨u,j,run,by omega,fr,fun i => out.prefixWords i i.isLt⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
