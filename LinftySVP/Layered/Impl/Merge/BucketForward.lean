import LinftySVP.Layered.Impl.Merge.BucketSetup

/-! Zero the whole leaf-count layer, then scan the actual right occurrences
in increasing wire order. The previous histogram cell is read before every
increment. Duplicate vector values may increment the same word. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Bucket
open Algorithm Structured Kit Model Search Moments

abbrev incBody := Machine.chain [Machine.key 113 false,block incOps]

private theorem ctrl_high {m : Memory} {i : ℕ} (high : 256 < i) :
    (m.update ctl 1) i = m i := by simp [show ctl = 256 from rfl,Finsupp.update_apply,Nat.ne_of_gt high]

theorem key_keeps_heap {m z : Memory} (frame : SameOutside Key.keyWrites m z)
    {i : ℕ} (high : 256 < i) : z i = m i := frame i (by
  simp only [Key.keyWrites,Key.writes,Finset.mem_insert,Finset.mem_singleton,not_or,show ctl = 256 from rfl]
  omega)

theorem clear_pass {w : Window} {m : Memory} (h C : ℕ) (high : 256 < h) (room : h+C ≤ w.hi)
    (zero : m 12 = 0) (one : m 13 = 1) (base : m 110 = h) (ptr : m 112 = h) (count : m 111 = C) :
    ∃ z k, Steps w (Machine.countdown 111 (block clearOps)) m z k ∧ k ≤ 6*C+3 ∧
      SameOutside (touched h C) m z ∧ z 110 = h ∧ ∀ b < C, z (h+b) = 0 := by
  let I (k : ℕ) (u : Memory) := u 110 = h ∧ u 112 = (h+(C-k) : ℕ) ∧ ∀ b < C-k, u (h+b) = 0
  have it (k : ℕ) (hk : k < C) (u : Memory) (keep : SameOutside (touched h C) m u)
      (st : I (k+1) u) (num : u 111 = (k+1 : ℕ)) : Iteration w (block clearOps) (touched h C) u k 2 (I k) := by
    let i := C-(k+1)
    have advance : C-k = i+1 := by dsimp [i]; omega
    have oneU := (keep_reg keep high (by decide : 13 < 256) (by decide)).trans one
    obtain ⟨run,fr,cleared,next⟩ := clear_run (w := w) (h+i)
      ((keep_reg keep high (by decide : 12 < 256) (by decide)).trans zero) oneU st.2.1 (by omega) (by omega)
    let t := evalBlock clearOps u
    have subset : ({112,h+i} : Finset ℕ) ⊆ touched h C := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨reg_in (by decide),cell_in (by omega) (by omega)⟩
    refine ⟨_,2,run,le_rfl,fr.mono subset,(fr 111 (by simp; omega)).trans num,
      (fr 13 (by simp; omega)).trans oneU,?_⟩
    change I k (back t k)
    refine ⟨(back_keep _ _ _ (by decide) (by decide)).trans ((fr 110 (by simp; omega)).trans st.1),
      (back_keep _ _ _ (by decide) (by decide)).trans (by simpa only [advance,Nat.add_assoc] using next),?_⟩
    intro b hb
    rw [back_keep _ _ _ (by omega) (by omega)]
    by_cases eq : b = i
    · exact eq ▸ cleared
    · exact (fr _ (by simp; omega)).trans (st.2.2 b (by omega))
  obtain ⟨z,k,run,cost,frame,out⟩ := countdown (w := w) (block clearOps) _ m C 2 I (by omega) (by omega)
    (counter_in ..) (control_in ..) (by simpa [I] using And.intro base ptr) count it (by
      rintro u ⟨b,p,mem⟩
      refine ⟨by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using b,
        by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using p,?_⟩
      intro i hi; exact (ctrl_high (by omega)).trans (mem i hi))
  exact ⟨_,_,run,cost,frame,out.1,by simpa using out.2.2⟩

theorem histogram_pass {w : Window} {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    (l : Layout w n Y.length) (m : Memory) (source : Source r Y l m)
    (hist : m 110 = l.hist) (row : m 113 = l.rows) (cnt : m 111 = Y.length)
    (empty : ∀ b < 3^n, m (l.hist+b) = 0)
    (B : ℕ) (sz : ∀ i j, Key.Size r (Y.value i j) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    let key := BucketPlan.keys r Y
    ∃ z k, Steps w (Machine.countdown 111 incBody) m z k ∧ k ≤ (26*n+15)*Y.length+3 ∧
      SameOutside (touched l.hist (3^n)) m z ∧ z 110 = l.hist ∧
      ∀ b, z (l.hist+b.val) = (RuntimeBuild.countAt key Y.length b : ℕ) := by
  let key := BucketPlan.keys r Y
  let D := touched l.hist (3^n)
  let M := Y.length
  let I (k : ℕ) (u : Memory) := u 110 = l.hist ∧ u 113 = (l.rows+2*n*(M-k) : ℕ) ∧
    ∀ b, u (l.hist+b.val) = (RuntimeBuild.countAt key (M-k) b : ℕ)
  have high := l.above
  have sep := l.apart
  have room := l.room
  have cp : 0 < (3:ℕ)^n := by positivity
  have start : I M m := by
    refine ⟨hist,by simpa using row,?_⟩
    intro b; simpa [RuntimeBuild.countAt] using empty b.val b.isLt
  have it (k : ℕ) (hk : k < M) (u : Memory) (keep : SameOutside D m u) (st : I (k+1) u)
      (num : u 111 = (k+1 : ℕ)) : Iteration w incBody D u k (26*n+11) (I k) := by
    let i : Y.ID := ⟨M-(k+1),by change M-(k+1) < M; omega⟩
    let b := key i
    let p := l.rows+2*n*i.val
    have iEq : M-k = i.val+1 := by dsimp [i]; omega
    have cap := b.isLt
    have inside := Nat.mul_le_mul_left (2*n) i.isLt
    rw [Nat.mul_succ] at inside
    have pend : p+2*n ≤ w.hi := by dsimp [p]; omega
    have src := source.transfer le_rfl keep
    obtain ⟨v,j,kr,jc,kf,kb⟩ := Key.steps false 113 r (Y.value i) p B src.constants (src.pair i)
      st.2.1 src.dim (by dsimp [p]; omega) pend (by omega) (sz i) wide
    have srcV := src.transfer (p := l.hist) (k := 3^n) le_rfl (kf.mono (key_subset ..))
    have cell := (key_keeps_heap kf (show 256 < l.hist+b.val by omega)).trans (st.2.2 b)
    have countLe := RuntimeBuild.countAt_le key i.val b
    obtain ⟨a,af,added,next⟩ := increment_run l.hist b.val (RuntimeBuild.countAt key i.val b) p (2*n)
      ((kf 110 (by decide)).trans st.1) kb cell ((kf 113 (by decide)).trans st.2.1) srcV.stride srcV.constants.one
      (by omega) (by omega) (by have := i.isLt; dsimp [M] at *; omega) pend
    let t := evalBlock incOps v
    have subset : ({112,113,114,l.hist+b.val} : Finset ℕ) ⊆ D := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨reg_in (by decide),reg_in (by decide),reg_in (by decide),cell_in (by omega) (by omega)⟩
    have fixed (g : ℕ) (low : g < 110 ∨ g = 110 ∨ g = 111) (clean : g ∉ Key.keyWrites) :
        t g = u g := (af g (by simp; omega)).trans (kf g clean)
    have body := kr.seq (a.seq (Steps.skip w t))
    refine ⟨t,_,body,by omega,(kf.mono (key_subset ..)).trans (af.mono subset),
      (fixed 111 (by simp) (by decide)).trans num,(fixed 13 (by simp) (by decide)).trans src.constants.one,?_⟩
    refine ⟨(back_keep _ _ _ (by decide) (by decide)).trans ((fixed 110 (by simp) (by decide)).trans st.1),?_,?_⟩
    · rw [back_keep _ _ _ (by decide) (by decide),iEq,Nat.mul_succ]
      simpa [p,Nat.add_assoc] using next
    · intro c
      rw [back_keep _ _ _ (by omega) (by omega),iEq,RuntimeBuild.countAt_succ]
      by_cases eq : key i = c
      · subst c; simpa [b] using added
      · have ne : c.val ≠ b.val := fun h => eq ((Fin.ext h).symm)
        have old := (af (l.hist+c.val) (by simp; omega)).trans (key_keeps_heap kf (by omega))
        simpa [eq] using old.trans (st.2.2 c)
  obtain ⟨z,k,run,cost,fr,out⟩ := countdown (w := w) incBody D m M (26*n+11) I (by omega)
    (by change Y.length ≤ w.hi; omega) (counter_in ..) (control_in ..) start cnt it (by
    rintro u ⟨base,ptr,data⟩
    refine ⟨by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using base,
      by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using ptr,?_⟩
    intro b; exact (ctrl_high (by omega)).trans (data b))
  exact ⟨_,_,run,cost,fr,out.1,by simpa [M] using out.2.2⟩

end LinftySVP.Layered.Main.Impl.Merge.Bucket
