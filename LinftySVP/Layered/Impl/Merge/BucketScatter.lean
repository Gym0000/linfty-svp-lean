import LinftySVP.Layered.Impl.Merge.BucketForward

/-! Inclusive prefix ends followed by the reverse ID scatter. The output
offset is the start of each stable bucket. Identifiers are original right-list
positions even when inputs repeat or every key is equal. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Bucket
open Algorithm Structured Kit Model Search Moments BucketPlan

theorem ends_pass {w : Window} {m : Memory} {C M : ℕ} (key : Keys C M) (h : ℕ)
    (high : 256 < h) (room : h+C+C ≤ w.hi) (cap : M ≤ w.hi) (one : m 13 = 1)
    (src : m 112 = h) (dst : m 113 = (h+C : ℕ)) (sum : m 114 = 0) (count : m 111 = C)
    (hist : ∀ b, m (h+b.val) = (RuntimeBuild.countAt key M b : ℕ)) :
    ∃ z k, Steps w (Machine.countdown 111 (block sumOps)) m z k ∧ k ≤ 9*C+3 ∧
      SameOutside (touched (h+C) C) m z ∧
      ∀ b : Fin C, z (h+C+b.val) = (before key (b.val+1) : ℕ) := by
  let D := touched (h+C) C
  let I (k : ℕ) (u : Memory) := u 112 = (h+(C-k) : ℕ) ∧ u 113 = (h+C+(C-k) : ℕ) ∧
    u 114 = (before key (C-k) : ℕ) ∧ ∀ b < C-k, u (h+C+b) = (before key (b+1) : ℕ)
  have start : I C m := by simpa [I,before_zero] using And.intro src (And.intro dst sum)
  have it (k : ℕ) (hk : k < C) (u : Memory) (fr : SameOutside D m u) (st : I (k+1) u)
      (cnt : u 111 = (k+1 : ℕ)) : Iteration w (block sumOps) D u k 5 (I k) := by
    let b : Fin C := ⟨C-(k+1),by omega⟩
    have next : C-k = b.val+1 := by dsimp [b]; omega
    have oneU := (keep_reg fr (by omega) (by decide : 13 < 256) (by decide)).trans one
    have cell := (fr (h+b.val) (heap_fixed (by omega) (.inl (by omega)))).trans (hist b)
    have sumEq := before_succ key b
    have wbound := (before_bound key (b.val+1)).trans cap
    obtain ⟨run,frame,word,acc,sp,dp⟩ := sum_run (w := w) (h+b.val) (h+C+b.val) (before key b.val)
      (RuntimeBuild.countAt key M b) st.1 st.2.1 cell st.2.2.1 oneU (by omega) (by omega) (by omega) (sumEq ▸ wbound)
    let t := evalBlock sumOps u
    let pos := h+C+b.val
    have subset : ({112,113,114,115,pos} : Finset ℕ) ⊆ D := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨reg_in (by decide),reg_in (by decide),reg_in (by decide),reg_in (by decide),
        cell_in (by dsimp [pos]; omega) (by dsimp [pos]; omega)⟩
    refine ⟨t,5,run,le_rfl,frame.mono subset,(frame 111 (by simp; omega)).trans cnt,
      (frame 13 (by simp; omega)).trans oneU,?_⟩
    refine ⟨?_,?_,?_,?_⟩
    · rw [back_keep _ _ _ (by decide) (by decide),next]; simpa [Nat.add_assoc] using sp
    · rw [back_keep _ _ _ (by decide) (by decide),next]; simpa [Nat.add_assoc] using dp
    · rw [back_keep _ _ _ (by decide) (by decide),next,sumEq]; exact acc
    · intro j hj
      rw [back_keep _ _ _ (by omega) (by omega)]
      by_cases eq : j = b.val
      · subst j; simpa only [sumEq] using word
      · exact (frame _ (by simp; omega)).trans (st.2.2.2 j (by omega))
  obtain ⟨z,k,run,cost,frame,out⟩ := countdown (w := w) (block sumOps) D m C 5 I (by omega) (by omega)
    (counter_in ..) (control_in ..) start count it (by
      rintro u ⟨sp,dp,acc,data⟩
      refine ⟨by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using sp,
        by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using dp,
        by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using acc,?_⟩
      intro j lt
      simpa [show ctl = 256 from rfl,Finsupp.update_apply,show h+C+j ≠ 256 by omega] using data j lt)
  exact ⟨_,_,run,cost,frame,fun b => out.2.2.2 b.val (by simpa using b.isLt)⟩

abbrev placeBody := Machine.chain [.atom (.sub 113 113 41),Machine.key 113 false,block idOps]

private theorem retreat {w : Window} {m : Memory} (p stride : ℕ) (src : m 113 = (p+stride : ℕ))
    (delta : m 41 = stride) (bankRoom : 256 < w.hi) (room : p+stride ≤ w.hi) :
    Steps w (.atom (.sub 113 113 41)) m (m.update 113 p) 1 := by
  have wa : bits ((p : ℤ)+stride) ≤ (w.env 0).width := by simpa only [Nat.cast_add] using Rank.address_word w room
  have ws : addressBits stride ≤ _ := Rank.address_word w (show stride ≤ w.hi by omega)
  have run := Steps.atom (w := w) (m := m) (.sub (113 : Machine.Reg) 113 41)
    (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,src,delta,wa,ws]
      omega)
  simpa [Named.Op.lower,bank,Op.eval,src,delta] using run

theorem scatter_pass {w : Window} {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    (l : Layout w n Y.length) (m : Memory) (source : Source r Y l m)
    (cnt : m 111 = Y.length) (endPtr : m 113 = (l.rows+2*n*Y.length : ℕ))
    (ends : ∀ b : Fin (3^n), m (l.starts+b.val) = (before (keys r Y) (b.val+1) : ℕ))
    (B : ℕ) (sz : ∀ i j, Key.Size r (Y.value i j) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    let key := keys r Y
    ∃ z k, Steps w (Machine.countdown 111 placeBody) m z k ∧ k ≤ (26*n+18)*Y.length+3 ∧
      SameOutside (touched l.starts (3^n+Y.length)) m z ∧
      (∀ b : Fin (3^n), z (l.starts+b.val) = (before key b.val : ℕ)) ∧
      (∀ i, z (l.pool+position key i) = (i.val : ℕ)) := by
  let key := keys r Y
  let D := touched l.starts (3^n+Y.length)
  let I (k : ℕ) (u : Memory) := u 113 = (l.rows+2*n*k : ℕ) ∧
    (∀ b : Fin (3^n), u (l.starts+b.val) = (before key b.val+RuntimeBuild.countAt key k b : ℕ)) ∧
    ∀ i : Y.ID, k ≤ i.val → u (l.pool+position key i) = (i.val : ℕ)
  have hi := l.above
  have sep := l.apart
  have capPos : 0 < (3:ℕ)^n := by positivity
  have hiS : 256 < l.starts := by dsimp [Layout.starts]; omega
  have beforeS : l.hist ≤ l.starts := Nat.le_add_right ..
  have poolEq : l.pool = l.starts+3^n := rfl
  have room : l.pool+Y.length ≤ w.hi := l.room
  have start : I Y.length m := ⟨endPtr,fun b => (ends b).trans (congrArg Nat.cast (before_succ key b)),
    fun i h => False.elim (Nat.not_le_of_lt i.isLt h)⟩
  have it (k : ℕ) (hk : k < Y.length) (u : Memory) (fr : SameOutside D m u) (st : I (k+1) u)
      (count : u 111 = (k+1 : ℕ)) : Iteration w placeBody D u k (26*n+14) (I k) := by
    let i : Y.ID := ⟨k,hk⟩
    let b := key i
    let p := l.rows+2*n*k
    have stepEq : l.rows+2*n*(k+1) = p+2*n := by dsimp [p]; ring
    have endHi := Nat.mul_le_mul_left (2*n) hk
    have ptrBound : p+2*n ≤ l.hist := stepEq ▸ (Nat.add_le_add_left endHi l.rows).trans sep
    have src := source.transfer beforeS fr
    let a := u.update 113 (p : ℤ)
    have first := retreat (w := w) p (2*n) (stepEq ▸ st.1) src.stride (by omega) (by omega)
    have keep : SameOutside D u a := (SameOutside.refl D u).update (reg_in (by decide)) _
    have fa := src.transfer beforeS keep
    obtain ⟨v,j,kr,jc,kf,keyOut⟩ := Key.steps false 113 r (Y.value i) p B fa.constants (fa.pair i)
      (by simp [a]) fa.dim (by dsimp [p]; omega) (by omega) (by omega) (sz i) wide
    have fv : SameOutside D u v := keep.trans (kf.mono (key_subset ..))
    have sv := src.transfer beforeS fv
    have keyHeap (z : ℕ) (high : 256 < z) : v z = u z :=
      (key_keeps_heap kf high).trans (by simp [a,Finsupp.update_apply]; omega)
    have atK : RuntimeBuild.countAt key (k+1) b = RuntimeBuild.countAt key k b+1 := by
      simpa [b,i] using RuntimeBuild.countAt_succ key i b
    have cursor : v (l.starts+b.val) = (position key i+1 : ℕ) := by
      rw [keyHeap _ (by omega),st.2.1,atK]
      simp [position,b,i,Nat.add_assoc]
    have vc := (kf 111 (by decide)).trans (by simpa [a,Finsupp.update_apply] using count : a 111 = (k+1 : ℕ))
    have bl := b.isLt
    have index := position_lt key i
    obtain ⟨put,touch,head,value⟩ := place_run (w := w) l.starts b.val l.pool (position key i) k
      sv.starts keyOut cursor sv.pool vc sv.constants.one hiS (by omega) (by omega) (by omega)
    let t := evalBlock idOps v
    have subset : ({112,114,115,l.starts+b.val,l.pool+position key i} : Finset ℕ) ⊆ D := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨reg_in (by decide),reg_in (by decide),reg_in (by decide),cell_in (by omega) (by omega),
        cell_in (by omega) (by omega)⟩
    have pre (g : ℕ) (lo : g < 256) (clean : g ≠ 112 ∧ g ≠ 114 ∧ g ≠ 115) :
        t g = v g := touch g (by simp; omega)
    have untouched (z : ℕ) (high : 256 < z) (noHead : z ≠ l.starts+b.val)
        (noPool : z ≠ l.pool+position key i) : t z = u z :=
      (touch z (by simp; omega)).trans (keyHeap z high)
    refine ⟨t,_,first.seq (kr.seq (put.seq (Steps.skip w t))),by omega,fv.trans (touch.mono subset),
      (pre 111 (by decide) (by decide)).trans vc,(pre 13 (by decide) (by decide)).trans sv.constants.one,?_⟩
    refine ⟨(back_keep _ _ _ (by decide) (by decide)).trans
      ((pre 113 (by decide) (by decide)).trans ((kf 113 (by decide)).trans (by simp [a,p]))),?_,?_⟩
    · intro c
      rw [back_keep _ _ _ (by omega) (by omega)]
      by_cases eq : c = b
      · subst c; exact head
      · have ne : c.val ≠ b.val := fun e => eq (Fin.ext e)
        have cl := c.isLt
        have cc : RuntimeBuild.countAt key (k+1) c = RuntimeBuild.countAt key k c := by
          simpa [i,b,show key i ≠ c from Ne.symm eq] using RuntimeBuild.countAt_succ key i c
        exact (untouched _ (by omega) (by omega) (by omega)).trans (cc ▸ st.2.1 c)
    · intro s le
      rw [back_keep _ _ _ (by omega) (by omega)]
      by_cases eq : s = i
      · subst s; exact value
      · have dis : position key s ≠ position key i := fun h => eq (position_injective key h)
        have gt : k < s.val := by have ne : s.val ≠ k := fun h => eq (Fin.ext h); omega
        exact (untouched _ (by omega) (by omega) (by omega)).trans (st.2.2 s gt)
  obtain ⟨z,k,run,cost,frame,out⟩ := countdown (w := w) placeBody D m Y.length (26*n+14) I (by omega)
    (by omega) (counter_in ..) (control_in ..) start cnt it (by
    rintro u ⟨ptr,starts,placed⟩
    refine ⟨by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using ptr,?_,?_⟩
    · intro b; simpa [show ctl = 256 from rfl,Finsupp.update_apply,show l.starts+b.val ≠ 256 by omega] using starts b
    · intro i _; simpa [show ctl = 256 from rfl,Finsupp.update_apply,show l.pool+position key i ≠ 256 by omega]
        using placed i (Nat.zero_le _))
  exact ⟨_,_,run,cost,frame,fun b => by simpa [RuntimeBuild.countAt] using out.2.1 b,fun i => out.2.2 i (Nat.zero_le _)⟩

end LinftySVP.Layered.Main.Impl.Merge.Bucket
