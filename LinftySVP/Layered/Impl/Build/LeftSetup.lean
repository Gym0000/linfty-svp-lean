import LinftySVP.Layered.Impl.Build.ParentPage

/-! Save the left result by occurrence and re-enter the same child page with the
parent's saved right offset. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Merge.Words

theorem SavedWords.preserve {x : Ctx} {m u p ws} (s : SavedWords x p ws m)
    (keep : ∀ a, p ≤ a → a < p+ws.length → u a = m a) : SavedWords x p ws u :=
  ⟨s.low,s.before,s.data.keep keep⟩

structure PageOrder (x : Ctx) (i : ℕ) : Prop where
  base : x.base ≤ x.slot i
  current : x.current i = x.slot i+32
  left : x.leftOffset i = x.current i+2*x.a.n
  right : x.rightOffset i = x.leftOffset i+2*x.a.n
  marker : x.marker i = x.rightOffset i+2*x.a.n
  wire : x.wire i = x.marker i+1
  tail : x.tail i = x.wire i+x.common.length
  lists : x.lists i = x.tail i+1
  room : x.tail i+2*x.a.n+1 < x.slot (i+1)

theorem page_order (x : Ctx) (i : ℕ) : PageOrder x i :=
  ⟨Nat.le_add_right ..,rfl,rfl,rfl,rfl,rfl,rfl,rfl,x.page_vectors i⟩

def turnOps : Ops := [.const 173 13,.add 173 164 173,.store 173 150,Controller.copy 172 179,
  Controller.copy 164 180,Controller.copy 158 181]

private theorem turn_path {w : Window} {m : Memory} (f next rhs k : ℕ)
    (zero : m 149 = 0) (one : m 150 = 1) (active : m 164 = f) (old : m 180 = next)
    (level : m 181 = k) (right : m 179 = rhs) (lo : 257 < f) (cap : f+13 < w.hi)
    (nr : next ≤ w.hi) (rr : rhs ≤ w.hi) (kr : k ≤ w.hi) :
    ∃ u, Steps w (block turnOps) m u 6 ∧ SameOutside ({173,172,164,158,f+13} : Finset ℕ) m u ∧
      u (f+13) = 1 ∧ u 172 = rhs ∧ u 164 = next ∧ u 158 = k := by
  let tr : List Instruction := [.lit 173 13,.add 173 164 173 f 13,.store 173 150 (f+13) 1,
    .add 172 179 149 rhs 0,.add 164 180 149 next 0,.add 158 181 149 k 0]
  have ok : PageTrace.check w {173,172,164,158,f+13} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,
      Instruction.value,PageTrace.initial,zero,one,active,old,level,right] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨path,fr,rec⟩ := PageTrace.run (by change 256 < _; omega) ok
  change PageTrace.Agrees (evalBlock turnOps m) (PageTrace.result tr (PageTrace.initial m)) at rec
  have side := rec.2 (f+13) (by omega)
  change (evalBlock turnOps m) (f+13) = (if f+13=f+13 then 1 else m (f+13)) at side
  exact ⟨evalBlock turnOps m,path,fr,by simpa only [ite_true] using side,rec.1 172,rec.1 164,rec.1 158⟩

theorem copy_bank_eq {m u : Memory} {p n : ℕ} (fr : SameOutside (Leaf.Copy.writes p n) m u)
    (lo : 257 < p) (r : ℕ) (lower : 24 < r) (upper : r < 256) : u r = m r := by
  apply fr; simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega

private theorem turn_keeps_array {a e : Memory} {f p : ℕ} {ws : List ℤ}
    (fr : SameOutside ({173,172,164,158,f+13} : Finset ℕ) a e) (words : Stored a p ws)
    (low : 257 ≤ p) (past : f+13 < p) : Stored e p ws := by
  apply words.keep
  intro j lo _
  exact fr j (by simp; omega)

private theorem switch_below {m a e : Memory} {f d k j : ℕ}
    (copy : SameOutside (Leaf.Copy.writes d k) m a)
    (set : SameOutside ({173,172,164,158,f+13} : Finset ℕ) a e)
    (low : 257 ≤ j) (hi : j < d) (ne : j ≠ f+13) : e j = m j :=
  (set j (by simp; omega)).trans (copy j (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega))

structure RightEntry (x : Ctx) (i k : ℕ) (m : Memory) : Prop where
  zero : m 149 = 0
  one : m 150 = 1
  base : m 151 = x.base
  width : m 154 = (2*x.a.n : ℕ)
  len : m 156 = x.common.length
  level : m 158 = k
  page : m 164 = x.slot (i+1)
  original : m 171 = (x.w.ptr+1 : ℕ)
  right : m 172 = x.rightOffset i

/-- The copy and phase store precede re-entry. Only the parent list and phase
change outside the temporary bank. -/
theorem left_switch {x : Ctx} {i k : ℕ} (ws : List ℤ) {m : Memory}
    (regs : ParentReady x i k 0 ws.length m) (back : Back x (0::ws) m) (bound : WordBound x.a ws)
    (size : x.lists i+ws.length ≤ x.slot (i+1)-1) (live : i+1 ≤ x.k.val) (small : k ≤ treeDepth x.a.n) :
    ∃ a e, Steps x.w (Moves.copyRegs 172 182 175) m a (8*ws.length+7) ∧ Steps x.w (block turnOps) a e 6 ∧
      SameOutside (areaWrites x i i) m e ∧ RightEntry x i k e ∧ e (x.slot i+13) = 1 ∧
      Stored e (x.lists i) ws ∧ ∀ p, x.w.ptr ≤ p → p < x.lists i → p ≠ x.slot i+13 → e p = m p := by
  obtain ⟨b,cur,l,r,ma,wi,ta,ls,room⟩ := page_order x i
  have above := x.w.above
  have low := x.base_low
  obtain ⟨a,move,fa,arr⟩ := copy_into_page (i := i) (dest := x.lists i) 182 (by decide) regs.zero regs.src
    regs.lists regs.count (by omega) size (by omega) back bound
  have ar := copy_bank_eq fa (show 257 < x.lists i by omega)
  have high := (x.slot_mono (show i+1 ≤ x.k.val+1 by omega)).trans x.child_ptr.ge
  have space := x.child_room
  obtain ⟨e,set,ft,side,src,pg,lv⟩ := turn_path (w := x.w) (x.slot i) (x.slot (i+1)) (x.rightOffset i) k
    ((ar 149 (by decide) (by decide)).trans regs.zero) ((ar 150 (by decide) (by decide)).trans regs.one)
    ((ar 164 (by decide) (by decide)).trans regs.active) ((ar 180 (by decide) (by decide)).trans regs.previous)
    ((ar 181 (by decide) (by decide)).trans regs.oldLevel) ((ar 179 (by decide) (by decide)).trans regs.right)
    (by omega) (by omega) (by omega) (by omega) (small.trans (depth_in_window x))
  have sreg (j : ℕ) (hr : j ∈ ({149,150,151,154,156,171} : Finset ℕ)) : e j = m j := by
    as_aux_lemma =>
      have h : j < 172 ∧ 24 < j ∧ j ≠ 164 ∧ j ≠ 158 := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr; omega
      exact (ft j (by simp; omega)).trans (ar j (by omega) (by omega))
  have bank : RightEntry x i k e := by
    as_aux_lemma =>
      exact ⟨(sreg 149 (by decide)).trans regs.zero,(sreg 150 (by decide)).trans regs.one,
        (sreg 151 (by decide)).trans regs.directory,(sreg 154 (by decide)).trans regs.width,
        (sreg 156 (by decide)).trans regs.len,lv,pg,(sreg 171 (by decide)).trans regs.prefixPtr,src⟩
  refine ⟨a,e,move,set,(fa.mono ?_).trans (ft.mono ?_),bank,side,turn_keeps_array ft arr (by omega) (by omega),?_⟩
  · as_aux_lemma =>
        intro j hj; simp only [Leaf.Copy.writes,Leaf.Copy.bankWrites,areaWrites,tempBank,Finset.mem_union,
        Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hj ⊢; omega
  · as_aux_lemma =>
        intro j hj; simp only [areaWrites,tempBank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_Ico] at hj ⊢; omega
  · as_aux_lemma =>
        intro j lo hi ne; exact switch_below fa ft (by omega) hi ne

end LinftySVP.Layered.Main.Impl.Build
