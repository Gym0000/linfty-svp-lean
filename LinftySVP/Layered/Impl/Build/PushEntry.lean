import LinftySVP.Layered.Impl.Build.PushKernel

/-! Suspend the freshly split parent and enter its left child. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Merge.Words

private def stepDown : Ops := [Controller.copy 172 178,.add 164 164 152,.sub 158 158 150]

private theorem advance {w : Window} {m : Memory} (f stride src k : ℕ)
    (active : m 164 = f) (step : m 152 = stride) (ptr : m 178 = src) (level : m 158 = k)
    (zero : m 149 = 0) (one : m 150 = 1) (fh : f+stride ≤ w.hi) (sh : src ≤ w.hi)
    (kh : k ≤ w.hi) (pos : 0 < k) (above : 256 < w.hi) :
    ∃ e, Steps w (block stepDown) m e 3 ∧ SameOutside ({172,164,158} : Finset ℕ) m e ∧
      e 172 = src ∧ e 164 = (f+stride : ℕ) ∧ e 158 = (k-1 : ℕ) := by
  let tr : List Instruction := [.add 172 178 149 src 0,.add 164 164 152 f stride,.sub 158 158 150 k 1]
  have ok : PageTrace.check w {172,164,158} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,Instruction.dest,
      Instruction.value,PageTrace.initial,active,step,ptr,level,zero,one] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨path,fr,out⟩ := PageTrace.run above ok
  exact ⟨_,path,fr,out.1 172,out.1 164,out.1 158⟩

theorem SplitPage.bank {x : Ctx} {σ v m u} (h : SplitPage x σ v m) (good : σ.Good x)
    (fr : SameOutside tempBank m u) : SplitPage x σ v u := by
  let i := σ.ctx.length
  have dep := good.depth
  have live : i ≤ x.k.val := by dsimp [i]; omega
  have above := x.w.above
  have sa : SameOutside (areaWrites x i i) m u := fr.mono (Finset.subset_union_left.trans Finset.subset_union_left)
  have keep (j : ℕ) (p : ℕ) (lo : x.slot j+8 ≤ p) : u p = m p := by
    have low := x.slot_low j
    exact fr p (by simp [tempBank]; omega)
  refine ⟨h.dir.keep live sa,h.parent.keepPage (by intro xs e; cases e) (fun p lo _ => keep _ p lo),?_⟩
  intro j hj
  obtain ⟨_,_,_,_,b⟩ := good.frames j hj
  exact (h.earlier j hj).keepPage (fun xs he => build_length _ _ _ _ _ (b xs he)) (fun p lo _ => keep _ p lo)

theorem enter_left {x : Ctx} {σ : Node x.a.n} {v : Vec x.a.n} {pre m : Memory}
    (good : σ.Good x) (top : σ.top = .fresh) (hv : Except.ok v ∈ (shift x.a.S x.d).value.support)
    (regs : Reloaded x σ.ctx.length σ.level pre) (rf : SameOutside (rightWrites x σ.ctx.length) pre m)
    (page : SplitPage x σ v m) (small : WordBound x.a (wordsV v)) :
    ∃ e u j, Steps x.w (block stepDown) m e 3 ∧ Steps x.w Controller.enterNode e u j ∧
      j ≤ 8*(x.common.length+4*x.a.n)+52 ∧ SameOutside (areaWrites x (σ.ctx.length+1) (σ.ctx.length+1)) m u ∧
      Landed x (ActiveFrame x) (afterOffset x σ (.ok v)) u := by
  let i := σ.ctx.length
  have ik := good.depth
  have pos := good.top
  rw [top] at pos
  change 0 < σ.level at pos
  have live : i+1 ≤ x.k.val := by dsimp [i]; omega
  have smallK : σ.level ≤ treeDepth x.a.n := by have := x.k.isLt; omega
  have next := (x.slot_mono (show i+1 ≤ x.k.val+1 by omega)).trans x.child_ptr.ge
  have room := x.child_room
  have above := x.w.above
  have low := x.base_low
  obtain ⟨b,cu,l,r,ma,wi,ta,ls,bound⟩ := page_order x i
  have hnext := x.slot_succ i
  have old (j : ℕ) (lo : 149 ≤ j) (hi : j < 185) := right_reg rf (r := j) lo hi
  obtain ⟨e,set,fe,src,active,level⟩ := advance (w := x.w) (x.slot i) x.stride (x.leftOffset i) σ.level
    ((old 164 (by decide) (by decide)).trans regs.active) ((old 152 (by decide) (by decide)).trans regs.stride)
    ((old 178 (by decide) (by decide)).trans regs.left) ((old 158 (by decide) (by decide)).trans regs.level)
    ((old 149 (by decide) (by decide)).trans regs.zero) ((old 150 (by decide) (by decide)).trans regs.one)
    (by omega) (by omega) (smallK.trans (depth_in_window x)) pos (ctl_lt x)
  have bk : SameOutside tempBank m e := fe.mono (by decide)
  have saved := page.bank good bk
  have args (j : ℕ) (lo : 149 ≤ j) (hi : j < 185) (ne : j ≠ 172 ∧ j ≠ 164 ∧ j ≠ 158) :
      e j = pre j := (fe j (by simp; omega)).trans (old j lo hi)
  obtain ⟨u,j,enter,hj,fu,data⟩ := enter_page (i := i+1) (k := σ.level-1) v live (by omega)
    ((args 149 (by decide) (by decide) (by decide)).trans regs.zero)
    ((args 150 (by decide) (by decide) (by decide)).trans regs.one)
    ((args 151 (by decide) (by decide) (by decide)).trans regs.directory)
    ((args 154 (by decide) (by decide) (by decide)).trans regs.width)
    ((args 156 (by decide) (by decide) (by decide)).trans regs.len) level
    (active.trans (congrArg (fun n : ℕ => (n : ℤ)) hnext.symm))
    ((args 171 (by decide) (by decide) (by decide)).trans regs.prefixPtr) src
    saved.parent.sampled.data saved.dir.payload (by omega) (by unfold Ctx.current; omega) small
  let child : Node x.a.n := ⟨σ.level-1,v,entryTop _ (σ.level-1),⟨σ.c,v,none⟩::σ.ctx⟩
  have gc : child.Good x := offset_good x σ good top v hv
  have ancestors (j : ℕ) (hj : j < child.ctx.length) :
      Ancestor x (child.ctx.length-1-j) (child.level+1+j) child.ctx[j] u := by
    cases j with
    | zero =>
      have valid : (⟨σ.c,v,none⟩ : Susp x.a.n).Good x σ.level :=
        ⟨σ.level-1,by omega,by simpa only [Nat.sub_add_cancel pos] using good.node,hv,by simp⟩
      have h := ancestor_before saved.parent valid (show i < i+1 by omega) fu
      change Ancestor x ((i+1)-1-0) (σ.level-1+1+0) ⟨σ.c,v,none⟩ u
      simpa only [Nat.add_one_sub_one,Nat.sub_zero,Nat.add_zero,Nat.sub_add_cancel pos] using h
    | succ j =>
      have oldIdx : j < σ.ctx.length := by change j+1 < σ.ctx.length+1 at hj; omega
      have h := ancestor_before (saved.earlier j oldIdx) (good.frames j oldIdx)
        (show σ.ctx.length-1-j < i+1 by dsimp [i]; omega) fu
      change Ancestor x ((i+1)-1-(j+1)) (σ.level-1+1+(j+1)) σ.ctx[j] u
      have addr : (i+1)-1-(j+1) = σ.ctx.length-1-j := by dsimp [i]; omega
      have lev : σ.level-1+1+(j+1) = σ.level+1+j := by omega
      rw [addr,lev]; exact h
  exact ⟨e,u,j,set,enter,hj,(bk.mono (Finset.subset_union_left.trans Finset.subset_union_left)).trans fu,
    (data.frame (saved.dir.keep live fu) gc ancestors),data.mark.guard⟩

end LinftySVP.Layered.Main.Impl.Build
