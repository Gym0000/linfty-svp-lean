import LinftySVP.Layered.Impl.Build.PageTrace
import LinftySVP.Layered.Impl.Build.ReceiveExit

/-! Registers reloaded after a child has owned the entire register bank. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Merge.Words

abbrev tempBank : Finset ℕ := Finset.Ico 3 257

structure Reloaded (x : Ctx) (i k : ℕ) (m : Memory) : Prop extends PagePointers x i m where
  zero : m 149 = 0
  one : m 150 = 1
  two : m 153 = 2
  directory : m 151 = x.base
  stride : m 152 = x.stride
  child : m 159 = x.child.ptr
  len : m 156 = x.common.length
  depth : m 177 = treeDepth x.a.n
  dim : m 40 = x.a.n
  width : m 154 = (2*x.a.n : ℕ)
  prefixPtr : m 171 = (x.w.ptr+1 : ℕ)
  level : m 158 = k
  active : m 164 = x.slot i

private def reloadTrace (w : Window) (n b f stride child len depth dim k : ℕ) : List Instruction :=
  [.lit 149 0,.lit 150 1,.lit 153 2,.load 155 0 w.ptr n,.add 151 0 155 w.ptr n,
   .add 151 151 150 (w.ptr+n) 1,.load 164 151 b f,.add 173 151 150 b 1,
   .load 152 173 (b+1) stride,.add 173 173 150 (b+1) 1,.load 159 173 (b+2) child,
   .add 173 173 150 (b+2) 1,.load 156 173 (b+3) len,.add 173 173 150 (b+3) 1,
   .load 177 173 (b+4) depth,.add 173 173 150 (b+4) 1,.load 40 173 (b+5) dim,
   .mul 154 40 153 dim 2,.add 171 0 150 w.ptr 1,.lit 173 12,.add 173 164 173 f 12,
   .load 158 173 (f+12) k,.lit 160 32,.add 160 164 160 f 32,.add 178 160 154 (f+32) (dim*2),
   .add 179 178 154 (f+32+dim*2) (dim*2),.add 161 179 154 (f+32+dim*2+dim*2) (dim*2),
   .add 162 161 150 (f+32+dim*2+dim*2+dim*2) 1,
   .add 163 162 156 (f+32+dim*2+dim*2+dim*2+1) len]

private theorem reload_valid {w : Window} {m : Memory} (n b f stride child len depth dim k : ℕ)
    (be : w.ptr+n+1 = b) (base : m 0 = w.ptr) (head : m w.ptr = n) (active : m b = f)
    (str : m (b+1) = stride) (ch : m (b+2) = child) (pre : m (b+3) = len)
    (td : m (b+4) = depth) (dimension : m (b+5) = dim) (lev : m (f+12) = k)
    (bf : b ≤ f) (room : f+32+3*(dim*2)+1+len ≤ w.hi) (sr : stride ≤ w.hi)
    (cr : child ≤ w.hi) (dr : depth ≤ w.hi) (kr : k ≤ w.hi) :
    PageTrace.check w tempBank (reloadTrace w n b f stride child len depth dim k) (PageTrace.initial m) := by
  have above := w.above
  simp (config := {decide := true}) [reloadTrace,PageTrace.check,PageTrace.legal,PageTrace.advance,
    PageTrace.destReg,Instruction.dest,Instruction.value,PageTrace.initial,tempBank,base,head,active,str,ch,
    pre,td,dimension,lev,be] <;> (repeat' apply And.intro) <;> omega

theorem reload_path {x : Ctx} {σ : Node x.a.n} {m : Memory} (fr : Frame x σ m) :
    let z := evalBlock Controller.reload m
    Steps x.w (block Controller.reload) m z 29 ∧ SameOutside tempBank m z ∧ Reloaded x σ.ctx.length σ.level z := by
  let i := σ.ctx.length
  have dep := fr.valid.depth
  have live : i ≤ x.k.val := by dsimp [i]; omega
  have vec := x.vector_room live
  have cap := x.child_room
  have td := depth_in_window x
  have kmax := x.k.isLt
  have headroom : x.slot i+32+3*(x.a.n*2)+1+x.common.length ≤ x.w.hi := by
    unfold Ctx.tail Ctx.wire Ctx.marker Ctx.rightOffset Ctx.leftOffset Ctx.current at vec
    omega
  let tr := reloadTrace x.w x.payload.length x.base (x.slot i) x.stride x.child.ptr x.common.length
    (treeDepth x.a.n) x.a.n σ.level
  have ok : PageTrace.check x.w tempBank tr (PageTrace.initial m) := reload_valid _ _ _ _ _ _ _ _ _ rfl fr.call.base
    fr.call.head fr.call.active fr.stride fr.call.child fr.prefixLength fr.depth fr.dim fr.level
    (Nat.le_add_right ..) headroom (by omega) (by omega) td (by omega)
  obtain ⟨path,fr,record⟩ := PageTrace.run (ctl_lt x) ok
  refine ⟨path,fr,?_⟩
  constructor
  · constructor
    · exact record.1 160
    · change _ = ((x.slot i+32+2*x.a.n : ℕ) : ℤ)
      rw [Nat.mul_comm 2]; exact record.1 178
    · change _ = ((x.slot i+32+2*x.a.n+2*x.a.n : ℕ) : ℤ)
      rw [Nat.mul_comm 2]; exact record.1 179
    · change _ = ((x.slot i+32+2*x.a.n+2*x.a.n+2*x.a.n : ℕ) : ℤ)
      rw [Nat.mul_comm 2]; exact record.1 161
    · change _ = ((x.slot i+32+2*x.a.n+2*x.a.n+2*x.a.n+1 : ℕ) : ℤ)
      rw [Nat.mul_comm 2]; exact record.1 162
    · change _ = ((x.slot i+32+2*x.a.n+2*x.a.n+2*x.a.n+1+x.common.length : ℕ) : ℤ)
      rw [Nat.mul_comm 2]; exact record.1 163
  all_goals first | exact record.1 149 | exact record.1 150 | exact record.1 153 | exact record.1 151 |
    exact record.1 152 | exact record.1 159 | exact record.1 156 | exact record.1 177 | exact record.1 40 |
    (rw [Nat.mul_comm 2]; exact record.1 154) | exact record.1 171 | exact record.1 158 | exact record.1 164

theorem Frame.bank {x : Ctx} {σ : Node x.a.n} {m u} (h : Frame x σ m)
    (fr : SameOutside tempBank m u) : Frame x σ u :=
  h.keep (fun i lo _ => fr i (by have := x.w.above; simp [tempBank]; omega))
    (fr 0 (by decide)) (fr 1 (by decide)) (fr 2 (by decide))

theorem Back.bank {x : Ctx} {xs m u} (h : Back x xs m) (fr : SameOutside tempBank m u) : Back x xs u := by
  have above := x.child.above
  have keep (i : ℕ) (hi : 257 ≤ i) := fr i (by simp [tempBank]; omega)
  exact ⟨(fr 0 (by decide)).trans h.base,(fr 1 (by decide)).trans h.brkReg,(fr 2 (by decide)).trans h.top,
    (keep 257 le_rfl).trans h.brk,h.room,(keep _ (by omega)).trans h.head,
    fun i hi => (keep _ (by omega)).trans (h.word i hi)⟩

end LinftySVP.Layered.Main.Impl.Build
