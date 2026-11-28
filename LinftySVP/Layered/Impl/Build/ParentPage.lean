import LinftySVP.Layered.Impl.Build.ActivePage

/-! Decode the parent's phase and locate the returned list, including its count. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Merge.Words
open private Controller.parentLayout from LinftySVP.Layered.Impl.Build.Controller

structure ParentReady (x : Ctx) (i k phase listLen : ℕ) (m : Memory) : Prop extends Reloaded x i k m where
  previous : m 180 = x.slot (i+1)
  oldLevel : m 181 = k
  side : m 169 = phase
  lists : m 182 = x.lists i
  count : m 175 = listLen
  src : m 172 = (x.child.ptr+2 : ℕ)

private def scan (f stride width common k phase child len : ℕ) : List Instruction :=
  let cur := f+32
  let l := cur+width
  let r := l+width
  let mark := r+width
  let tail := mark+1+common
  [.add 180 164 149 (f+stride) 0,.add 181 158 149 k 0,.sub 164 164 152 (f+stride) stride,
   .lit 160 32,.add 160 164 160 f 32,.add 178 160 154 cur width,.add 179 178 154 l width,
   .add 161 179 154 r width,.add 162 161 150 mark 1,.add 163 162 156 (mark+1) common,
   .lit 173 13,.add 173 164 173 f 13,.load 169 173 (f+13) phase,.add 182 163 150 tail 1,
   .load 175 159 child (len+1),.sub 175 175 150 (len+1) 1,.add 172 159 153 child 2]

private theorem scan_ok {m : Memory} {w : Window} {f stride width common k phase child len : ℕ}
    (cur : m 164 = (f+stride : ℕ)) (zero : m 149 = 0) (old : m 158 = k) (step : m 152 = stride)
    (sz : m 154 = width) (one : m 150 = 1) (two : m 153 = 2) (prefixLen : m 156 = common)
    (cp : m 159 = child) (mark : m (f+13) = phase) (hdr : m child = (len+1 : ℕ))
    (low : 257 ≤ f) (hi : f+32+3*width+1+common+1 ≤ child) (top : child+len+2 ≤ w.hi)
    (endPage : f+stride ≤ child) (khi : k ≤ w.hi) (ph : phase ≤ 1) :
    PageTrace.check w tempBank (scan f stride width common k phase child len) (PageTrace.initial m) := by
  simp (config := {decide := true}) [scan,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,
    Instruction.dest,Instruction.value,PageTrace.initial,tempBank,cur,zero,old,step,sz,one,two,prefixLen,cp,
    mark,hdr] <;> (repeat' apply And.intro) <;> omega

private theorem scan_result {u m : Memory} (f stride width common k phase child len : ℕ)
    (h : PageTrace.Agrees u (PageTrace.result (scan f stride width common k phase child len) (PageTrace.initial m))) :
    let cur := f+32
    let l := cur+width
    let r := l+width
    let mark := r+width
    u 160 = cur ∧ u 178 = l ∧ u 179 = r ∧ u 161 = mark ∧ u 162 = (mark+1 : ℕ) ∧
    u 163 = (mark+1+common : ℕ) ∧ u 164 = f ∧ u 180 = (f+stride : ℕ) ∧ u 181 = k ∧
    u 169 = phase ∧ u 182 = (mark+1+common+1 : ℕ) ∧ u 175 = len ∧ u 172 = (child+2 : ℕ) ∧
    u 149 = m 149 ∧ u 150 = m 150 ∧ u 153 = m 153 ∧ u 151 = m 151 ∧ u 152 = m 152 ∧
    u 159 = m 159 ∧ u 156 = m 156 ∧ u 177 = m 177 ∧ u 40 = m 40 ∧ u 154 = m 154 ∧
    u 171 = m 171 ∧ u 158 = m 158 := by
  have af : u 164 = (f+stride-stride : ℕ) := h.1 164
  exact ⟨h.1 160,h.1 178,h.1 179,h.1 161,h.1 162,h.1 163,by simpa only [Nat.add_sub_cancel_right] using af,
    h.1 180,h.1 181,h.1 169,h.1 182,h.1 175,h.1 172,h.1 149,h.1 150,h.1 153,h.1 151,h.1 152,
    h.1 159,h.1 156,h.1 177,h.1 40,h.1 154,h.1 171,h.1 158⟩

theorem parent_layout {x : Ctx} {m : Memory} {i k phase : ℕ} (ws : List ℤ)
    (regs : Reloaded x (i+1) k m) (live : i+1 ≤ x.k.val) (small : k ≤ treeDepth x.a.n)
    (phaseCell : m (x.slot i+13) = phase) (ph : phase ≤ 1) (back : Back x (0::ws) m) :
    let z := evalBlock Controller.parentLayout m
    Steps x.w (block Controller.parentLayout) m z 17 ∧ SameOutside tempBank m z ∧
      ParentReady x i k phase ws.length z := by
  have b := x.slot_low i
  have above := x.w.above
  have bc := (x.slot_mono (show i+1 ≤ x.k.val+1 by omega)).trans (x.child_ptr.ge)
  have next := bc
  rw [x.slot_succ] at next
  have tail := x.page_vectors i
  have room := back.room
  rw [x.child_top] at room
  simp only [List.length_cons] at room
  have total : x.slot i+32+3*(2*x.a.n)+1+x.common.length+1 ≤ x.child.ptr := by
    unfold Ctx.tail Ctx.wire Ctx.marker Ctx.rightOffset Ctx.leftOffset Ctx.current at tail; omega
  let tr := scan (x.slot i) x.stride (2*x.a.n) x.common.length k phase x.child.ptr ws.length
  have ok : PageTrace.check x.w tempBank tr (PageTrace.initial m) := scan_ok
    (by simpa only [x.slot_succ] using regs.active) regs.zero regs.level regs.stride regs.width regs.one
    regs.two regs.len regs.child phaseCell back.head (by omega) total (by omega) next
    (small.trans (depth_in_window x)) ph
  obtain ⟨path,fr,out⟩ := PageTrace.run (ctl_lt x) ok
  obtain ⟨cur,le,ri,ma,wi,ta,active,prev,lv,side,ls,len,src,z,o,t,b,s,c,n,td,di,wd,pr,kl⟩ :=
    scan_result _ _ _ _ _ _ _ _ out
  exact ⟨path,fr,⟨⟨⟨cur,le,ri,ma,wi,ta⟩,z.trans regs.zero,o.trans regs.one,t.trans regs.two,
    b.trans regs.directory,s.trans regs.stride,c.trans regs.child,n.trans regs.len,td.trans regs.depth,
    di.trans regs.dim,wd.trans regs.width,pr.trans regs.prefixPtr,kl.trans regs.level,active⟩,
    prev.trans (congrArg (fun n : ℕ => (n : ℤ)) (x.slot_succ i).symm),lv,side,ls,len,src⟩⟩

theorem Back.tailStored {x : Ctx} {m} {ws : List ℤ} (h : Back x (0::ws) m) :
    Stored m (x.child.ptr+2) ws := by
  intro j hj
  have e := h.word (j+1) (by simpa using hj)
  change m (x.child.ptr+1+(j+1)) = ws[j] at e
  rwa [show x.child.ptr+2+j = x.child.ptr+1+(j+1) by omega]

theorem copy_into_page {x : Ctx} {m : Memory} {i dest : ℕ} {ws : List ℤ} (dst : Reg)
    (dstReg : 24 < dst.val) (zero : m 149 = 0) (src : m 172 = (x.child.ptr+2 : ℕ))
    (ptr : m dst.val = dest) (cnt : m 175 = ws.length) (lo : x.slot i+8 ≤ dest)
    (hi : dest+ws.length ≤ x.slot (i+1)-1) (live : i ≤ x.k.val) (br : Back x (0::ws) m)
    (width : WordBound x.a ws) :
    ∃ u, Steps x.w (Moves.copyRegs 172 dst 175) m u (8*ws.length+7) ∧
      SameOutside (Leaf.Copy.writes dest ws.length) m u ∧ Stored u dest ws := by
  have above := x.w.above
  have low := x.slot_low i
  have c := x.child.above
  have bound := x.slot_mono (Nat.succ_le_succ live)
  change x.slot (i+1) ≤ x.slot (x.k.val+1) at bound
  rw [← x.child_ptr] at bound
  have top := br.room
  rw [x.child_top] at top
  simp only [List.length_cons] at top
  exact Moves.copy_path 172 dst 175 _ _ ws (by decide) dstReg (by decide) zero src ptr cnt
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) br.tailStored
    (fun z hz => (width z hz).trans ((payload_fits_word x.a).trans (x.fits.2.trans (by simp [Window.env]; omega))))

end LinftySVP.Layered.Main.Impl.Build
