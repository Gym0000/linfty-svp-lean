import LinftySVP.Layered.Enumeration.Impl.Amplify.UpdatePrepare

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Merge
open Main.Impl.Calls (owned_domain)

set_option linter.unusedSimpArgs false

def updateReturnText := block receiveUpdate

private def restoreOps : Ops := receiveUpdate ++ [.const 13 1,.sub 4 4 13]
private def restoreFrame : Finset ℕ := {4,13,21,22,257}

private theorem restore_path {W w : Window} {m : Memory} {xs : List ℤ} {left : ℕ}
    (base : m 0 = w.ptr) (br : m 1 = 257) (head : m w.ptr = xs.length)
    (spill : m (w.ptr+xs.length+1) = (left+1 : ℕ))
    (room : w.ptr+xs.length+1 < W.hi) (width : bits ((left+1 : ℕ) : ℤ) ≤ (W.env 0).width) :
    let u := evalBlock restoreOps m
    safeBlock W restoreOps m ∧ SameOutside restoreFrame m u ∧
      u 257 = (w.ptr+xs.length+1 : ℕ) ∧ u 4 = left := by
  let b := w.ptr
  let len := xs.length
  let g := b+len+1
  have bLo : 257 < b := w.above
  have gLo : 257 < g := by dsimp [g]; omega
  have hi : g < W.hi := room
  have len' : m b = len := head
  have gap : m g = (left+1 : ℕ) := spill
  have nb : b ≠ 13 := by omega
  have ng (i : ℕ) (h : i ≤ 257) : g ≠ i := by omega
  have bW : addressBits b ≤ (W.env 0).width := addr_word (by dsimp [g] at hi; omega : b ≤ W.hi)
  have lW : addressBits len ≤ (W.env 0).width := addr_word (by dsimp [g] at hi; omega : len ≤ W.hi)
  have sW : addressBits (b+len) ≤ (W.env 0).width := addr_word (by dsimp [g] at hi; omega : b+len ≤ W.hi)
  have gW : addressBits g ≤ (W.env 0).width := addr_word hi.le
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := addr_word (by omega : 1 ≤ W.hi)
  have cast1 : (b : ℤ)+len = (b+len : ℕ) := by omega
  have cast2 : ((b+len : ℕ) : ℤ)+1 = g := by exact (Nat.cast_add (b+len) 1).symm
  have bW' : bits (b : ℤ) ≤ (W.env 0).width := bW
  have lW' : bits (len : ℤ) ≤ (W.env 0).width := lW
  have sW' : bits ((b+len : ℕ) : ℤ) ≤ (W.env 0).width := sW
  have gW' : bits (g : ℤ) ≤ (W.env 0).width := gW
  let trace : List Signed.Line :=
    [.lit 13 1,.load 21 0 b len,.add 22 0 21 b len,.add 22 22 13 (b+len : ℕ) 1,
      .load 4 22 g (left+1 : ℕ),.store 1 22 257 g,.lit 13 1,.sub 4 4 13 (left+1 : ℕ) 1]
  have good : Signed.valid W restoreFrame trace m := by
    simp only [trace,restoreFrame,Signed.valid,Signed.Line.allowed,Signed.Line.dest,
      Signed.Line.put,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_true,ite_false,
      Finset.mem_insert,Finset.mem_singleton,base,len',br,gap,nb,ng 13 (by decide),
      ng 21 (by decide),ng 22 (by decide),cast1,cast2,bW,lW,sW,gW,bW',lW',sW',gW',w1,width]
    simp only [hi,eq_self,or_true,true_or,true_and,and_true]
    (repeat' apply And.intro) <;> omega
  obtain ⟨safe,f,eval⟩ := Signed.trace (by dsimp [g] at hi; omega : 256 < W.hi) good
  change evalBlock restoreOps m = _ at eval
  refine ⟨safe,evalBlock_frame f,?_⟩
  rw [eval]
  simp [trace,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
    Finsupp.update_apply,Layered.Refines.Arithmetic.eval,g,b,len]

private theorem block_append_steps {W : Window} (ops rest : Ops) {m : Memory}
    (safe : safeBlock W (ops++rest) m) :
    Steps W (.seq (block ops) (block rest)) m (evalBlock (ops++rest) m) (ops++rest).length := by
  have split : safeBlock W ops m ∧ safeBlock W rest (evalBlock ops m) := by
    induction ops generalizing m with
    | nil => exact ⟨trivial,safe⟩
    | cons op ops ih =>
      obtain ⟨hs,ht⟩ := ih safe.2.2
      exact ⟨⟨safe.1,safe.2.1,hs⟩,ht⟩
  rw [Signed.eval_append,List.length_append]
  exact (Steps.block _ split.1).seq (Steps.block _ split.2)

theorem receive_update {p : Prices} {a : Input} {w : Window}
    {F : HProp} {left : ℕ} {j : Journal a.n} {m : Memory} {out : MinSet a.B}
    (lim : w.hi ≤ (rootWindow a).hi) (ln : left+1 ≤ a.n + 1)
    (sz : sized w a (treeDepth a.n+26) (payload p a))
    (len : j.rows.length ≤ collectionLimit a (left+1)+basicCredit a) (active : j.active = out.S)
    (ret : Returned p a w (payload p a) [((left+1 : ℕ) : ℤ)] (journalRep p a j) F m) :
    ∃ u, Steps (p.window a) (.seq updateReturnText amplifyCode.next) m u 8 ∧
      LoopState p a w F left out u := by
  let xs := payload p a
  let W := p.window a
  let g := w.ptr+xs.length+1
  have above := w.above
  have hsize := sz.1
  have gFits : g ≤ w.hi := (Nat.le_add_right ..).trans hsize
  have room : g < W.hi := by
    have more := Nat.mul_pos (show 0 < treeDepth a.n+26 by omega) (Main.Impl.Amplify.page_pos a)
    have zz : g+(treeDepth a.n+26)*page a.n a.S ≤ w.hi := hsize
    have ww : w.hi ≤ W.hi := lim.trans (Image.windowBounds p a).1
    omega
  have head : m w.ptr = xs.length := Main.Impl.Terminal.Packet.head ret.parentData
  have spill : m g = (left+1 : ℕ) := Main.Impl.Terminal.Packet.head ret.spillData
  obtain ⟨safe,fr,br,next⟩ := restore_path (W := W) ret.base ret.brkReg head spill room
    (counter_width (p := p) (a := a) ln)
  let u := evalBlock restoreOps m
  have keep (i : ℕ) (hi : 257 < i) := fr i (by simp only [restoreFrame,Finset.mem_insert,Finset.mem_singleton]; omega)
  have pk : PacketData w xs u :=
    ⟨(fr 0 (by decide)).trans ret.base,(fr 1 (by decide)).trans ret.brkReg,(fr 2 (by decide)).trans ret.top,
      br,gFits,(keep w.ptr above).trans head,
      fun i hi => (keep _ (by omega)).trans (stored_tail ret.parentData i hi)⟩
  have f : SameOutside (footprint w) m u := fr.mono <|
    (by decide : restoreFrame ⊆ Finset.range 258).trans (regs_subset w)
  have whole := replaceSlice ret.owned (fun _ => owned_domain) f
    (show localPre w a (treeDepth a.n+26) xs (Heap.slice (footprint w) u) from ⟨sz,pk.packet⟩)
  have eq : collectionLimit a (left+1)+basicCredit a = collectionLimit a left := by
    have sub : a.n + 1 - left = (a.n + 1 - (left+1))+1 := by omega
    unfold collectionLimit
    rw [sub,Nat.add_mul,one_mul,Nat.add_assoc]
  have out' := holds_mono (sep_mono entails_refl (sep_mono
    (fun _ h => ⟨j,eq ▸ len,active,h⟩ :
      journalRep p a j ⊢ₕ collection p a (collectionLimit a left) out.S) entails_refl)) whole
  rw [← sep_assoc] at out'
  exact ⟨u,block_append_steps _ _ safe,⟨out',next⟩⟩

end LinftySVP.Layered.Enumeration.Impl.Amplify
