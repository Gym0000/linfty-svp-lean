import LinftySVP.Layered.Impl.Terminal.Update

/-! Committing the untagged C2 reply to the caller's incumbent buffer. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Update
open Algorithm Structured Model Kit

private def doneWrites : Finset ℕ := {3,8,16,18,25}

private theorem done_path {w : Window} {m : Memory} {dst n : ℕ}
    (dr : m 22 = (dst : ℤ)) (nr : m 23 = (n : ℤ)) (room : dst+n < w.hi) (high : 257 < dst) :
    let u := evalBlock doneOps m
    Steps w (block doneOps) m u 5 ∧ SameOutside doneWrites m u ∧
      u 16 = dst ∧ u 18 = n ∧ u 25 = 0 ∧ u 3 = 1 := by
  have dw : addressBits dst ≤ (w.env 0).width := Leaf.address_word (w := w) (by omega)
  have nw : addressBits n ≤ (w.env 0).width := Leaf.address_word (w := w) (by omega)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Leaf.address_word (w := w) (show 1 ≤ w.hi by omega)
  have safe : safeBlock w doneOps m := by
    simp [doneOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      Finsupp.update_apply,memoryAddresses,operands,dr,nr,dw,nw,one,show bits (0 : ℤ) = 0 by rfl]
    omega
  have touch : writesIn doneWrites doneOps m := by
    simp [doneOps,doneWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_,?_,?_⟩ <;>
    simp [doneOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dr,nr]

def receiveWrites (dst n : ℕ) := reloadWrites ∪ Leaf.Copy.writes dst n ∪ doneWrites

theorem receive_path {w c : Window} {m : Memory} {len dst : ℕ} {xs : List ℤ}
    (base : m 0 = w.ptr) (br : m 1 = 257) (head : m w.ptr = (len : ℤ))
    (child : m (w.ptr+len+1) = c.ptr) (inc : m (w.ptr+len+2) = (dst : ℤ))
    (count : m (w.ptr+len+3) = (xs.length : ℤ)) (low : w.ptr+len+3 < dst)
    (gap : dst+xs.length ≤ c.ptr-1) (room : c.ptr+1+xs.length ≤ w.hi)
    (data : Packet.Stored m (c.ptr+1) xs) (width : ∀ v ∈ xs, bits v ≤ (w.env 0).width) :
    ∃ t, Steps w receiveReportUpdate m t (8*xs.length+23) ∧ SameOutside (receiveWrites dst xs.length) m t ∧
      Packet.Stored t dst xs ∧ t 16 = dst ∧ t 18 = xs.length ∧ t 25 = 0 ∧ t 3 = 1 ∧
      t 257 = ((w.ptr+len+1 : ℕ) : ℤ) := by
  have above := w.above
  obtain ⟨init,rf,cur,dr,nr,brk⟩ := reload_path base br head child inc count low gap room
  have stored : Leaf.Copy.Stored (evalBlock reload m) (c.ptr+1) xs := by
    intro i hi
    apply Eq.trans (rf _ (by simp [reloadWrites]; omega))
    exact data i hi
  obtain ⟨u,copy,cf,out⟩ := Leaf.Copy.path (w := w) (by omega) (by omega) room (by omega)
    (Or.inl (by omega)) cur stored width
  have keep (i : ℕ) (out : i ∉ Leaf.Copy.bankWrites) (before : i < dst) :=
    cf _ (Leaf.Copy.reg_outside out before)
  obtain ⟨finish,ff,src,cnt,tag,go⟩ := done_path (w := w)
    ((keep 22 (by decide) (by omega)).trans dr) ((keep 23 (by decide) (by omega)).trans nr)
    (by omega) (by omega)
  have countEq : 14+((8*xs.length+4)+5) = 8*xs.length+23 := by omega
  refine ⟨_,countEq ▸ init.seq (copy.seq finish),
    ((rf.mono Finset.subset_union_left).trans (cf.mono Finset.subset_union_right)).mono Finset.subset_union_left
      |>.trans (ff.mono Finset.subset_union_right),
    fun i hi => (ff _ (by simp [doneWrites]; omega)).trans (out i hi),src,cnt,tag,go,?_⟩
  exact (ff 257 (by decide)).trans ((keep 257 (by decide) (by omega)).trans brk)

end LinftySVP.Layered.Main.Impl.Terminal.Update
