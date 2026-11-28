import LinftySVP.Layered.Impl.Build.LeftSetup
import LinftySVP.Layered.Impl.Build.Denominators

/-! Copy the successful child result before using its window for the integer system. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Merge.Words

def sampleWrites (x : Ctx) (i : ℕ) := insert 172 (Leaf.Copy.writes (x.leftOffset i) (2*x.a.n))

theorem Reloaded.keep {x : Ctx} {i k m u} (h : Reloaded x i k m)
    (eqn : ∀ j, (j = 40 ∨ 149 ≤ j ∧ j ≤ 179) ∧ j ≠ 172 → u j = m j) : Reloaded x i k u :=
  ⟨⟨(eqn 160 (by omega)).trans h.toPagePointers.current,(eqn 178 (by omega)).trans h.left,
    (eqn 179 (by omega)).trans h.right,(eqn 161 (by omega)).trans h.marker,(eqn 162 (by omega)).trans h.wire,
    (eqn 163 (by omega)).trans h.tail⟩,(eqn 149 (by omega)).trans h.zero,(eqn 150 (by omega)).trans h.one,
    (eqn 153 (by omega)).trans h.two,(eqn 151 (by omega)).trans h.directory,(eqn 152 (by omega)).trans h.stride,
    (eqn 159 (by omega)).trans h.child,(eqn 156 (by omega)).trans h.len,(eqn 177 (by omega)).trans h.depth,
    (eqn 40 (by omega)).trans h.dim,(eqn 154 (by omega)).trans h.width,(eqn 171 (by omega)).trans h.prefixPtr,
    (eqn 158 (by omega)).trans h.level,(eqn 164 (by omega)).trans h.active⟩

private theorem copy_start {w : Window} {m : Memory} {p : ℕ} (ptr : m 159 = p) (two : m 153 = 2)
    (low : 257 ≤ p) (room : p+2 ≤ w.hi) :
    ∃ u, Steps w (block [.add 172 159 153]) m u 1 ∧ SameOutside ({172} : Finset ℕ) m u ∧ u 172 = (p+2 : ℕ) := by
  let tr : List Instruction := [.add 172 159 153 p 2]
  have ok : PageTrace.check w {172} tr (PageTrace.initial m) := by
    simp [tr,PageTrace.check,PageTrace.legal,Instruction.dest,PageTrace.initial,ptr,two]; omega
  obtain ⟨path,fr,out⟩ := PageTrace.run (by change 256 < _; omega) ok
  exact ⟨_,path,fr,out.1 172⟩

theorem sample_keeps {m u : Memory} {p n a : ℕ} (h : SameOutside (insert 172 (Leaf.Copy.writes p n)) m u)
    (bank : 257 ≤ a) (apart : a < p ∨ p+n ≤ a) : u a = m a :=
  h a (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)

theorem save_sample {x : Ctx} {i k : ℕ} {m : Memory} (v : Vec x.a.n)
    (regs : Reloaded x i k m) (live : i ≤ x.k.val) (br : Back x (0::wordsV v) m)
    (small : WordBound x.a (wordsV v)) :
    ∃ a u, Steps x.w (block [.add 172 159 153]) m a 1 ∧
      Steps x.w (Moves.copyRegs 172 178 154) a u (8*(wordsV v).length+7) ∧
      SameOutside (sampleWrites x i) m u ∧ Reloaded x i k u ∧ Stored u (x.leftOffset i) (wordsV v) := by
  have order := x.port_order i
  have size := x.vector_room live
  have high := x.child_room
  have above := x.w.above
  have ca := x.child.above
  have endChild := br.room
  rw [x.child_top] at endChild
  simp only [List.length_cons] at endChild
  have len := vector_length v
  obtain ⟨base,cur,lf,rt,ma,wi,ta,ls,cap⟩ := page_order x i
  obtain ⟨a,pointer,fa,src⟩ := copy_start (w := x.w) regs.child regs.two (by omega) (by omega)
  have ba : SameOutside tempBank m a := fa.mono (by decide)
  have keep (j : ℕ) (ne : j ≠ 172) := fa j (by simpa using ne)
  obtain ⟨u,move,fu,arr⟩  := Moves.copy_path (w := x.w) 172 178 154 (x.child.ptr+2) (x.leftOffset i) (wordsV v)
    (by decide) (by decide) (by decide) ((keep 149 (by decide)).trans regs.zero) src
    ((keep 178 (by decide)).trans regs.left) (len ▸ (keep 154 (by decide)).trans regs.width)
    (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)) (br.bank ba).tailStored
    (fun z hz => (small z hz).trans ((payload_fits_word x.a).trans (x.fits.2.trans (by simp [Window.env]; omega))))
  have same : SameOutside (sampleWrites x i) m u :=
    (fa.mono (by intro j hj; simp at hj; simp [sampleWrites,hj])).trans (fu.mono (by rw [len]; exact Finset.subset_insert ..))
  have reg (j : ℕ) (h : 24 < j) (h' : j < 256) (ne : j ≠ 172) : u j = m j :=
    (copy_bank_eq fu (by omega) j h h').trans (keep j ne)
  exact ⟨a,u,pointer,move,same,regs.keep (fun j h => reg j (by omega) (by omega) h.2),arr⟩

end LinftySVP.Layered.Main.Impl.Build
