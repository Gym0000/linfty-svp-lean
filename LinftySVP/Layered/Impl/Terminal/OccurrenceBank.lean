import LinftySVP.Layered.Impl.Terminal.OccurrenceTape
import LinftySVP.Layered.Impl.Terminal.CoordinateRow

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination

structure Bank (x : ScanPacket) (j : Fin x.a.n) (m : Memory) : Prop where
  constants : Label.Constants x.grid.ell m
  spill : m 244=x.s
  stride : m 129=((2*x.a.n : ℕ):ℤ)
  left : m 132=x.left.length
  right : m 133=x.rightBase
  prime : m 134=x.grid.gamma.p
  scale : m 135=Label.scale x.a j
  determinant : m 136=((Label.rawDet x.a j).natAbs : ℤ)
  inverse : m 137=Label.inverse x.a x.grid.gamma j

def bankRegs : Finset ℕ := {125,126,129,132,133,134,135,136,137,240,241,242,244}
theorem Bank.keep {x : ScanPacket} {j : Fin x.a.n} {m v : Memory} (h : Bank x j m) (same : ∀ i ∈ bankRegs, v i=m i) : Bank x j v :=
  ⟨⟨(same 125 (by decide)).trans h.constants.ellNum,(same 126 (by decide)).trans h.constants.ellDen,(same 240 (by decide)).trans h.constants.zero,
    (same 241 (by decide)).trans h.constants.one,(same 242 (by decide)).trans h.constants.two⟩,(same 244 (by decide)).trans h.spill,
    (same 129 (by decide)).trans h.stride,(same 132 (by decide)).trans h.left,(same 133 (by decide)).trans h.right,(same 134 (by decide)).trans h.prime,
    (same 135 (by decide)).trans h.scale,(same 136 (by decide)).trans h.determinant,(same 137 (by decide)).trans h.inverse⟩

structure Cursor (x : ScanPacket) (i : ℕ) (m : Memory) : Prop where
  id : m 130=i
  current : m 131=parked x i
  output : m 138=((x.areas.records+2*i : ℕ):ℤ)
  masks : m 139=((x.areas.masks+i : ℕ):ℤ)

structure Bounds (x : ScanPacket) : Prop where
  ell : 257 < Layout.ell x.w x.a.n
  ellEnd : Layout.ell x.w x.a.n+1 < x.w.hi
  center : 257 < Layout.center x.w x.a.n
  centerEnd : Layout.center x.w x.a.n+2*x.a.n ≤ x.w.hi
  start : x.s+44 ≤ x.areas.records
  records : x.areas.records+2*x.total ≤ x.areas.masks
  masks : x.areas.masks+x.total ≤ x.areas.cofactors
  cofactorEnd : x.areas.cofactors+x.a.n ≤ x.w.hi

theorem bounds (x : ScanPacket) (fit : x.Fits) : Bounds x := by
  have low := x.w.above
  have left : Layout.center x.w x.a.n+2*x.a.n=Packet.leftPtr x.w x.a.n := Layout.left_addr x.w x.a.n
  have lr : x.leftBase ≤ x.w.hi := (Nat.le_add_right ..).trans fit.rowsL
  change Packet.leftPtr x.w x.a.n+1 ≤ x.w.hi at lr
  have ell : 257 < Layout.ell x.w x.a.n := by unfold Layout.ell Layout.digits Layout.prime; omega
  have center : Layout.center x.w x.a.n=Layout.ell x.w x.a.n+4 := rfl
  obtain ⟨start,_,_,mat⟩ := buffer_bounds x.s x.a.n x.left.length x.right.length
  change x.areas.masks+x.total ≤ x.areas.matrices at mat
  have co : x.areas.matrices ≤ x.areas.cofactors := Nat.le_add_right ..
  have end_ : x.areas.cofactors+x.a.n=x.s+Machine.used x.a.n x.left.length x.right.length := Layout.areas_end ..
  have copy := fit.copy; have masks := fit.masks
  exact ⟨ell,by omega,by omega,by omega,start,by omega,mat.trans co,end_.symm ▸ fit.arena⟩

theorem binding_word {x : ScanPacket} {j : Fin x.a.n} (fit : x.Fits) (wide : stdWidth x.a ≤ x.w.width)
    (width : Widths x) (small : x.grid.gamma.u j < x.grid.gamma.p) {e : ℕ × ℤ} (he : e ∈ bindings x j) :
    bits e.2 ≤ (x.w.env 0).width := by
  have b := bounds x fit
  have cell := b.cofactorEnd; have order := b.masks; have source := b.records
  have wide_ : x.w.width ≤ (x.w.env 0).width := by simp [Window.env]; omega
  have room := (Label.row_room x.a (i := 0) (Nat.zero_le _)).trans (wide.trans wide_)
  have P : bits (x.grid.gamma.p : ℤ) ≤ payloadBits x.a := width.prime
  have Q := (Label.inverse_bits x.a x.grid.gamma j small).trans width.prime
  have sc := Label.scale_bits x.a j
  have det : bits (((Label.rawDet x.a j).natAbs : ℕ):ℤ) ≤ Label.coefficientBits x.a := by
    change (MatrixFill.signed x.a j none).natAbs.size ≤ _; exact Label.signed_bits x.a j none
  have addr (k : ℕ) (h : k ≤ x.w.hi) : bits (k : ℤ) ≤ (x.w.env 0).width := Merge.Rank.address_word x.w h
  have dim := fit.width; have lroom := fit.rowsL; have rroom := fit.rowsR; have eroom := b.ellEnd
  have len : x.left.length ≤ x.total := Nat.le_add_right ..
  simp only [bindings,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [Prod.snd]
  all_goals first | exact P.trans (by omega) | exact sc.trans (by omega) | exact Q.trans (by omega) | exact det.trans (by omega) |
    (apply addr; omega) | (rw [← Nat.cast_ofNat,← Nat.cast_mul]; exact addr _ dim)

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
