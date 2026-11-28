import LinftySVP.Layered.Impl.Terminal.PriceSlots

/-! The complete scalar computation in the first query. Its only heap writes
are the four parked price and address cells beyond the immutable parent input. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit
set_option maxHeartbeats 650000

def bankWrites : Finset ℕ := inputWrites ∪ feeWrites ∪ pageWrites ∪ {7,42,82,212,245,ctl}
def changed (s : ℕ) : Finset ℕ := bankWrites ∪ {s,s+3,s+8,s+9}

theorem prices_text : Machine.prices = Machine.seqs (priceInputs ++ feeParts ++ pageParts ++ storeParts) := rfl

structure Restored (base : ℕ) (m : Memory) : Prop where
  zero : m 240=0
  one : m 241=1
  two : m 242=2
  three : m 243=3
  spill : m 244=base

structure Prices (a : Input) (s : ℕ) (m : Memory) : Prop where
  constants : Restored s m
  fields : PriceCells a s m
  dim : m 40=a.n
  pitch : m 42=((2^a.n : ℕ) : ℤ)
  budget : m 44=(Wcap a.n a.S : ℤ)
  fee : m 45=(overhead a.n a.S : ℤ)

theorem input_preserved {w packet m u} (p : PacketData w packet m)
    (same : SameOutside (changed (w.ptr+packet.length+1)) m u) : PacketData w packet u := by
  let s := w.ptr+packet.length+1
  have high := w.above
  have low (i : ℕ) (notBank : i ∉ bankWrites) (below : i < s) : u i=m i :=
    same i (by change i ∉ bankWrites ∪ {s,s+3,s+8,s+9}; simp [notBank]; omega)
  have bank : bankWrites ⊆ Finset.Icc 3 256 := by decide
  have hi (i : ℕ) (above : 256 < i) : i ∉ bankWrites := fun h => by have v := Finset.mem_Icc.mp (bank h); omega
  refine ⟨(low 0 (by decide) (by dsimp [s]; omega)).trans p.base,
    (low 1 (by decide) (by dsimp [s]; omega)).trans p.brkReg,
    (low 2 (by decide) (by dsimp [s]; omega)).trans p.top,
    (low 257 (by decide) (by dsimp [s]; omega)).trans p.brk,p.room,
    (low w.ptr (hi _ (by omega)) (by dsimp [s]; omega)).trans p.head,?_⟩
  exact fun i h => (low _ (hi _ (by omega)) (by dsimp [s]; omega)).trans (p.word i h)

theorem prices_path {a : Input} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (dim : m 40=a.n) (base : Restored (w.ptr+(Request.terminal (a := a) d z xs ys b).payload.length+1) m) :
    let s := w.ptr+(Request.terminal (a := a) d z xs ys b).payload.length+1
    ∃ u k, Steps w Machine.prices m u k ∧ k ≤ 34*a.S+7*computedDepth a.n+5*h a.n+10*a.n+201 ∧
      SameOutside (changed s) m u ∧ PacketData w (Request.terminal (a := a) d z xs ys b).payload u ∧ Prices a s u := by
  intro s
  have high := w.above
  have sh : 257 < s := by dsimp [s]; omega
  have room : s+page a.n a.S ≤ w.hi := by have := sz.1; dsimp [s]; omega
  have reg : 256 < w.hi := by omega
  have page := show page a.n a.S ≤ w.hi by omega
  have slots : s+9 < w.hi := by
    have := Machine.workspace_room a (l := 0) (r := 0) (Nat.zero_le _) (Nat.zero_le _)
    simp [Machine.used,Machine.fixedSlots] at this
    omega
  obtain ⟨u,i,A,ib,fa,input⟩ := inputs_path data sz dim
  obtain ⟨v,j,B,jb,fb,bal,fee⟩ := fee_path a input ((fa 241 (by decide)).trans base.one) reg page
  have before := fa.union_trans fb
  obtain ⟨t,k,C,kb,fc,first,second⟩ := page_path ((fb 40 (by decide)).trans input.dim)
    ((fb 80 (by decide)).trans input.size) ((before 242 (by decide)).trans base.two)
    ((fb 12 (by decide)).trans input.zero) page reg
  have combined := before.union_trans fc
  obtain ⟨out,D,fd,cells,cap⟩ := store_path a ((combined 40 (by decide)).trans dim)
    ((fc 12 (by decide)).trans ((fb 12 (by decide)).trans input.zero))
    ((fc 13 (by decide)).trans ((fb 13 (by decide)).trans input.one))
    ((fc 14 (by decide)).trans ((fb 14 (by decide)).trans input.two))
    ((combined 244 (by decide)).trans base.spill)
    ((fc 42 (by decide)).trans ((fb 42 (by decide)).trans input.spaceFactor)) first second
    ((fc 44 (by decide)).trans bal) ((fc 45 (by decide)).trans fee) sh room slots
  have full : Steps w (Machine.seqs (priceInputs ++ feeParts ++ pageParts ++ storeParts)) m out
      (i+j+k+(5*a.n+20)) := Merge.Sequence.append (Merge.Sequence.append (Merge.Sequence.append A B) C) D
  rw [← prices_text] at full
  have all : SameOutside (changed s) m out := (combined.union_trans fd).mono (by
    intro q h
    simp only [Finset.mem_union,parkedWrites,Finset.mem_insert,Finset.mem_singleton] at h
    simpa [changed,bankWrites,or_assoc,or_comm,or_left_comm] using h)
  have keep (q : ℕ) (ok : q ∉ bankWrites) (lo : q ≤ 256) : out q=m q := all q (by simp [changed,ok]; omega)
  have kept (q : ℕ) (lo : q ≤ 256) (unused : q ∉ ({7,42,82,212,245,ctl}:Finset ℕ)) :=
    fd q (by simp [parkedWrites] at unused ⊢; omega)
  exact ⟨out,_,full,by omega,all,input_preserved data all,
    ⟨⟨(keep 240 (by decide) (by decide)).trans base.zero,(keep 241 (by decide) (by decide)).trans base.one,
      (keep 242 (by decide) (by decide)).trans base.two,(keep 243 (by decide) (by decide)).trans base.three,
      (keep 244 (by decide) (by decide)).trans base.spill⟩,cells,(keep 40 (by decide) (by decide)).trans dim,cap,
      (kept 44 (by decide) (by decide)).trans ((fc 44 (by decide)).trans bal),
      (kept 45 (by decide) (by decide)).trans ((fc 45 (by decide)).trans fee)⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
