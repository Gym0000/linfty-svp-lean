import LinftySVP.Layered.Enumeration.Impl.Collect.Common
import LinftySVP.Layered.Enumeration.Impl.Amplify.Handle

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)

set_option linter.unusedSimpArgs false

theorem candidateFee_min (p : Prices) (cover : Covers p needCandidate) (a : Input) :
    10001 ≤ p.callback.atInput a :=
  (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ a.positive)).trans (cover a)

def modeOps : Ops := [.const 6 1, .add 5 0 6, .load 5 5]

theorem mode_path {p : Prices} {a : Input} {w : Window} {xs : List ℤ} {m : Memory}
    {mode : ℤ} (small : 0 ≤ mode ∧ mode ≤ 2) (hi : w.hi ≤ (rootWindow a).hi)
    (data : PacketData w (mode :: xs) m) :
    ∃ u, Steps (p.window a) (block modeOps) m u 3 ∧
      SameOutside (Finset.range 258) m u ∧
      PacketData w (mode :: xs) u ∧ u 5 = mode ∧ u 6 = 1 := by
  have room := data.room; simp only [List.length_cons] at room
  have above := w.above; have high : w.hi ≤ (p.window a).hi := globalHi p a hi
  have base := data.base
  have tag : m (w.ptr+1) = mode := by have h := data.word 0 (by simp); change m (w.ptr+1+0) = mode at h; simpa using h
  have width : bits mode ≤ ((p.window a).env 0).width := intAddressWord (p.window a) small.1 (by omega)
  have safe : safeBlock (p.window a) modeOps m := by
    collect_eval [modeOps,base,tag,(by omega),width,(by omega),(by omega)]
  have wr : writesIn (Finset.range 258) modeOps m := by collect_eval [modeOps]
  let u := evalBlock modeOps m; have fr := evalBlock_frame wr
  have keep (i : ℕ) (h5 : i ≠ 5) (h6 : i ≠ 6) : u i = m i := by collect_eval [modeOps,u,h5,h6]
  exact ⟨u,Steps.block modeOps safe,fr,
    ⟨(keep 0 (by decide) (by decide)).trans data.base,(keep 1 (by decide) (by decide)).trans data.brkReg,
      (keep 2 (by decide) (by decide)).trans data.top,(keep 257 (by decide) (by decide)).trans data.brk,
      room,(fr _ (by simp; omega)).trans data.head,fun i h => (fr _ (by simp; omega)).trans (data.word i h)⟩,
    by collect_eval [modeOps,u,base,tag,(by omega),(by omega),(by omega)],
    by collect_eval [modeOps,u]⟩

theorem keepSet_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (data : PacketData w (2 :: p.handle a) m) :
    ∃ u, Steps (p.window a) keepSet m u 65 ∧
      SameOutside (footprint w) m u ∧ PacketData w (p.handle a) u := by
  have room : w.ptr+8 ≤ w.hi := data.room
  have witness : Stored m (w.ptr+2) (p.handle a) := stored_right (xs := [2]) data.word
  have len : (2 :: p.handle a).length = 7 := rfl
  exact Amplify.returnHandle_path (parent := 2 :: p.handle a) (rewind := 6) hi
    data.base data.brkReg data.top data.head (by rw [len]; decide) (by decide) (by omega)
      (by simp only [len]; omega) (by simpa only [len,show w.ptr+7+1-6 = w.ptr+2 by omega] using witness)

theorem keep_path {s : Image} (inst : collectCode.Installed s)
    {a : Input} {w : Window} {m : Memory} (hi : w.hi ≤ (rootWindow a).hi)
    (data : PacketData w (2 :: s.prices.handle a) m) :
    ∃ u, Steps (s.prices.window a) s.candidateText m u 71 ∧
      SameOutside (footprint w) m u ∧ PacketData w (s.prices.handle a) u := by
  have room := data.room; have above := w.above
  have high : w.hi ≤ (s.prices.window a).hi := globalHi s.prices a hi
  have ctrl : ctl < (s.prices.window a).hi := by change 256 < (s.prices.window a).hi; omega
  obtain ⟨t,mode,ft,pk,r5,r6⟩ := mode_path (p := s.prices) (mode := 2) (by decide) hi data
  have safe : safeOp (s.prices.window a) t ((Named.Op.sub (5 : Fin 256) 5 6).lower bank 0) := by collect_eval [r5,r6]
  let t' := t.update 5 1
  have subtract : Steps (s.prices.window a) (.atom (.sub 5 5 6)) t t' 1 := by
    simpa [t',Named.Op.lower,regAddr,Op.eval,r5,r6] using Steps.atom (Named.Op.sub (5 : Fin 256) 5 6) (by intro d e; cases e) safe
  have keepPk : PacketData w (2 :: s.prices.handle a) t' := by
    have keep (i : ℕ) (h : i ≠ 5) : t' i = t i := by simp [t',Finsupp.update_apply,h]
    exact ⟨(keep 0 (by decide)).trans pk.base,(keep 1 (by decide)).trans pk.brkReg,
      (keep 2 (by decide)).trans pk.top,(keep 257 (by decide)).trans pk.brk,pk.room,
      (keep _ (by omega)).trans pk.head,fun i h => (keep _ (by omega)).trans (pk.word i h)⟩
  obtain ⟨u,finish,fu,out⟩ := keepSet_path hi keepPk
  have value : t' 5 = 1 := by simp [t']
  have pick := Steps.ifTrue (r := 5) (b := .seq (s.invoke .coordinates (by decide) (s.part .coordinates))
    (s.part .acceptSet)) (by simp [value]) ctrl (value ▸ addressWord (s.prices.window a) (n := 1) (by omega)) finish
  have start := Steps.ifTrue (r := 5) (b := s.part .seedSet) (by simp [r5]) ctrl
    (r5 ▸ addressWord (s.prices.window a) (n := 2) (by omega)) (subtract.seq pick)
  exact ⟨u, by unfold Image.candidateText; rw [inst.2.2.2.1]; exact mode.seq start,
    ((ft.mono (bankSubset w)).update (bankSubset w (by decide)) 1).trans fu,out⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
