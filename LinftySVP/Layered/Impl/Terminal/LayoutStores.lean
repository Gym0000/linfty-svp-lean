import LinftySVP.Layered.Impl.Terminal.WireLayout

/-! Commit an ordered list of layout fields. The source values may be signed
or larger than an address. Only their actual bit width is used. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Layout
open Algorithm Structured Model Kit

abbrev Field := ℕ × Machine.Reg
def storeList (fields : List Field) : Ops := fields.flatMap fun e => Machine.saveSlot e.1 e.2
def storeWrites (s : ℕ) (fields : List Field) : Finset ℕ := insert 245 ((fields.map fun e => s+e.1).toFinset)

structure Sources (w : Window) (fields : List Field) (m : Memory) : Prop where
  legal : ∀ e ∈ fields, e.1 < Machine.fixedSlots ∧ e.2.val ≠ 245 ∧ bits (m e.2.val) ≤ (w.env 0).width

private theorem put {w : Window} {m : Memory} {s idx : ℕ} (r : Machine.Reg) (source : r.val ≠ 245)
    (ptr : m 244=s) (high : 257 < s) (room : s+idx < w.hi) (value : bits (m r.val) ≤ (w.env 0).width) :
    let u := evalBlock (Machine.saveSlot idx r) m
    Steps w (block (Machine.saveSlot idx r)) m u 3 ∧ SameOutside ({245,s+idx}:Finset ℕ) m u ∧
      u (s+idx)=m r.val := by
  let tr : List Merge.Signed.Line := [.lit 245 idx,.add 245 244 245 s idx,.store 245 r (s+idx) (m r.val)]
  have sw : bits (s : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have iw : bits (idx : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  change addressBits s ≤ (w.env 0).width at sw
  change addressBits idx ≤ (w.env 0).width at iw
  have gd : Merge.Signed.valid w {245,s+idx} tr m := by
    simp [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.dest,Merge.Signed.Line.put,
      Merge.Signed.Line.value,Refines.Arithmetic.eval,Finsupp.update_apply,ptr,source,sw,iw,room,value]
  obtain ⟨safe,f,eqn⟩ := Merge.Signed.trace (by omega : 256 < w.hi) gd
  change safeBlock w (Machine.saveSlot idx r) m at safe
  change writesIn {245,s+idx} (Machine.saveSlot idx r) m at f
  change evalBlock (Machine.saveSlot idx r) m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame f,?_⟩
  rw [eqn]
  simp [tr,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.dest,Merge.Signed.Line.value]

theorem stores_path {w : Window} (fields : List Field) {m : Memory} {s : ℕ}
    (src : Sources w fields m) (uniq : (fields.map Prod.fst).Nodup)
    (ptr : m 244=s) (high : 257 < s) (room : s+Machine.fixedSlots ≤ w.hi) :
    let u := evalBlock (storeList fields) m
    Steps w (block (storeList fields)) m u (3*fields.length) ∧ SameOutside (storeWrites s fields) m u ∧
      ∀ e ∈ fields, u (s+e.1)=m e.2.val := by
  induction fields generalizing m with
  | nil => exact ⟨Steps.skip w _,SameOutside.refl (storeWrites s []) m,by simp⟩
  | cons hd tl ih =>
    obtain ⟨limit,srcReg,width⟩ := src.legal hd (by simp)
    obtain ⟨path,fa,stored⟩ := put (idx := hd.1) hd.2 srcReg ptr high (by omega) width
    let v := evalBlock (Machine.saveSlot hd.1 hd.2) m
    have kept (q : ℕ) (low : q ≤ 256) (safe : q ≠ 245) := fa q (by simp [safe]; omega)
    have ready : Sources w tl v := ⟨fun e he => by
      obtain ⟨lo,ok,bound⟩ := src.legal e (List.mem_cons_of_mem _ he)
      exact ⟨lo,ok,(kept _ (by have := e.2.isLt; omega) ok) ▸ bound⟩⟩
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp uniq
    obtain ⟨rest,fb,words⟩ := ih ready nd ((kept 244 (by decide) (by decide)).trans ptr)
    have tape := Merge.Sequence.blocks (Machine.saveSlot hd.1 hd.2) (storeList tl) path rest
    change Steps w (block (Machine.saveSlot hd.1 hd.2++storeList tl)) m
      (evalBlock (Machine.saveSlot hd.1 hd.2++storeList tl) m) _ ∧ _
    rw [Merge.Signed.eval_append]
    refine ⟨by simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm 3] using tape,?_,?_⟩
    · apply (fa.union_trans fb).mono
      intro q h
      simpa [storeWrites,List.map_cons,or_assoc,or_comm,or_left_comm] using h
    · intro e he
      rcases List.mem_cons.mp he with eqn|inside
      · subst e
        have ne : s+hd.1 ∉ storeWrites s tl := by
          simp only [storeWrites,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or]
          refine ⟨by omega,?_⟩
          rintro ⟨e,he,h⟩
          exact fresh (List.mem_map.mpr ⟨e,he,by omega⟩)
        exact (fb _ ne).trans stored
      · have r := (src.legal e he).2.1
        exact (words e inside).trans (kept _ (by have := e.2.isLt; omega) r)

end LinftySVP.Layered.Main.Impl.Terminal.Layout
