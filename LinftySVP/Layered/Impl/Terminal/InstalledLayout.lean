import LinftySVP.Layered.Impl.Terminal.LayoutFrame

/-! The whole 117-instruction terminal layout block, observed from the
original parent packet. Every address and both occurrence counts are stored
without changing the four price cells or the original data. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Layout
open Algorithm Structured Model Kit

structure Ready (a : Input) (w : Window) (s p l r : ℕ) (m : Memory) : Prop where
  prices : Bootstrap.Prices a s m
  original : Parked s (wireBindings w a.n p l r) m
  allocated : Parked s (areaBindings (areas s a.n l r)) m

private theorem disjoint_fields {s n p l r : ℕ} {w m u} (high : 257 < s)
    (f : SameOutside (Finset.Icc 166 179 ∪ storeWrites s areaFields ∪ setupRegs) m u)
    (old : Parked s (wireBindings w n p l r) m) : Parked s (wireBindings w n p l r) u := by
  intro e he
  have hf : e.field ∈ (wireBindings w n p l r).map Binding.field := List.mem_map.mpr ⟨e,he,rfl⟩
  change e.field ∈ wireFields at hf
  apply Eq.trans _ (old e he)
  apply f
  have ne : e.field.1 ∉ areaFields.map Prod.fst := by
    have hi : e.field.1 ∈ wireFields.map Prod.fst := List.mem_map.mpr ⟨e.field,hf,rfl⟩
    simp [wireFields,areaFields] at hi ⊢
    omega
  simp only [Finset.mem_union,Finset.mem_Icc,storeWrites,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or]
  refine ⟨⟨by omega,by refine ⟨by omega,?_⟩; rintro ⟨entry,mem,eqn⟩; exact ne (List.mem_map.mpr ⟨entry,mem,by omega⟩)⟩,
    by simp [setupRegs]; omega⟩

theorem layout_path {a : Input} {red : Reduction} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m)
    (dom : (Request.terminal (a := a) d z xs ys b).domain red)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK) :
    let p := Request.terminal (a := a) d z xs ys b
    let s := w.ptr+p.payload.length+1
    Bootstrap.Prices a s m →
    let u := evalBlock (wireOps ++ storeList wireFields ++ areaOps ++ storeList areaFields ++ setupCharge) m
    Steps w Machine.layout m u 117 ∧ SameOutside (changed s) m u ∧ PacketData w p.payload u ∧
      Ready a w s d.gamma.p xs.length ys.length u := by
  intro p s init u
  have above := w.above
  have high : 257 < s := by dsimp [s]; omega
  have room : s+page a.n a.S ≤ w.hi := by have := sz.1; dsimp [s,p]; omega
  have caps := p.listsFit_of_domain red dom
  have space := Machine.workspace_room a caps.1 caps.2
  have endAddr : s+Machine.used a.n xs.length ys.length+1 ≤ w.hi := by omega
  have slots : s+Machine.fixedSlots ≤ w.hi := by unfold Machine.used at endAddr; omega
  have wk := (Query.budget_le_page a.n a.S).trans (show page a.n a.S ≤ w.hi by omega)
  have amount := Bootstrap.first_reservation a.n a.S xs.length ys.length caps.1 caps.2
  have fp := Implementation.ClosureThreshold.price_pos a.n a.S
  have bound := ((Nat.le_mul_of_pos_right (1+xs.length+ys.length) fp).trans amount).trans wk
  have fsmall := (Nat.le_mul_of_pos_left _ (by omega : 0 < 1+xs.length+ys.length)).trans (amount.trans wk)
  have fitR : Packet.rightPtr w a.n xs.length+1 ≤ w.hi := by
    have v := (Packet.read data).room
    unfold Packet.bestPtr at v; omega
  obtain ⟨wrun,fw,wire⟩ := wire_path data sz wide init.dim init.constants.one init.constants.two
  let binds := wireBindings w a.n d.gamma.p xs.length ys.length
  have member : (d.gamma.p : ℤ) ∈ gridWords d := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have body : (d.gamma.p : ℤ) ∈ p.payload :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))))
  have width := (wide _ body).trans ((payload_fits_word a).trans (sz.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega)))
  obtain ⟨ws,fs,saved⟩ := park (w := w) binds wireFields rfl (wire_values wire ((fw 40 (by decide)).trans init.dim))
    (wire_width width (by omega) fitR) wire_legal (by decide) ((fw 244 (by decide)).trans init.constants.spill) high slots
  have wb := fw.union_trans fs
  have kf := store_kept fs high
  have old (q : ℕ) (low : q ≤ 256) (other : q ≠ 245) (no : q ∉ reg 150) := (kf q low other).trans (fw q no)
  have st : Bootstrap.Restored s _ :=
    ⟨(old 240 (by decide) (by decide) (by decide)).trans init.constants.zero,(old 241 (by decide) (by decide) (by decide)).trans init.constants.one,
     (old 242 (by decide) (by decide) (by decide)).trans init.constants.two,(old 243 (by decide) (by decide) (by decide)).trans init.constants.three,
     (old 244 (by decide) (by decide) (by decide)).trans init.constants.spill⟩
  obtain ⟨arena,fa,alloc⟩ := area_path st ((kf 150 (by decide) (by decide)).trans wire.square)
    ((kf 151 (by decide) (by decide)).trans wire.width) ((kf 152 (by decide) (by decide)).trans wire.basisWords)
    ((kf 163 (by decide) (by decide)).trans wire.rightCount) ((kf 165 (by decide) (by decide)).trans wire.total)
    ((old 40 (by decide) (by decide) (by decide)).trans init.dim) ((old 42 (by decide) (by decide) (by decide)).trans init.pitch) high endAddr
  let allocs := areaBindings (areas s a.n xs.length ys.length)
  obtain ⟨ww,ff,fields⟩ := park (w := w) allocs areaFields rfl (area_values alloc ((fa 240 (by decide)).trans st.zero))
    (area_width (by omega)) area_legal (by decide) ((fa 244 (by decide)).trans st.spill) high slots
  have low (q : ℕ) (lo : q ≤ 256) (notAddr : q ≠ 245) (except : q ∉ Finset.Icc 166 179) :=
    ((store_kept ff high) q lo notAddr).trans (fa q except)
  have last (q : ℕ) (lo : q ≤ 256) (notAddr : q ≠ 245) (nw : q ∉ reg 150) (na : q ∉ Finset.Icc 166 179) :=
    (low q lo notAddr na).trans (old q lo notAddr nw)
  obtain ⟨rc,fc⟩ := charge_path ((low 165 (by decide) (by decide) (by decide)).trans ((kf 165 (by decide) (by decide)).trans wire.total))
    ((last 241 (by decide) (by decide) (by decide) (by decide)).trans init.constants.one)
    ((last 45 (by decide) (by decide) (by decide) (by decide)).trans init.fee)
    ((last 44 (by decide) (by decide) (by decide) (by decide)).trans init.budget)
    ((last 240 (by decide) (by decide) (by decide) (by decide)).trans init.constants.zero)
    (by omega) (by omega) fsmall wk
  have later := (fa.union_trans ff).union_trans fc
  have all : SameOutside (changed s) m _ := (wb.union_trans later).mono (by
    intro j h
    simpa [changed,or_assoc,or_left_comm,or_comm] using h)
  have returned : Parked s allocs _ := fun e h => (fc _ (by simp [setupRegs]; omega)).trans (fields e h)
  have actual := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _
    (Merge.Sequence.blocks _ _ wrun ws) arena) ww) rc
  dsimp only [u]
  rw [Merge.Signed.eval_append,Merge.Signed.eval_append,Merge.Signed.eval_append,Merge.Signed.eval_append]
  exact ⟨by rw [layout_text]; exact actual,all,packet_preserved data all,
    ⟨prices_preserved all high init,disjoint_fields high later saved,returned⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Layout
