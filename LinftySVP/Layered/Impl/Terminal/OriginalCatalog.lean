import LinftySVP.Layered.Impl.Terminal.PortFrame

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory
open private Termination.bank_range Termination.special from LinftySVP.Layered.Impl.Terminal.GroupBudgetFields

theorem initial_catalog (x : ScanPacket) (fit : x.Fits) {m : Memory}
    (h : BeforeNext x.a x.w x.grid x.center x.left x.right x.original m) :
    ∃ c : Catalog x, LiveData c x.original (reserved x.a x.total) m ∧ m (x.s+4)=0 ∧ m (x.s+20)=0 ∧ m 25=0 := by
  obtain ⟨v,paid,f,_,status,sorted⟩ := h
  obtain ⟨q,first,ret,_,_⟩ := paid
  obtain ⟨keys,binary,src,aux,side,current,_,pairs,masks⟩ := sorted
  change Sort.Sides x.areas.records x.areas.sortTemp src aux at side
  let c : Catalog x := ⟨keys,binary,src,side.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)⟩
  have low := fit.low; have before := fit.pre; have above := x.w.above
  have tmp := fit.head; have split := fit.split; have inc := fit.incumbent
  obtain ⟨arena,cap,order⟩ := fit.spill_limit
  have child : x.c.ptr=x.s+page x.a.n x.a.S := by simp [ScanPacket.c,s,req,Frame.spill,childWindow,Window.atOffset,Site.spill]
  have bank (j : ℕ) (bounds : j ≤ 2 ∨ 257 < j) : j ∉ executionBank := by
    rcases bounds with hj|hj
    · exact (Termination.special j hj).1
    · exact fun h => by have := Finset.mem_range.mp (Termination.bank_range.1 h); omega
  have map_ (j : ℕ) (reg : j ≤ 2 ∨ 257 < j) (small : j < x.areas.records)
      (off : j≠x.s+14 ∧ j≠x.s+31 ∧ (j < x.s+40 ∨ x.s+44 ≤ j)) : m j=v j :=
    f j (report_zone low j (bank j reg) small off)
  have held (j : ℕ) (lo : x.s ≤ j) (hi : j < x.areas.records) (off : j≠x.s+3) : v j=q j :=
    ret.saved j lo (by change j < x.c.ptr-1; omega) off
  have saved (k : ℕ) (hk : k < 40) (skip : k≠3 ∧ k≠14 ∧ k≠31) : m (x.s+k)=q (x.s+k) :=
    (map_ _ (Or.inr (by omega)) (by omega) (by omega)).trans (held _ (by omega) (by omega) (by omega))
  have wire (k : ℕ) (a : Fin 256) (value : ℕ) (hk : k < 40) (skip : k≠3 ∧ k≠14 ∧ k≠31)
      (mem : ⟨(k,a),value⟩ ∈ Layout.wireBindings x.w x.a.n x.grid.gamma.p x.left.length x.right.length) :
      m (x.s+k)=(value : ℤ) := (saved k hk skip).trans (first.wire ⟨(k,a),value⟩ mem)
  have store (k : ℕ) (a : Fin 256) (value : ℕ) (hk : k < 40) (skip : k≠3 ∧ k≠14 ∧ k≠31)
      (mem : ⟨(k,a),value⟩ ∈ Layout.areaBindings x.areas) : m (x.s+k)=(value : ℤ) :=
    (saved k hk skip).trans (first.arena ⟨(k,a),value⟩ mem)
  have front : Packet.Stored m x.areas.template (Report.prefixWords x.a x.original) := by
    intro i hi; have end_ := prefix_end x x.original fit
    have loc : x.areas.template+i < x.areas.records := by omega
    exact (map_ _ (Or.inr (by omega)) loc (by omega)).trans ((held _ (by omega) loc (by omega)).trans (first.template i hi))
  have reg (j : ℕ) (hj : j ≤ 2) := map_ j (Or.inl hj) (by omega) (by omega)
  have zero := (saved 0 (by decide) (by decide)).trans first.prices.child
  have cp : m x.s=(x.c.ptr : ℤ) := by rw [child]; exact zero
  have pay : m (x.s+3)=(reserved x.a x.total : ℤ) := by
    rw [map_ _ (Or.inr (by omega)) (by omega) (by omega)]
    simpa only [reserved,total,s,req,Nat.add_assoc] using ret.balance
  have wallet : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) (reserved x.a x.total) m := by
    refine ⟨(reg 0 (by decide)).trans ret.parent,(reg 1 (by decide)).trans ret.breakReg,(reg 2 (by decide)).trans ret.top,?_,cp,
      store 1 167 _ (by decide) (by decide) (by simp [Layout.areaBindings]),
      wire 2 151 _ (by decide) (by decide) (by simp [Layout.wireBindings,Layout.stride]),pay⟩
    intro i hi
    have lt : x.w.ptr+i < x.s := by unfold s Frame.spill; simp only [List.length_cons] at hi; omega
    exact (map_ _ (Or.inr (by omega)) (by omega) (by omega)).trans (ret.input i hi)
  have backing : Backing c m := by
    refine ⟨?_,pairs,masks⟩
    intro e he
    simp only [Catalog.fields,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact store 7 166 _ (by decide) (by decide) (by simp [Layout.areaBindings])
    · exact (saved 8 (by decide) (by decide)).trans first.prices.fee
    · exact (saved 9 (by decide) (by decide)).trans first.prices.pitch
    · exact wire 10 160 _ (by decide) (by decide) (by simp [Layout.wireBindings])
    · exact wire 12 161 _ (by decide) (by decide) (by simp [Layout.wireBindings,leftBase])
    · exact wire 13 164 _ (by decide) (by decide) (by simp [Layout.wireBindings,rightBase])
    · exact current
    · exact store 15 172 _ (by decide) (by decide) (by simp [Layout.areaBindings])
    · exact store 16 173 _ (by decide) (by decide) (by simp [Layout.areaBindings])
    · exact store 17 175 _ (by decide) (by decide) (by simp [Layout.areaBindings])
    · exact store 18 176 _ (by decide) (by decide) (by simp [Layout.areaBindings])
    · exact store 19 177 _ (by decide) (by decide) (by simp [Layout.areaBindings])
    · exact wire 30 165 _ (by decide) (by decide) (by simp [Layout.wireBindings,total])
    · exact wire 37 40 _ (by decide) (by decide) (by simp [Layout.wireBindings])
  exact ⟨c,⟨wallet,front,backing,Nat.sub_le ..⟩,store 4 240 0 (by decide) (by decide) (by simp [Layout.areaBindings]),
    store 20 240 0 (by decide) (by decide) (by simp [Layout.areaBindings]),status⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
