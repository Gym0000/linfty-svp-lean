import LinftySVP.Layered.Impl.Merge.StartBank
import LinftySVP.Layered.Impl.Merge.HeightSetup
import LinftySVP.Layered.Impl.Merge.IntensitySetup
import LinftySVP.Layered.Impl.Merge.TariffCoins
import LinftySVP.Layered.Impl.Merge.Radii
import LinftySVP.Layered.Impl.Merge.IndexFromPacket

/-! The nonempty entry, from an arbitrary dirty bank and the original
represented packet to every scalar, cursor and heap address needed by C8. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.NonemptyStart
open Algorithm Structured Kit Model
set_option maxRecDepth 14000

def bound (a : Input) (j : ℕ) :=
  37+(34*a.S+24+(7*computedDepth a.n+5*h a.n+62+(15*a.n+14*3^a.n+40+
    (10*a.n+5*(Tariff.calls a.n a.S-1).size+17*(Tariff.denominator a.n).size+107+
    (6*j+47+(63+2))))))

structure Output (a : Input) (w : Window) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n)) (m : Memory) : Prop where
  packet : PacketData w (Request.merge (a := a) d j xs ys).payload m
  dimension : m 40 = a.n
  capacity : m 42 = (3^a.n : ℕ)
  listCap : m 43 = (Lcap a.n : ℕ)
  price : Tariff.Output a m
  lists : Radii.Output w a d.ell j xs.length ys.length m
  addresses : Addresses.Output m a.n (Frame.start (.merge (a := a) d j xs ys) w) ys.length (page a.n a.S)
  two : m 14 = 2
  three : m 15 = 3
  live : m 4 = 1
  phase : m 65 = 1
  clear : ∀ r ∈ ({63,66,67,68,69,70}:Finset ℕ), m r = 0

private theorem sub {d : Finset ℕ} (h : d ⊆ StartBank.writes) {m z : Memory} (f : SameOutside d m z) :
    SameOutside StartBank.writes m z := f.mono h

private theorem clear_lookup (r : ℕ) (h : r ∈ ({63,66,67,68,69,70}:Finset ℕ)) :
    ∃ i ∈ Machine.savedRegs, i.val = r ∧ i.val ≠ 40 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact ⟨63,by decide,rfl,by decide⟩
    | exact ⟨66,by decide,rfl,by decide⟩
    | exact ⟨67,by decide,rfl,by decide⟩
    | exact ⟨68,by decide,rfl,by decide⟩
    | exact ⟨69,by decide,rfl,by decide⟩
    | exact ⟨70,by decide,rfl,by decide⟩

theorem steps {a : Input} {w d j xs ys red} (m : Memory)
    (data : PacketData w (Request.merge (a := a) d j xs ys).payload m)
    (sz : sized w a 5 (Request.merge (a := a) d j xs ys).payload)
    (call : MergeAt red a d j xs ys) (word : (Request.merge (a := a) d j xs ys).widthOK) :
    ∃ z k, Steps w Machine.startNonempty m z k ∧ k ≤ bound a j ∧
      SameOutside StartBank.writes m z ∧ Output a w d j xs ys z := by
  let req := Request.merge (a := a) d j xs ys
  let b := Frame.start req w
  have above := w.above
  have bankOK : 256 < w.hi := by have := data.room; omega
  have nfit : a.n ≤ w.hi := by
    have h := (Empty.packet_layout data).room; unfold Empty.rightAddr Empty.leftAddr Empty.leftIndex at h; omega
  let u := evalBlock StartBank.prefixOps m
  obtain ⟨start,f₀,init⟩ := StartBank.setup m data
  have pu := StartBank.packet data f₀
  have dims := Empty.packet_layout pu
  obtain ⟨sa,sw⟩ := WireFacts.size_bounds a (by decide : 0 < 5) sz
  have raw := InputSize.packet_words pu
  have room : w.ptr+2+(InputSize.words a).length ≤ w.hi := by
    have cap := pu.room
    simp only [Request.payload,InputSize.basis,List.length_append,List.length_cons] at cap
    omega
  obtain ⟨v,i,size,c₁,f₁,S⟩ := InputSize.steps a u pu.base init.dim init.zero init.one init.two init.three raw room sa sw
  have fix1 (r : ℕ) (h : r ∉ InputSize.writes) := f₁ r h
  obtain ⟨t,k,height,c₂,f₂,Qv,Hv⟩ := Height.steps a v sz ((fix1 40 (by decide)).trans init.dim)
    ((fix1 12 (by decide)).trans init.zero) ((fix1 13 (by decide)).trans init.one)
    ((fix1 14 (by decide)).trans init.two) bankOK
  have pre : SameOutside (InputSize.writes ∪ Height.writes) u t :=
    (f₁.mono Finset.subset_union_left).trans (f₂.mono Finset.subset_union_right)
  obtain ⟨y,l,intensity,c₃,f₃,C,L,Nv⟩ := Intensity.steps a t sz ((pre 40 (by decide)).trans init.dim) Hv
    ((pre 12 (by decide)).trans init.zero) ((pre 13 (by decide)).trans init.one) ((pre 14 (by decide)).trans init.two)
    ((pre 15 (by decide)).trans init.three) bankOK nfit
  let setupRegs := InputSize.writes ∪ Height.writes ∪ Intensity.writes
  have reg3 : SameOutside setupRegs u y := (pre.mono Finset.subset_union_left).trans (f₃.mono Finset.subset_union_right)
  have yS := (f₃ 80 (by decide)).trans ((f₂ 80 (by decide)).trans S)
  have initial : Tariff.Inputs a y := ⟨(reg3 40 (by decide)).trans init.dim,yS,C,
    (f₃ 88 (by decide)).trans Qv,(f₃ 89 (by decide)).trans Hv,Nv,(reg3 12 (by decide)).trans init.zero,
    (reg3 13 (by decide)).trans init.one,(reg3 14 (by decide)).trans init.two,(reg3 15 (by decide)).trans init.three⟩
  obtain ⟨q,o,tariff,c₄,f₄,rates⟩ := Tariff.steps a y sz bankOK nfit initial
  let rateRegs := setupRegs ∪ Tariff.writes
  have reg4 : SameOutside rateRegs u q := (reg3.mono Finset.subset_union_left).trans (f₄.mono Finset.subset_union_right)
  have pq := StartBank.packet pu (sub (by decide : rateRegs ⊆ StartBank.writes) reg4)
  have qC := (f₄ 42 (by decide)).trans C
  have q1 := (reg4 13 (by decide)).trans init.one
  have q2 := (reg4 14 (by decide)).trans init.two
  obtain ⟨v',g,wire,c₅,f₅,fields⟩ := Radii.steps q pq call word sz ((reg4 40 (by decide)).trans init.dim) qC rates.fee
    ((reg4 12 (by decide)).trans init.zero) q1 q2 ((reg4 15 (by decide)).trans init.three)
  let dataRegs := rateRegs ∪ Radii.writes
  have reg5 : SameOutside dataRegs u v' := (reg4.mono Finset.subset_union_left).trans (f₅.mono Finset.subset_union_right)
  have pv := StartBank.packet pu (sub (by decide : dataRegs ⊆ StartBank.writes) reg5)
  have pageRoom : b+page a.n a.S ≤ w.hi := by have room := sz.1; change b+5*page _ _ ≤ _ at room; omega
  have fit := Request.listsFit_of_domain req red call
  obtain ⟨a',p,addrs,c₆,f₆,layout⟩ := Addresses.steps a v' b ys.length ((reg5 40 (by decide)).trans init.dim)
    ((f₅ 80 (by decide)).trans ((f₄ 80 (by decide)).trans yS)) ((f₅ 42 (by decide)).trans qC)
    fields.rightCount fields.radii.zero fields.radii.one ((reg5 14 (by decide)).trans init.two) pv.brkReg pv.brk
    (by dsimp [b,Frame.start]; omega) pageRoom fit.2
  let flags : Ops := [.const 65 1,.const 4 1]
  let z := evalBlock flags a'
  have oneW : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by change 256 < _ at bankOK; omega : 1 ≤ w.hi)
  have safe : safeBlock w flags a' := by
    simp [flags,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,oneW]
    change 256 < _ at bankOK; omega
  have f₇ : SameOutside ({4,65}:Finset ℕ) a' z := evalBlock_frame (ops := flags)
    (by simp [flags,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have live : z 4 = 1 ∧ z 65 = 1 := by simp [z,flags,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  let finalRegs := Addresses.writes ∪ ({4,65}:Finset ℕ)
  have last : SameOutside finalRegs v' z := (f₆.mono Finset.subset_union_left).trans (f₇.mono Finset.subset_union_right)
  have after4 := (f₅.mono (show Radii.writes ⊆ Radii.writes ∪ finalRegs from Finset.subset_union_left)).trans
    (last.mono Finset.subset_union_right)
  have all : SameOutside (dataRegs ∪ finalRegs) u z := (reg5.mono Finset.subset_union_left).trans (last.mono Finset.subset_union_right)
  have saved := sub (by decide : dataRegs ∪ finalRegs ⊆ StartBank.writes) all
  have trace := start.seq (size.seq (height.seq (intensity.seq (tariff.seq (wire.seq (addrs.seq ((Steps.block _ safe).seq (Steps.skip w _))))))))
  refine ⟨_,_,trace,?_,f₀.trans saved,StartBank.packet pu saved,(all 40 (by decide)).trans init.dim,
    (after4 42 (by decide)).trans qC,(after4 43 (by decide)).trans ((f₄ 43 (by decide)).trans L),
    ⟨(after4 45 (by decide)).trans rates.fee,(after4 44 (by decide)).trans rates.budget,(after4 47 (by decide)).trans rates.trials,
      (after4 48 (by decide)).trans rates.coin.num,(after4 49 (by decide)).trans rates.coin.den,(after4 50 (by decide)).trans rates.coin.bits⟩,
    ⟨⟨(last 12 (by decide)).trans fields.radii.zero,(last 13 (by decide)).trans fields.radii.one,
      (last 51 (by decide)).trans fields.radii.num,(last 52 (by decide)).trans fields.radii.den,
      (last 53 (by decide)).trans fields.radii.bigNum,(last 54 (by decide)).trans fields.radii.bigDen⟩,
      (last 46 (by decide)).trans fields.fee,(last 41 (by decide)).trans fields.stride,(last 56 (by decide)).trans fields.leftCount,
      (last 55 (by decide)).trans fields.left,(last 58 (by decide)).trans fields.rightCount,(last 57 (by decide)).trans fields.right⟩,
    ⟨(f₇ 59 (by decide)).trans layout.layer,(f₇ 60 (by decide)).trans layout.starts,(f₇ 61 (by decide)).trans layout.ids,
      (f₇ 62 (by decide)).trans layout.out,(f₇ 64 (by decide)).trans layout.child⟩,
    (all 14 (by decide)).trans init.two,(all 15 (by decide)).trans init.three,live.1,live.2,?_⟩
  · exact Nat.add_le_add_left (Nat.add_le_add c₁ (Nat.add_le_add c₂ (Nat.add_le_add c₃ (Nat.add_le_add c₄
      (Nat.add_le_add c₅ (Nat.add_le_add c₆ le_rfl)))))) _
  · intro r h
    obtain ⟨name,inList,eq,ne⟩ := clear_lookup r h
    have fixed : r ∉ dataRegs ∪ finalRegs := by
      exact Finset.disjoint_left.mp (by decide) h
    exact (all r fixed).trans (eq ▸ init.saved name inList ne)

end LinftySVP.Layered.Main.Impl.Merge.NonemptyStart
