import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterOps
import LinftySVP.Layered.Impl.ReduceBasis.SlideLedgerCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

abbrev PhysicalData (t : Text) (D : Finset ℕ) (inputs outputs : List Slice) := PhysicalRule t D (Known inputs) (Known outputs)

theorem rawCharge (n old pk : ℕ) :
    PhysicalData MV.charge Bank (literals++[reg 154 n,reg 216 old,reg 217 pk])
      [reg 216 (old+arithmeticFee n),reg 217 (max pk n)] := by
  intro u h
  simp only [literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨zero,one,two,arg,ops,peak⟩ := h
  obtain ⟨v,run,fr,bill⟩ := MV.charge_path u n old pk arg ⟨ops,peak⟩ ⟨zero,one,two⟩
  exact ⟨v,run,fr.mono (by decide : MV.billWrites⊆Bank),(scalar_holds ..).mpr bill.1,(scalar_holds ..).mpr bill.2,trivial⟩

theorem parkCoeff {d p} (z : Coeff d) {D : Finset ℕ}
    (free : ∀ i, p ≤ i → i<p+d → i∉D) : Parked D (coeff p z) :=
  fun i => free _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)

macro "slide_meter_bounds" : tactic => `(tactic|
  (simp only [basicWrites,literalWrites,ledgerWrites,fieldWrites,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "slide_meter_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; slide_meter_bounds)
    | (apply park_plane; intro _ _ _; slide_meter_bounds)
    | (apply parkCoeff; intro _ _ _; slide_meter_bounds)))
macro "slide_meter_step " t:term : tactic => `(tactic|
  (apply $t; (· slide_meter_reads); (· intro _ _; slide_meter_bounds)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
