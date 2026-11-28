import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryUniform

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private meterBasis meterVector from LinftySVP.Layered.Impl.ReduceBasis.SlideQueryMeter
local notation "Bank" => SlideDescriptors.bank

theorem paidResult {t D E P Q R c} (f : Paid t D P Q c) (precise : SlideSteps.Fragment t E P R) :
    Paid t E P R c := f.result precise

def queryMeterFee {m d} (B : Mat m d) (z : Coeff d) := matrixFee m d (width B)+(vectorFee d (zwidth z)+(1+11))

theorem paidQueryMeter {m d} (B : Mat m d) (z : Coeff d) (p dst pk : ℕ) (hp : 257<p) (hd : 257<dst) :
    let W := width B+zwidth z
    PaidRule SlideQuery.chargeCode Bank (matrixArgs B p++[reg 170 dst,coeff dst z,reg 216 0,reg 217 pk])
      [reg 216 (arithmeticFee W),reg 217 (max pk W)] (queryMeterFee B z) := by
  intro W
  apply startPaid
  apply advancePaid (paidResult (paidMatrix B p hp) (meterBasis B p hp))
  · slide_digit_reads
  · intro i h; simp [MV.widthWrites,MV.locals,SlideDescriptors.bank,show ctl=256 from rfl] at *; omega
  apply advancePaid (paidResult (paidVector z dst hd) (meterVector z dst hd))
  · slide_digit_reads
  · intro i h; simp [MV.locals,SlideDescriptors.bank,show ctl=256 from rfl] at *; omega
  slide_digit_step advancePaid (SlideStraightCost.paid (addReg 154 152 139 (width B) (zwidth z)) rfl)
  have call := SlideStraightCost.paid (chargeMeter W 0 pk) (show SlideStraightCost.price MV.charge=some 11 from rfl)
  rw [Nat.zero_add] at call
  apply call.widen _ (fun _ => id) le_rfl
  intro u h; apply Journal.read h; slide_digit_reads

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (queryMeterFee scalar_holds reg)
open ArrayAudit (facts)

private theorem paidReadyMeter {m d} (B : Mat m d) (z : Coeff d) (rp dst p ops pk : ℕ) (r : Room rp dst p d) :
    let n := width B+zwidth z
    Paid chargeCode chargeCells (Ready B z rp dst p ops pk)
      (fun v => Params v rp dst p m d ∧ v 218=(ops : ℤ) ∧ MV.Ledger v (arithmeticFee n) (max pk n)) (queryMeterFee B z) := by
  intro n
  have rh := r.above; have gap := r.desc; have stop := r.output
  have paid := (SlideMemory.paidQueryMeter B z p dst pk (by omega) (by omega)).widen (P' := Ready B z rp dst p ops pk) (by
    intro u h
    simp only [SlideMemory.matrixArgs,SlideMemory.literals,List.cons_append,List.nil_append,SlideMemory.known_cons,
      SlideMemory.known_nil,and_true,reg,scalar_holds,SlideMemory.basis_holds]
    have data : SlideInstall.Data z dst u := by rcases h.answer with ⟨eq,_⟩|⟨_,v⟩; omega; exact v
    refine ⟨h.literals.1,h.literals.2.1,h.literals.2.2,h.basis.height,h.basis.columns,h.basis.first,h.basis.pitch,
      SlideWire.fromPairs _ _ _ ?_,h.result,data,h.ledger.1,h.ledger.2⟩
    intro i j; have hq := h.basis.cell i j
    rw [show p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) by ring] at hq; exact hq) (fun _ => id) le_rfl
  exact SlideMemory.paidResult paid (readyMeter B z rp dst p ops pk r)

def overhead {m d} (B : Mat m d) (z : Coeff d) := (9+SlideMeasure.cost d 6)+(queryMeterFee B z+20)


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
