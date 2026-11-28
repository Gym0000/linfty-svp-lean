import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameMeters
import LinftySVP.Layered.Impl.ReduceBasis.SlideDurableQuery

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

private theorem meterBasis {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    Rule MV.basisWidth MV.widthWrites (matrixArgs B p) [reg 152 (width B)] := by
  apply sameResult (matrixMeter B p hp)
  intro u h
  simp only [matrixArgs,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds,basis_holds] at h
  obtain ⟨z,one,two,rows,rank,ptr,stride,words⟩ := h
  have bas : MV.BasisAt B p (2*d) u := ⟨rows,rank,ptr,stride,hp,fun i j => by
    rw [show p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) by ring]; exact SlideWire.toPairs B p u words i j⟩
  obtain ⟨v,st,fr,out⟩ := MV.basisWidth_path B p (2*d) u bas ⟨z,one,two⟩
  exact ⟨v,st,fr,(scalar_holds ..).mpr out,trivial⟩

private theorem meterVector {d} (z : Coeff d) (p : ℕ) (hp : 257<p) :
    Rule (MV.coeffWidth 170 139) (insert 139 (MV.locals 67)) (vectorArgs p z) [reg 139 (zwidth z)] := by
  apply sameResult (vectorMeter z p hp)
  intro u h
  simp only [vectorArgs,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨zero,one,two,rank,base,data⟩ := h
  obtain ⟨v,st,fr,w⟩ := MV.coeffWidth_path 170 139 p z u (by decide) (by decide) (by decide) (by decide)
    ⟨zero,one,two⟩ rank base (Or.inr ⟨hp,data⟩)
  exact ⟨v,st,fr,(scalar_holds ..).mpr w,trivial⟩

theorem queryMeter {m d} (B : Mat m d) (z : Coeff d) (p dst pk : ℕ) (hp : 257<p) (hd : 257<dst) :
    let W := width B+zwidth z
    Rule SlideQuery.chargeCode Bank (matrixArgs B p++[reg 170 dst,coeff dst z,reg 216 0,reg 217 pk])
      [reg 216 (arithmeticFee W),reg 217 (max pk W)] := by
  intro W
  apply beginRule
  apply advance (meterBasis B p hp)
  · slide_digit_reads
  · intro i hi; simp [SlideDescriptors.bank,MV.widthWrites,MV.locals,show ctl=256 from rfl] at *; omega
  apply advance (meterVector z dst hd)
  · slide_digit_reads
  · intro i hi; simp [SlideDescriptors.bank,MV.locals,show ctl=256 from rfl] at *; omega
  slide_digit_step advance (addReg 154 152 139 (width B) (zwidth z))
  have call := chargeMeter W 0 pk
  rw [Nat.zero_add ..] at call
  apply Fragment.weaken call _ (fun _ h => h)
  intro u before; apply Journal.read before; slide_digit_reads

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (reg coeff scalar_holds Known)
set_option maxRecDepth 6000

theorem readyMeter {m d} (B : Mat m d) (z : Coeff d) (rp dst p ops pk : ℕ) (r : Room rp dst p d) :
    let n := width B+zwidth z
    SlideSteps.Fragment chargeCode chargeCells (Ready B z rp dst p ops pk)
      (fun v => Params v rp dst p m d ∧ v 218=(ops : ℤ) ∧ MV.Ledger v (arithmeticFee n) (max pk n)) := by
  intro n
  have rh := r.above; have gap := r.desc; have ez := r.output
  have path := (SlideMemory.queryMeter B z p dst pk (by omega) (by omega)).weaken (P' := Ready B z rp dst p ops pk)
    (by
      intro u h
      simp only [SlideMemory.matrixArgs,SlideMemory.literals,List.cons_append,List.nil_append,SlideMemory.known_cons,
        SlideMemory.known_nil,and_true,reg,scalar_holds,SlideMemory.basis_holds]
      have data : SlideInstall.Data z dst u := by
        rcases h.answer with ⟨zero,_⟩|⟨_,v⟩; omega; exact v
      refine ⟨h.literals.1,h.literals.2.1,h.literals.2.2,h.basis.height,h.basis.columns,h.basis.first,h.basis.pitch,
        SlideWire.fromPairs _ _ _ ?_,h.result,data,h.ledger.1,h.ledger.2⟩
      intro i j; have cell := h.basis.cell i j; rw [show p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) by ring] at cell; exact cell)
    (fun _ h => h)
  apply SlideMemory.sameResult path
  intro u h
  obtain ⟨v,run,fr,bill⟩ := charged B z rp dst p ops pk u h
  exact ⟨v,run,fr,⟨(fr 3 (by decide)).trans h.params.desc,(fr 4 (by decide)).trans h.params.answer,
    (fr 5 (by decide)).trans h.params.src,(fr 6 (by decide)).trans h.params.rows,(fr 7 (by decide)).trans h.params.rank⟩,
    (fr 218 (by decide)).trans h.work,bill⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
