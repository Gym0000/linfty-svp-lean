import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterPrice
import LinftySVP.Layered.Impl.ReduceBasis.MVPickVisit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Selection
open Algorithm Structured Kit ArrayKernel C5 MV

private def meterOut : R := 139

theorem pricedCandidate {d p T X : ℕ} (z : Coeff d) (W ops pk : ℕ) (room : p+d≤T) (cap : 257≤T)
    (aw : T.size≤X) (words : priceWords z W ops pk≤X) :
    FragmentIn (seqs (pricedCoefficient Pick.candidate meterOut)) (priceRegs meterOut)
      (fun v => CoeffAt v p z ∧ v Pick.candidate.val=(p:ℤ) ∧ v rank.val=(d:ℤ) ∧ v wb.val=(W:ℤ) ∧ Literals v ∧ Ledger v ops pk)
      (fun u => Ledger u (ops+arithmeticFee (W+zwidth z)) (max pk (W+zwidth z))) ⟨priceSteps z W ops pk,T,X⟩ :=
  pricedAt Pick.candidate meterOut z W ops pk (by decide) (by decide) (by decide) (by decide) room cap aw words

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Selection
