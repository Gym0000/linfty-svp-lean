import LinftySVP.Layered.Impl.Prime.Original

/-! C3 computes the parameters from the original rational matrix and scale.
Its bounded candidate and Miller–Rabin loops return the frozen primeSearch
law on the caller's packet. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

private def certified (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input)
    (w : Window) (q : Request a .prime) (hc : s.available r q w) :
    {c : Certificate code (Main.protocol r sm a w q) // ∀ L, Contract c w L} := by
  cases q with
  | prime ell =>
    have scale := hc.1.2.1
    exact rowOfPreparation r sm a ell w scale (preparation_paths a ell w scale hc.1.2.2)

def localCertificate (s : Image) : CodeCert s .prime code :=
  fun r sm a w q hc => (certified s r sm a w q hc).1

def certificate (s : Image) (part : s.part .prime = code) : SlotCert s .prime :=
  install part (localCertificate s)

end LinftySVP.Layered.Main.Impl.Prime
