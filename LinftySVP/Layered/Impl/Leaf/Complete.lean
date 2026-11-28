import LinftySVP.Layered.Impl.Leaf.Certificate
import LinftySVP.Layered.Impl.Leaf.MeasuredFee
import LinftySVP.Layered.Impl.Build.Stops
import LinftySVP.Layered.Main.Obligations

/-! The measured returning law agrees with the uniform leaf certificate
on each live entry. Charge, distribution and all prefixes therefore use
the same physical stopping law. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf

open Algorithm Structured Model Kit
open private Certificate.port Certificate.getEntry Certificate.onLeaf
  from LinftySVP.Layered.Impl.Leaf.Certificate

abbrev Installed := Returning.Installed

abbrev localCertificate := Certificate.localCertificate

abbrev certificate := Certificate.certificate

theorem pays (s : Image) (installed : Installed s) {r : Reduction} (spec : ReductionSpec r)
    {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (avail : s.available r (Request.leaf d c) w) : Certificate.Pays s installed avail := by
  apply Certificate.pays_of_cost s installed
  intro L _ st entry live placed u hit
  let x := Certificate.getEntry entry
  have node := avail.1.2.1
  have words := avail.1.2.2
  let measured := MeasuredRun.execute s installed x.1 x.2 node spec words
  let original := (Certificate.onLeaf s installed avail).exec
  have h₂ := Compose.StopsAt.ofReturning measured.exec st rfl live
  have h := Compose.StopsAt.unique (Compose.StopsAt.ofReturning original st entry live) h₂
  exact (measured.time L st rfl live placed u (h ▸ hit)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (MeasuredFee.fuel node spec words)) _)

end LinftySVP.Layered.Main.Impl.Leaf
