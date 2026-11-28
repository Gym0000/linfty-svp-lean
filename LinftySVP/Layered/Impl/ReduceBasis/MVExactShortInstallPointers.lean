import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallAddressesV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceAssembly

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel SlideMemory

theorem installFixed {m d} (l : SlidePlacedInstall.Layout m d) (a : SlidePort.Args m d)
    (rp wp cnt : ℕ) (pos : 0 < d) : sourceFixed SlideProgram.install (Known (SlidePlacedInstall.inputs l a rp wp cnt)) := by
  intro u pre j bound x reach live i fetch
  have addr := visitInstallAddresses l a rp wp cnt pos pre j bound x reach live i fetch
  have det := List.all_eq_true.mp VisitRanges.quiet i (List.mem_of_getElem? fetch)
  cases i with
  | load _ p =>
    change 258 ≤ x.mem p at addr
    exact ConditionBank.high (by omega)
  | store p _ =>
    have above : 258 ≤ x.mem p := addr.1
    exact ConditionBank.high (by omega)
  | randBit _ | halt => contradiction
  | _ => trivial

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
