import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterRead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

def meterWrites (fp : ℕ) := Bank ∪ {fp+49,fp+50}
def feeWrites (fp : ℕ) := meterWrites fp ∪ {fp+12,fp+13}

inductive Meter where
  | matrix {m d : ℕ} (ms ds ps p : ℕ) (value : Mat m d)
  | vector {d : ℕ} (ds ps p : ℕ) (value : Coeff d)

def Meter.text : Meter → Text
  | .matrix ms ds ps _ _ => SlideCalls.basisSize ms ds ps
  | .vector ds ps _ _ => SlideCalls.coeffSize ds ps
def Meter.args (fp : ℕ) : Meter → List Slice
  | @Meter.matrix m d ms ds ps p A => params fp ms ds ps m d p ++ [basis p A]
  | @Meter.vector d ds ps p z => [reg 3 fp,field fp ds d,field fp ps p,coeff p z]
def Meter.amount : Meter → ℕ
  | .matrix _ _ _ _ A => width A
  | .vector _ _ _ z => zwidth z
def Meter.high : Meter → Prop
  | .matrix _ _ _ p _ | .vector _ _ p _ => 257<p

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
