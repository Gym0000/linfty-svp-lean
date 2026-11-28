import LinftySVP.Layered.Impl.ReduceBasis.ArrayAudit
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame

/-! A checked instruction trace for the compact MV13 buffers. Each access
must read an initialized word. Every write, including an indirect store and
the compiler's control transfers, is confined to the specified area. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MVTrace
open Algorithm Structured Kit ArrayKernel
open ArrayAudit (Words facts facts_insert)

structure Area where
  lo : ℕ
  hi : ℕ

def Area.cells (a : Area) := Finset.Ico 10 257 ∪ Finset.Ico a.lo a.hi

variable {area : Area}

end LinftySVP.Layered.Main.Impl.ReduceBasis.MVTrace
