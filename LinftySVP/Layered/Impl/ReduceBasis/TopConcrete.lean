import LinftySVP.Layered.Impl.ReduceBasis.MVConditionProgram
import LinftySVP.Layered.Impl.ReduceBasis.TopOpen
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallLayout
import LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost
import LinftySVP.Layered.Impl.ReduceBasis.TopFinish
import LinftySVP.Layered.Impl.ReduceBasis.MVTrace
import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical
import LinftySVP.Layered.Impl.ReduceBasis.BasisPacket
import LinftySVP.Layered.Impl.ReduceBasis.TopSelection
import LinftySVP.Layered.Assembly.Integrated4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Model Kit C5 Assembly

/-- The fixed text published for the raw exact oracle. All conditioner
calls inside it use the actual basic mapped-SVP code. -/
def exactText : Text := MV.ConditionProgram.exactText MV.Mapped.basicCode

private def queryWith (t : Text) : Text := .seq t (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode))

/-- The concrete C5 part, with no provider, input, dimension, or proof
argument. The short branch is the upstream fixed program specialized on
the very same exact text as the small-suffix query. -/
def reduceBasis : Text := Top.kernel (queryWith exactText) (MV.ChildText.short exactText)

abbrev concreteImage := image₄ (PendingCode₄.mk reduceBasis)

end LinftySVP.Layered.Main.Impl.ReduceBasis
