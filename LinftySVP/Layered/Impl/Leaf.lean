import LinftySVP.Layered.Impl.Leaf.Draw
import LinftySVP.Layered.Impl.Leaf.Model
import LinftySVP.Layered.Impl.Leaf.Proposal
import LinftySVP.Layered.Impl.Leaf.Start
import LinftySVP.Layered.Impl.Leaf.LimitCall
import LinftySVP.Layered.Impl.Leaf.Next
import LinftySVP.Layered.Impl.Leaf.End
import LinftySVP.Layered.Proofs.ListWordsBound

/-! Implemented fragments of C7, together with the capacity and word bounds
used when opening the result packet. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf

open Algorithm Structured Model

abbrev leafNext : Text := Next.code

end LinftySVP.Layered.Main.Impl.Leaf
