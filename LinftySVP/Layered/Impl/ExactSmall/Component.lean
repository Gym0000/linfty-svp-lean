import LinftySVP.Layered.Impl.ExactSmall.FixedRankOne

/-! Public slot names. The remaining general-rank prerequisite is the
single physical LLL pass of Fixed.pass. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Kit

def code : Text := Fixed.code

def localCertificate (s : Image) (passes : LLL.Pass s.cutoff.value Fixed.pass) : CodeCert s .exactSmall code :=
  WithLLL.localCertificate s (LLL.contract passes)

def certificate (s : Image) (part : s.part .exactSmall = code) (passes : LLL.Pass s.cutoff.value Fixed.pass) :
    SlotCert s .exactSmall := install part (localCertificate s passes)

end LinftySVP.Layered.Main.Impl.ExactSmall
