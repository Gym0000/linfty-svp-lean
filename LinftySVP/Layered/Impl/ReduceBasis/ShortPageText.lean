import LinftySVP.Layered.Impl.ReduceBasis.ShortPageResources

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV
open SlideShort

def suffixText (s : SlideOracleV2.Interface (@exactMV)) : Text :=
  seqs (projectTexts++[SlideAskV2.ask s 0 5 20 21,meterText]++headTexts)

theorem short_text (s : SlideOracleV2.Interface (@exactMV)) :
    MV.ChildText.short s.code = SlideLink.before openingTexts
      (.seq (SlideSelectedV2.called s) (suffixText s)) := rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
