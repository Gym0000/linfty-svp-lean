import LinftySVP.Layered.Impl.ReduceBasis.ShortPageAskFrame
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageQueries
import LinftySVP.Layered.Impl.ReduceBasis.TopFillQuery

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideAsk
open private SlideAskV2.payOracle from LinftySVP.Layered.Impl.ReduceBasis.SlideAskV2
open private SlideQueryV2.afterProvider from LinftySVP.Layered.Impl.ReduceBasis.SlideQueryV2

theorem queryInParent {m d} (s : SlideOracleV2.Interface (@exactMV)) (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (a : Input) (fp rp dst p : ℕ)
    (room : SlideQuery.Room rp dst p d) (child : ChildFits s a fp p B) (w : Window)
    (fit : (Placements.pageBudget a fp 0).fits w) (top : p+2*(m*d)<w.hi)
    (mb : m<w.hi) (db : d<w.hi) (qw : (query (@exactMV) B).work.size ≤ (w.env 0).width)
    (words : ∀ i j, Rational.Width (B i j) (w.env 0).width)
    (vec : ∀ i, bits ((exactMV B).out i) ≤ (w.env 0).width) :
    Top.PRule w (SlideQueryV2.code s) (SlideQueryV2.area s rp dst p B)
      (callRegs rp dst p m d++(rankRegs p m d++[SlideMemory.basis p B])) (rawResult (@exactMV) B rp dst p)
      ((query (@exactMV) B).work+SlideOracleV2.extra B+SlideQuery.overhead B (exactMV B).out) := by
  apply recoverPaid (SlideAskV2.payOracle (@exactMV) s B ad rp dst p room)
  intro u hu
  obtain ⟨params,base⟩ := (known_append _ _ _).mp hu
  simp only [callRegs,known_cons,known_nil,and_true,reg,scalar_holds] at params
  have par : SlideQuery.Params u rp dst p m d :=
    ⟨params.1,params.2.1,params.2.2.1,params.2.2.2.1,params.2.2.2.2⟩
  have seed := ranked B p base
  obtain ⟨v,i,st,_,borrow⟩ := provider_borrow s B ad (by (have := room.above; have := room.desc; have := room.output; omega)) child w fit u seed
  obtain ⟨b,ref⟩ := SlideQueryV2.afterProvider (@exactMV) s B ad rp dst p room
  obtain ⟨v',_,other,_,_,⟨src,returned⟩⟩ := ref b.window b.fits_window u ⟨par,seed⟩
  obtain rfl : v=v' := uniqueMemory st other
  have stop : src.val.val=0 ∨ src.val.val+d ≤ w.hi := by
    have ptr := returned.2.2.1
    rcases borrow with h|⟨q,h,_,endq⟩
    · left; change v 146=0 at h; change v 146=(src.val.val : ℤ) at ptr; omega
    · right; change v 146=(q : ℤ) at h; change v 146=(src.val.val : ℤ) at ptr
      have bound := endq.trans fit.1
      omega
  let z := (exactMV B).out
  let n := width B+zwidth z
  let fee := arithmeticFee n
  have eq : (query (@exactMV) B).work=fee+(exactMV B).work := by simp [query,Run.work,fee,n,z]
  have small : n ≤ fee := Top.FillPeak.arithmeticGood n ()
  have sizes {x : ℕ} (h : x ≤ (query (@exactMV) B).work) := (Nat.size_le_size h).trans qw
  have wo := sizes (show (exactMV B).work ≤ _ by omega)
  obtain ⟨z',j,last,_,_,_⟩ := Top.fillQueryWrapperP w B z rp dst p src.val.val (exactMV B).work (exactMV B).peak
    room top.le (by omega) mb db (src.property) stop
    (sizes (by dsimp [n] at small; omega)) (sizes (by dsimp [n] at small; omega))
    (sizes (show n ≤ _ by omega)) (sizes (show fee ≤ _ by omega)) wo ((Nat.size_le_size (Top.FillPeak.exactGood B)).trans wo)
    (fun i j => ⟨(words i j).num,(words i j).den⟩) vec v returned
  exact ⟨z',i+j,st.seq last⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
