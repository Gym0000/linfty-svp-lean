import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortContract
import LinftySVP.Layered.Impl.ReduceBasis.TopQueryCharge

/-! Allocations from the original C5 work. Each displayed remainder subtracts
the new provider credit once. The model's query record always carries child.work. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm C5 SlideSteps Preprocessing FasterSVP.GDD26

private theorem positive_width {m d} (B : Mat m d) : 1 ≤ width B := by unfold C5.width; omega

/-- The last shortVia query spends from its post-query debit. This covers
all previously booked outer instructions, including the five meters and head. -/
theorem short_budget {m d k} (o : Oracle) (B : Mat m d) (l : SlideShort.Layout m d k (slide o B k).calls) :
    extra (SlideShort.projected o B k) + (249+SlideShort.suffixCost o B l) ≤ arithmeticFee (SlideShort.measure o B k) := by
  let n := SlideShort.measure o B k
  let H := SlideShort.projected o B k
  let t := n+2
  have hw : width H+zwidth (o H).out ≤ n := by dsimp only [n,H,SlideShort.measure]; omega
  have pos := positive_width B
  have dim : d ≤ n := by dsimp [n,SlideShort.measure,C5.width]; omega
  have high : 3 ≤ t := by dsimp [t,n,SlideShort.measure]; omega
  have cred : extra H ≤ 32*t^8 := by
    rw [extra_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [t]; omega) 8)
  have ask := SlideAsk.overhead_le H (o H).out n hw
  have meters := SlideMemory.listCost (SlideShort.meters l o B) n (by
    intro x hx; rw [show n=((SlideShort.meters l o B).map SlideMemory.Meter.amount).sum from (SlideShort.measured l o B).symm]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) x.amount (List.mem_map_of_mem hx))
  change ((SlideShort.meters l o B).map SlideMemory.Meter.timeBound).sum ≤ 5*(100*t^3) at meters
  change SlideAsk.overhead H (o H).out ≤ 300*t^3 at ask
  have sq : d*d ≤ t*t := Nat.mul_le_mul (by dsimp [t]; omega) (by dsimp [t]; omega)
  have quad : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : d ≤ t^2 := (show d ≤ t by dsimp [t]; omega).trans (Nat.le_self_pow (by decide) _)
  have head : 15+SlideHead.stepFee d ≤ 52*t^3 := by unfold SlideHead.stepFee; nlinarith [Nat.one_le_pow 2 t (by omega)]
  have reserve : 282 ≤ 148*t^3 := by have h := Nat.pow_le_pow_left high 3; norm_num at h; omega
  have scale : 1000 ≤ 32*t^5 := by have h := Nat.pow_le_pow_left high 5; norm_num at h; omega
  have available : 1000*t^3 ≤ 32*t^8 := by
    calc _ ≤ (32*t^5)*t^3 := Nat.mul_le_mul_right _ scale
         _ = _ := by ring
  change extra H + (249+(SlideAsk.overhead H (o H).out+
    (4+(((SlideShort.meters l o B).map SlideMemory.Meter.timeBound).sum+29))+(15+SlideHead.stepFee d))) ≤ 64*t^8
  omega

theorem short_balance {m d k} (o : Oracle) (B : Mat m d) (l : SlideShort.Layout m d k (slide o B k).calls) :
    let H := SlideShort.projected o B k
    let debit := arithmeticFee (SlideShort.measure o B k)
    let booked := 249+SlideShort.suffixCost o B l
    (slide o B k).work + ((query o H).work + extra H) + booked + (debit-(extra H+booked)) =
      (shortVia o B k).work := by
  intro H debit booked
  have room : extra H+booked ≤ debit := short_budget o B l
  have model := SlideAsk.short_split o B k
  change SlideAsk.overhead H (o H).out ≤ debit ∧
    (slide o B k).work+((query o H).work+SlideAsk.overhead H (o H).out)+
      (debit-SlideAsk.overhead H (o H).out)=(shortVia o B k).work at model
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
