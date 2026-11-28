import LinftySVP.Layered.Impl.Terminal.Charge
import LinftySVP.Layered.Impl.Terminal.HeavyBuilder

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Model Heavy.Builder

def scanReserve (n : ℕ) := 1000*(n+1)

theorem reserve_small (n S : ℕ) : 16*scanReserve n ≤ overhead n S := by
  have pow := Nat.le_self_pow (by decide : 128 ≠ 0) (n+S+1)
  change 16*(1000*(n+1)) ≤ 10^60*(n+S+1)^128
  omega

theorem setup_light_price (n S l r : ℕ) :
    27+guardCost+25+61+(12*n+73)+7+(l*r+l)*(12*n+73) ≤ (1+l*r)*overhead n S + l*scanReserve n := by
  have rate := reserve_small n S
  have first : 12*n+73 ≤ overhead n S := by unfold scanReserve at rate; omega
  have pairs := Nat.mul_le_mul_left (l*r) first
  have rows := Nat.mul_le_mul_left l (by unfold scanReserve; omega : 12*n+73 ≤ scanReserve n)
  have g : guardCost=85 := by decide
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,g]
  unfold scanReserve at rate; omega

theorem setup_heavy_price (n S l r : ℕ) :
    27+guardCost+(stageSteps n r+27)+61+(12*n+73)+7+l*(12*n+73) ≤ (1+2^n+l+r)*overhead n S := by
  have rate := reserve_small n S
  have base : 1000*(n+2) ≤ overhead n S := by unfold scanReserve at rate; omega
  have lim := Nat.mul_le_mul_left (1+2^n+l+r) base
  have g : guardCost=85 := by decide
  rw [g]
  apply le_trans _ lim
  change 27+85+(8+(6*2^n+3)+13+(15*r+3)+7+(9*2^n+3)+11+(18*r+3)+6+(9*2^n+3)+4+((31*2^n+17)*n+3)+27)+61+
    (12*n+73)+7+l*(12*n+73) ≤ _
  ring_nf; omega

end LinftySVP.Layered.Main.Impl.Terminal
