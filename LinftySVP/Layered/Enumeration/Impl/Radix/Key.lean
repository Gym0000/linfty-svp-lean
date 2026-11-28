import LinftySVP.Layered.Enumeration.Impl.Radix.Setup

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input ctl)
open Main.Impl.Kit
open Main.Impl.Terminal.Packet (Stored)

set_option linter.unusedSimpArgs false

def shiftedDigit (H : ℕ) (z : ℤ) := (z + (2 : ℤ)^H).toNat
def appendDigit (H : ℕ) (k : ℕ) (z : ℤ) := k*2^(H+2) + shiftedDigit H z

theorem shiftedDigit_bounds {H : ℕ} {z : ℤ} (hz : bits z ≤ H) :
    (shiftedDigit H z : ℤ) = z+(2 : ℤ)^H ∧ shiftedDigit H z < 2^(H+2) := by
  have habsz : |z| < (2 : ℤ)^H := by rw [← Int.natCast_natAbs]; exact_mod_cast Nat.size_le.mp hz
  obtain ⟨lo,hi⟩ := abs_lt.mp habsz
  have d := Int.toNat_of_nonneg (show 0 ≤ z+(2 : ℤ)^H by omega)
  refine ⟨d, by exact_mod_cast d.trans_lt (show z+(2 : ℤ)^H < (2 : ℤ)^(H+2) by rw [pow_add]; norm_num; omega)⟩

private theorem appendDigit_bound {H done k : ℕ} {z : ℤ} (hk : k < 2^(done*(H+2)))
    (hz : bits z ≤ H) : appendDigit H k z < 2^((done+1)*(H+2)) := by
  have digit := (shiftedDigit_bounds hz).2
  have mult := Nat.mul_le_mul_right (2^(H+2)) (show k+1 ≤ 2^(done*(H+2)) from hk)
  rw [Nat.add_mul,one_mul] at mult; rw [Nat.add_mul,one_mul,pow_add]; unfold appendDigit; omega

def keyRegisters : Finset ℕ := {30,31,32,33,256}

structure KeyCursor (p : Prices) (a : Input) (m : Memory) (addr left acc : ℕ) : Prop where
  one : m 6 = 1
  shift : m 28 = ((2^p.coordinate.atInput a : ℕ) : ℤ)
  radix : m 29 = ((2^(p.coordinate.atInput a+2) : ℕ) : ℤ)
  ptr : m 30 = addr
  count : m 31 = left
  key : m 32 = acc

private theorem cursor_control {p : Prices} {a : Input} {m : Memory} {addr left acc : ℕ}
    (c : KeyCursor p a m addr left acc) : KeyCursor p a (m.update ctl 1) addr left acc := by
  obtain ⟨one,h,b,ptr,left,key⟩ := c
  constructor <;> simpa [Finsupp.update_apply,show ctl=256 by rfl]

private theorem digit_path {p : Prices} {a : Input} {m : Memory} {addr left acc done : ℕ} {z : ℤ}
    (lo : 264 < addr) (hi : addr < (p.window a).hi) (hd : done+1 ≤ a.n)
    (hl : left+1 ≤ a.n) (accLt : acc < 2^(done*(p.coordinate.atInput a+2)))
    (read : m addr = z) (word : bits z ≤ p.coordinate.atInput a)
    (banked : KeyCursor p a m addr (left+1) acc) :
    let u := evalBlock keyDigitOps m
    Steps (p.window a) (block keyDigitOps) m u 6 ∧ SameOutside keyRegisters m u ∧
    KeyCursor p a u (addr+1) left (appendDigit (p.coordinate.atInput a) acc z) := by
  let W := p.window a; let H := p.coordinate.atInput a
  have ctlHi := window_low p a; have hw := key_width p a; have hbase := keyWidth_ge_H p a
  have leftWidth := nat_width_of_le hl (p.handle_bits_zero a (z := a.n) (by simp [Prices.handle]))
  have oneWidth := literal_width p a (i := 1) (by decide)
  have addrWidth := Write.addrWidth W hi.le
  have shiftWidth := pow_width p a (k := H) (by omega)
  have baseWidth := pow_width p a (k := H+2) hbase
  have castDigit : (shiftedDigit H z : ℤ) = z+((2^H : ℕ) : ℤ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (shiftedDigit_bounds word).1
  have digitWidth : bits (z+((2^H : ℕ) : ℤ)) ≤ (W.env 0).width :=
    castDigit ▸ width_pow_bound p a ((shiftedDigit_bounds word).2.le.trans (Nat.pow_le_pow_right (by decide) hbase))
  have coordWidth : bits z ≤ (W.env 0).width :=
    word.trans ((Nat.le_add_right _ 2).trans (hbase.trans ((Nat.le_add_right _ 3).trans hw)))
  have full : (done+1)*(H+2) ≤ p.keyWidth a := Nat.mul_le_mul_right _ hd
  have accWidth := width_pow_bound p a (accLt.le.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_right _ (Nat.le_succ done)).trans full)))
  have prodWidth : bits ((acc : ℤ)*((2^(H+2) : ℕ) : ℤ)) ≤ (W.env 0).width := by
    rw [← Int.natCast_mul]
    exact width_pow_bound p a ((Nat.le_add_right ..).trans
      ((appendDigit_bound accLt word).le.trans (Nat.pow_le_pow_right (by decide) full)))
  have dec : ((left+1 : ℕ) : ℤ)-1 = left := by omega
  have next : (addr : ℤ)+1 = (addr+1 : ℕ) := by omega
  obtain ⟨one,shift,radix,ptr,count,key⟩ := banked
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := keyDigitOps) (by unfold keyDigitOps keyRegisters; ram_eval),?_⟩
  · ram_step [keyDigitOps,one,shift,radix,ptr,count,key,read,coordWidth,oneWidth,
      leftWidth,addrWidth,shiftWidth,baseWidth,digitWidth,accWidth,prodWidth]
  · constructor <;> ram_step [keyDigitOps,one,shift,radix,ptr,count,key,read,dec,next]
    change (acc : ℤ)*((2^(H+2) : ℕ) : ℤ) + (z+((2^H : ℕ) : ℤ)) = _
    rw [← castDigit,← Int.natCast_mul,← Int.natCast_add]; rfl

theorem key_loop {p : Prices} {a : Input} (xs : List ℤ) {m : Memory} {addr done acc : ℕ}
    (lo : 264 < addr) (hi : addr+xs.length ≤ (p.window a).hi)
    (length : done+xs.length ≤ a.n) (accLt : acc < 2^(done*(p.coordinate.atInput a+2)))
    (data : Stored m addr xs) (words : ∀ z ∈ xs, bits z ≤ p.coordinate.atInput a)
    (banked : KeyCursor p a m addr xs.length acc) :
    ∃ u k, Steps (p.window a) (.whilePos 31 (block keyDigitOps)) m u k ∧
      k ≤ 9*xs.length+3 ∧ SameOutside keyRegisters m u ∧
      u 32 = (xs.foldl (appendDigit (p.coordinate.atInput a)) acc : ℕ) := by
  have hctl : ctl < (p.window a).hi := (by decide : 256 ≤ 264).trans_lt (window_low p a)
  have nWord : bits (a.n : ℤ) ≤ ((p.window a).env 0).width := p.handle_bits_zero a (by simp [Prices.handle])
  have guard : bits (m 31) ≤ ((p.window a).env 0).width := banked.count ▸ nat_width_of_le (by omega) nWord
  induction xs generalizing m addr done acc with
  | nil =>
    exact ⟨_,3,Steps.whileDone (r := 31) (by change ¬0 < m 31; rw [banked.count]; decide) hctl guard,by simp,
      (SameOutside.refl keyRegisters m).update (by decide) _,(cursor_control banked).key⟩
  | cons z xs ih =>
    have hz := words z (by simp)
    simp only [List.length_cons] at length hi
    obtain ⟨step,frame,next⟩ := digit_path lo (by omega) (by omega) (by omega) accLt
      (Main.Impl.Terminal.Packet.head data) hz banked
    let t := (evalBlock keyDigitOps m).update ctl 1
    have keep : SameOutside keyRegisters m t := frame.update (by decide) _
    have rest : Stored t (addr+1) xs := fun i hi =>
      (keep (addr+1+i) (by simp [keyRegisters]; omega)).trans
        (by simpa [Nat.add_assoc,Nat.add_comm 1 i] using (data (i+1) (by simpa using hi)).trans (List.getElem_cons_succ ..))
    have c := cursor_control next
    obtain ⟨u,k,run,paid,f,end_⟩ := ih (m := t) (addr := addr+1) (done := done+1)
      (by omega) (by omega) (by omega) (appendDigit_bound accLt hz) rest (fun z h => words z (by simp [h])) c
      (c.count ▸ nat_width_of_le (by omega) nWord)
    exact ⟨u,_,Steps.whileMore (r := 31) (by change 0 < m 31; rw [banked.count]; simp) hctl guard step run,by simp; omega,keep.trans f,end_⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
