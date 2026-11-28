import LinftySVP.Layered.Impl.Build.Machine

/-! A full page per live activation. The parent payload is immutable up to the final return.
The last word before the child belongs to its physical backlink. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose

namespace Ctx
def common (x : Ctx) := wordsB x.a.B ++ gridWords x.d
def base (x : Ctx) := x.w.ptr+x.payload.length+1
def stride (x : Ctx) := page x.a.n x.a.S
def slot (x : Ctx) (i : ℕ) := x.base+i*x.stride
/-- Per-frame vector and list storage starts after all scalar slots. -/
def current (x : Ctx) (i : ℕ) := x.slot i+32
def leftOffset (x : Ctx) (i : ℕ) := x.current i+2*x.a.n
def rightOffset (x : Ctx) (i : ℕ) := x.leftOffset i+2*x.a.n
def marker (x : Ctx) (i : ℕ) := x.rightOffset i+2*x.a.n
def wire (x : Ctx) (i : ℕ) := x.marker i+1
def tail (x : Ctx) (i : ℕ) := x.wire i+x.common.length
def lists (x : Ctx) (i : ℕ) := x.tail i+1

theorem common_length (x : Ctx) : x.common.length = 7+x.a.n+4*(x.a.n*x.a.n) := by
  have v {n} (z : Vec n) : (wordsV z).length = 2*n := by
    simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
  have b {n} (A : RationalBasis n) : (wordsB A).length = 1+2*(n*n) := by
    simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,v]; ring
  simp [common,gridWords,gammaWords,wordsQ,b]; ring

theorem payload_eq (x : Ctx) : x.payload = x.common ++ [((x.k.val : ℕ) : ℤ)] ++ wordsV x.c := rfl
theorem slot_zero (x : Ctx) : x.slot 0 = x.base := by simp [slot]
theorem slot_succ (x : Ctx) (i : ℕ) : x.slot (i+1) = x.slot i+x.stride := by
  simp [slot,Nat.succ_mul,Nat.add_assoc]
theorem child_ptr (x : Ctx) : x.child.ptr = x.slot (x.k.val+1) := by
  simp only [child,childWindow,Window.atOffset,req,Site.spill,slot,base,stride]
private theorem offset_hi (w : Window) (len spill stride : ℕ) : (w.atOffset len spill stride).hi = w.hi := rfl
theorem child_top (x : Ctx) : x.child.hi = x.w.hi :=
  offset_hi x.w x.payload.length (Site.spill x.req) x.stride
theorem base_low (x : Ctx) : x.w.ptr < x.base := by unfold base; omega

theorem child_room (x : Ctx) : x.child.ptr+x.stride ≤ x.w.hi := by
  have high := x.fits.1
  change x.base+(x.k.val+12)*x.stride ≤ _ at high
  rw [child_ptr,slot,Nat.add_mul] 
  rw [Nat.add_mul] at high
  omega

theorem slot_mono (x : Ctx) {i j : ℕ} (h : i ≤ j) : x.slot i ≤ x.slot j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem frame_room (x : Ctx) (i : ℕ) {xs ys : List (Vec x.a.n)}
    (left : xs.length ≤ Lcap x.a.n) (right : ys.length ≤ Lcap x.a.n) :
    x.lists i+(listWords xs).length+(listWords ys).length+1 ≤ x.slot (i+1) := by
  have cap := packet_capacity x.a.n x.a.S
  change _ ≤ x.stride at cap
  have bound := Nat.add_le_add (Nat.mul_le_mul_left (2*x.a.n) left) (Nat.mul_le_mul_left (2*x.a.n) right)
  rw [slot_succ]
  simp only [lists,tail,wire,marker,common_length,rightOffset,leftOffset,current,listWords_length,Nat.add_mul,Nat.mul_assoc,packetPadding] at *
  omega

theorem below_link (x : Ctx) {i : ℕ} (live : i ≤ x.k.val) {xs ys : List (Vec x.a.n)}
    (left : xs.length ≤ Lcap x.a.n) (right : ys.length ≤ Lcap x.a.n) :
    x.lists i+(listWords xs).length+(listWords ys).length ≤ x.child.ptr-1 := by
  have cap := (frame_room x i left right).trans (x.slot_mono (Nat.succ_le_succ live))
  rw [← child_ptr] at cap; omega

theorem scalar_room (x : Ctx) {i : ℕ} (live : i ≤ x.k.val) : x.slot i + 32 < x.child.ptr-1 := by
  have h := below_link x live (xs := []) (ys := []) (Nat.zero_le _) (Nat.zero_le _)
  simp only [lists,tail,wire,marker,rightOffset,leftOffset,current,listWords_length,List.length_nil,Nat.mul_zero] at h
  omega

theorem slot_low (x : Ctx) (i : ℕ) : x.w.ptr < x.slot i :=
  x.base_low.trans_le (Nat.le_add_right ..)
end Ctx

/-- Stored words, including occurrences with identical coordinates, are indexed by position. -/
def Stored (m : Memory) (p : ℕ) (xs : List ℤ) : Prop :=
  ∀ i (hi : i < xs.length), m (p+i) = xs[i]

theorem Stored.keep {p : ℕ} {xs : List ℤ} {m u : Memory} (h : Stored m p xs)
    (eqn : ∀ i, p ≤ i → i < p+xs.length → u i = m i) : Stored u p xs :=
  fun i hi => (eqn _ (by omega) (by omega)).trans (h i hi)

theorem Stored.append {p : ℕ} {xs ys : List ℤ} {m : Memory}
    (left : Stored m p xs) (right : Stored m (p+xs.length) ys) : Stored m p (xs++ys) := by
  intro j hj
  by_cases small : j < xs.length
  · exact (left j small).trans (List.getElem_append_left small).symm
  · have lo : xs.length ≤ j := by omega
    have hi : j-xs.length < ys.length := by simp only [List.length_append] at hj; omega
    rw [List.getElem_append_right lo]
    simpa only [Nat.add_assoc,Nat.add_sub_of_le lo] using right (j-xs.length) hi

/-- Two route flags can be reloaded after the child has used the entire register bank. -/
def leafFlag {n : ℕ} : Top n → ℤ
  | .leaf => 1
  | _ => 0
def shiftFlag {n : ℕ} : Top n → ℤ
  | .fresh => 1
  | _ => 0

/-- The two physical flags for the live top page. Suspended pages retain their own phase. -/
structure AtTop (x : Ctx) (σ : Node x.a.n) (m : Memory) : Prop where
  baseReg : m 0 = x.w.ptr
  parentHead : m x.w.ptr = x.payload.length
  pointer : m x.base = x.slot σ.ctx.length
  leaf : m (x.slot σ.ctx.length+8) = leafFlag σ.top
  shift : m (x.slot σ.ctx.length+9) = shiftFlag σ.top

end LinftySVP.Layered.Main.Impl.Build
