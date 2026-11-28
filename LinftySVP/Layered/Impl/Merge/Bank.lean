import LinftySVP.Layered.Impl.Merge.Window
import LinftySVP.Layered.Impl.Merge.GuardBranches

/-! Static bank values, the permitted width of every register spilled to a
child, and the original packet form the interface between consecutive reports. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Bank
open Algorithm Structured Kit Model
open Machine (Reg)

def slots : Finset ℕ := {12,13,14,15,40,41,42,43,45,46,47,48,49,50,51,52,53,54,57,58,59,60,61,62,64}
def value (A : Instance) : ℕ → ℤ
  | 12 => 0 | 13 => 1 | 14 => 2 | 15 => 3 | 40 => A.n | 41 => (2*A.n : ℕ)
  | 42 => A.C | 43 => Lcap A.n | 45 => overhead A.n A.a.S
  | 46 => setupFee A.n A.a.S A.xs.length A.ys.length | 47 => attempts A.n A.a.S
  | 48 => (q A.n).num.natAbs | 49 => (q A.n).den | 50 => Nat.clog 2 (q A.n).den
  | 51 => A.r.num | 52 => A.r.den | 53 => A.R.num | 54 => A.R.den
  | 57 => A.right | 58 => A.ys.length | 59 => A.base | 60 => A.offsets | 61 => A.ids | 62 => A.output | 64 => A.child.ptr
  | _ => 0
def Pins (A : Instance) (m : Memory) := ∀ i ∈ slots, m i = value A i
def Widths (w : Window) (m : Memory) := ∀ r ∈ Machine.savedRegs, bits (m r.val) ≤ (w.env 0).width

structure Live (A : Instance) (m : Memory) : Prop where
  packet : PacketData A.w A.req.payload m
  pins : Pins A m
  widths : Widths A.w m

theorem pins_keep {A : Instance} {m z : Memory} (pins : Pins A m) {d : Finset ℕ} (f : SameOutside d m z)
    (dis : Disjoint slots d) : Pins A z := fun i hi => (f i (Finset.disjoint_left.mp dis hi)).trans (pins i hi)

theorem widths_keep {w : Window} {m z : Memory} (h : Widths w m) {d : Finset ℕ} (f : SameOutside d m z)
    (written : ∀ r ∈ Machine.savedRegs, r.val ∈ d → bits (z r.val) ≤ (w.env 0).width) : Widths w z := by
  intro r hr; by_cases ch : r.val ∈ d
  · exact written r hr ch
  · rw [f _ ch]; exact h r hr

theorem pins_start {A : Instance} {m : Memory} (s : NonemptyStart.Output A.a A.w A.d A.level A.xs A.ys m) :
    Pins A m := by
  intro i hi
  simp only [slots,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact s.lists.radii.zero | exact s.lists.radii.one | exact s.two | exact s.three | exact s.dimension
    | exact s.lists.stride | exact s.capacity | exact s.listCap | exact s.price.fee | exact s.lists.fee
    | exact s.price.trials | exact s.price.coin.num | exact s.price.coin.den | exact s.price.coin.bits
    | exact s.lists.radii.num | exact s.lists.radii.den | exact s.lists.radii.bigNum | exact s.lists.radii.bigDen
    | exact s.lists.right | exact s.lists.rightCount | exact s.addresses.layer | exact s.addresses.starts
    | exact s.addresses.ids | exact s.addresses.out | skip
  change m 64 = (A.child.ptr : ℤ)
  simpa only [Instance.child,childWindow,Window.atOffset,Nat.one_mul,Instance.req,Frame.start] using s.addresses.child

theorem radii {A m} (s : Pins A m) : Geometry.Radii m A.r A.R :=
  ⟨s 12 (by decide),s 13 (by decide),s 51 (by decide),s 52 (by decide),s 53 (by decide),s 54 (by decide)⟩

theorem seek {A m} (s : Pins A m) (fit : A.base+A.C ≤ A.w.hi) :
    Seek.Fixed A.w (n := A.n) A.R A.base m :=
  ⟨⟨s 12 (by decide),s 13 (by decide),s 14 (by decide),s 15 (by decide),s 53 (by decide),s 54 (by decide)⟩,
   s 40 (by decide),s 41 (by decide),s 59 (by decide),by have := A.w.above; dsimp [Instance.base,Instance.b,Frame.start]; omega,fit⟩

theorem lookup {A m} (s : Pins A m) (rank key : ℕ) (ir : m 69 = rank) (kb : m 67 = key) :
    Lookup.Entry A.arena m A.n A.base rank key := ⟨s 12 (by decide),s 13 (by decide),s 15 (by decide),
      s 40 (by decide),s 41 (by decide),s 42 (by decide),s 57 (by decide),s 59 (by decide),s 60 (by decide),
      s 61 (by decide),kb,ir⟩

private theorem natWord (n W : ℕ) (h : n.size ≤ W) : bits (n : ℤ) ≤ W := h

private theorem big (a : Input) : 6*a.n+1 ≤ Scalar.base a := by unfold Scalar.base; omega

private theorem word_env (A : Instance) (sz : A.size) :
    Implementation.ClosureThreshold.width A.n A.a.S ≤ (A.w.env 0).width :=
  ((Nat.le_add_right _ 2).trans (Scalar.threshold A.a)).trans
    ((Nat.one_mul (Scalar.base A.a)) ▸ Scalar.room A.a sz (n := 0) (by decide))

private theorem slot_width (A : Instance) {red} (h : A.callable red) (sz : A.size) :
    ∀ i ∈ slots, bits (value A i) ≤ (A.w.env 0).width := by
  have ls := A.req.listsFit_of_domain red h.1
  obtain ⟨hi,l,rl,endRows,spill,arena,upper⟩ := A.split sz ls.2
  have capRoom := A.child_fit sz
  have page := A.addresses 0 ls.2 (Nat.zero_le _)
  simp only [Nat.mul_zero,Nat.add_zero] at page
  have wp := A.w.above
  have price := Implementation.ClosureThreshold.widths A.n A.a.S
  have general : Implementation.ClosureThreshold.width A.n A.a.S ≤ Scalar.base A.a :=
    (Nat.le_add_right _ 2).trans (Scalar.threshold A.a)
  have base : Scalar.base A.a ≤ (A.w.env 0).width := by simpa using Scalar.room A.a sz (n := 0) (by decide)
  have normal := general.trans base
  have op := WireFacts.wide A.a sz
  have dom := WireFacts.scale h.1
  have coords := (WireFacts.payload_width h.2).1
  have r := WireFacts.radius_size A.a A.d.ell A.level (by omega) coords.1 coords.2
  have R := WireFacts.radius_size A.a A.d.ell (A.level+1) (by omega) coords.1 coords.2
  have dBound : (q A.n).den ≤ Tariff.denominator A.n := by rw [(Tariff.reduced _).2]; exact Nat.div_le_self .. 
  have dW := (Nat.size_le_size dBound).trans ((Tariff.den_size A.a).trans base)
  have numW : (q A.n).num.natAbs.size ≤ (A.w.env 0).width := by
    rw [(Tariff.reduced _).1]
    have under := Nat.size_le_size (q_numerator_bound A.n)
    rw [Nat.size_pow] at under
    have le := big A.a
    exact (Nat.size_le_size (Nat.div_le_self ..)).trans (under.trans (le.trans base))
  have logW : (Nat.clog 2 (q A.n).den).size ≤ (A.w.env 0).width := by
    rw [← Tariff.log_pred _ (q A.n).den_pos]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((Nat.size_le_size (Nat.sub_le ..)).trans dW)
  have sFee := (Nat.size_le_size (setupFee_le ls.1 ls.2 (S := A.a.S))).trans (price.workCap.trans normal)
  have interior : A.offsets+A.C ≤ A.w.hi ∧ A.ids+A.ys.length ≤ A.w.hi ∧ A.right+A.ys.length*(2*A.n) ≤ A.w.hi ∧ 2*A.n ≤ A.w.hi :=
    ⟨arena.2.1,arena.2.2.2.1,arena.2.2.2.2.1,arena.2.2.2.2.2⟩
  have dr : A.child.ptr ≤ A.w.hi := (Nat.le_add_right _ 4).trans capRoom.2.2
  have ip : A.ids ≤ A.output := Nat.le_add_right ..
  have dd {i : ℕ} (le : i ≤ A.w.hi) := Rank.address_word A.w le
  have threeRoom : 3 ≤ A.w.hi := by omega
  intro i hi'
  simp only [slots,Finset.mem_insert,Finset.mem_singleton] at hi'
  rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [value]
  · exact Nat.zero_le _
  · exact dd (show 1 ≤ A.w.hi by omega)
  · exact dd (show 2 ≤ A.w.hi by omega)
  · exact dd threeRoom
  · apply natWord; exact price.dimension.trans normal
  · apply natWord; exact dd interior.2.2.2
  · exact dd (show A.C ≤ A.w.hi by omega)
  · apply natWord; exact price.listCap.trans normal
  · apply natWord; exact price.price.trans normal
  · apply natWord; exact sFee
  · apply natWord; exact price.attemptCap.trans normal
  · apply natWord; exact numW
  · apply natWord; exact dW
  · apply natWord; exact logW
  · apply natWord; exact r.1.trans (by omega)
  · apply natWord; exact r.2.trans (by omega)
  · apply natWord; exact R.1.trans (by omega)
  · apply natWord; exact R.2.trans (by omega)
  · exact dd (show A.right ≤ A.w.hi by omega)
  · exact dd (show A.ys.length ≤ A.w.hi by omega)
  · exact dd ((Nat.le_add_right ..).trans upper)
  · exact dd (show A.offsets ≤ A.w.hi by omega)
  · exact dd (show A.ids ≤ A.w.hi by omega)
  · exact dd (page.le.trans dr)
  · exact dd dr

theorem start {A : Instance} {red m} (h : A.callable red) (sz : A.size)
    (s : NonemptyStart.Output A.a A.w A.d A.level A.xs A.ys m) : Live A m := by
  have pin := pins_start s
  refine ⟨s.packet,pin,?_⟩
  intro r hr
  by_cases fixed : r.val ∈ slots
  · rw [pin _ fixed]; exact slot_width A h sz _ fixed
  have dynamic : r.val ∈ ({44,55,56,63,65,66,67,68,69,70}:Finset ℕ) := by
    have set : (Machine.savedRegs.map Fin.val).toFinset ⊆ slots ∪ {44,55,56,63,65,66,67,68,69,70} := by decide
    exact (Finset.mem_union.mp (set (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)))).resolve_left fixed
  by_cases clear : r.val ∈ ({63,66,67,68,69,70}:Finset ℕ)
  · rw [s.clear _ clear]; exact Nat.zero_le _
  have dom := A.req.listsFit_of_domain red h.1
  have sep := A.split sz dom.2
  have fit := sep.2.2.2.2.2.1
  have pos : 1 ≤ A.n := A.a.valid.1
  have rightFit : A.right + A.ys.length*(2*A.n) ≤ A.w.hi := fit.2.2.2.2.1
  have lr : A.left+2*A.n*A.xs.length ≤ A.right := sep.2.2.1
  have szL : A.xs.length ≤ A.w.hi := by
    have le := Nat.le_mul_of_pos_left A.xs.length (show 0<2*A.n by omega)
    omega
  have small : r.val = 44 ∨ r.val = 55 ∨ r.val = 56 ∨ r.val = 65 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at dynamic clear; omega
  rcases small with a|a|a|a <;> rw [a]
  · rw [s.price.budget]
    exact natWord _ _ ((Implementation.ClosureThreshold.Wmax_width A.n A.a.S).trans (word_env A sz))
  · rw [s.lists.left]; exact Rank.address_word A.w (by change A.left ≤ _; omega)
  · rw [s.lists.leftCount]; exact Rank.address_word A.w szL
  · rw [s.phase]; exact Rank.address_word A.w (by have := s.packet.room; have := A.w.above; omega : 1 ≤ A.w.hi)

end LinftySVP.Layered.Main.Impl.Merge.Bank
