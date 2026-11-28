import LinftySVP.Layered.Impl.Basic.Layout
import LinftySVP.Layered.Impl.AdaptersReadback

/-! Static facts of one basic entry: the frozen child window, the seven call
contracts and word bounds supplied by the obligation, and the sizes of the
words kept in the spill page. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)

theorem atOffset_ptr (w : Window) (len spill stride : ℕ) :
    (w.atOffset len spill stride).ptr = w.ptr+len+1+spill*stride := rfl

theorem atOffset_hi (w : Window) (len spill stride : ℕ) :
    (w.atOffset len spill stride).hi = w.hi := rfl

/-- The frozen child window of every basic call site. -/
def kid (a : Input) (w : Window) : Window := childWindow (.basic : Request a .basic) w 1

theorem kid_geometry (a : Input) (w : Window) :
    Geometry w (kid a w) (seeded a) (page a.n a.S) := by
  constructor
  · have h := atOffset_ptr w (seeded a).length 1 (page a.n a.S)
    rw [Nat.one_mul] at h
    exact h
  · exact atOffset_hi w _ _ _

/-- Everything the obligation supplies at one entry and one placement limit. -/
structure Ctx (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input)
    (w : Window) (k : Charges) (L : ℕ) : Prop where
  avail : s.available r (.basic : Request a .basic) w
  fit : sized w a (treeDepth a.n+20) (seeded a)
  limit : s.limit ≤ L
  paths : Paths s a w (kid a w) k
  gammaWords : GammaWordsBound
  reducedWords : ReducedWordsBound r
  nodeWords : NodeWordsBound r
  listWords : ListWordsBound r
  prime : s.CallAt r sm .prime
  gamma : s.CallAt r sm .gamma
  preprocess : s.CallAt r sm .preprocess
  root : s.CallAt r sm .root
  firstTree : s.CallAt r sm .firstTree
  secondTree : s.CallAt r sm .secondTree
  terminal : s.CallAt r sm .terminal

variable {s : Image} {r : Reduction} {sm : SmallSolution s.cutoff.value} {a : Input} {w : Window}
  {k : Charges} {L : ℕ}

theorem Ctx.wide (x : Ctx s r sm a w k L) : payloadBits a ≤ (w.env 0).width :=
  (payload_fits_word a).trans (x.fit.2.trans (by simp [Window.env]; omega))

theorem Ctx.reg (x : Ctx s r sm a w k L) : Main.ctl < w.hi := by
  have above := w.above
  have room := x.fit.1
  change 256 < w.hi
  omega

/-! ### Words of the seeded packet -/

theorem mem_seeded_basis {z : ℤ} (h : z ∈ wordsB a.B) : z ∈ seeded a :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem mem_seeded_scale {ell : ℚ} (he : ell ∈ grid a) {z : ℤ} (h : z ∈ wordsQ ell) :
    z ∈ seeded a := by
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨ell,he,h⟩

theorem mem_seeded_depth : (treeDepth a.n : ℤ) ∈ seeded a := by
  apply List.mem_append_left
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_cons_self

theorem scaleOf_mem {rem : ℕ} (pos : 0 < rem) (le : rem ≤ (grid a).length) :
    scaleOf a rem ∈ grid a := by
  unfold scaleOf
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem (by omega)

theorem bits_small {z : ℤ} (h : z.natAbs ≤ 7) : bits z ≤ 3 :=
  Nat.size_le.mpr (by omega)

theorem payloadBits_three (a : Input) : 3 ≤ payloadBits a := by
  unfold payloadBits
  omega

theorem zero_bits (a : Input) : bits (0 : ℤ) ≤ payloadBits a := Nat.zero_le _

theorem tag_bits (a : Input) (e : Stop) : bits (-((e.ctorIdx+1 : ℕ) : ℤ)) ≤ payloadBits a := by
  have idx : e.ctorIdx ≤ 4 := by cases e <;> decide
  exact (bits_small (by omega)).trans (payloadBits_three a)

/-! ### Sizes of the spill page -/

theorem savedWords_length (w c : Window) (rem : ℕ) (bw log : List ℤ) :
    (savedWords a w c rem bw log).length = 5+bw.length+log.length := by
  simp [savedWords]
  omega

theorem fits_of_cap (w c : Window) (rem : ℕ) {bw log : List ℤ} (bwLen : bw.length = 2*a.n)
    (cap : log.length ≤ logCap a) :
    (savedWords a w c rem bw log).length+1 ≤ page a.n a.S := by
  have h := packet_capacity a.n a.S
  simp only [packetPadding,bootstrapWords,Nat.add_mul,Nat.mul_assoc] at h
  rw [savedWords_length,bwLen]
  unfold logCap at cap
  omega

theorem gammaWords_cap (g : Gamma a.n) : (gammaWords g).length ≤ logCap a := by
  rw [gammaWords_length]
  simp only [logCap,Nat.mul_assoc]
  omega

theorem rootWords_length (d : GridData a.n) (z : Vec a.n) :
    (gridWords d ++ wordsV z).length = gridLen a.n+2*a.n := by
  rw [List.length_append,gridWords_length,wordsV_length]
  rfl

theorem listWords_cap {xs : List (Vec a.n)} (h : xs.length ≤ Lcap a.n) :
    (listWords xs).length ≤ 1+2*(a.n*Lcap a.n) := by
  rw [listWords_length,Nat.mul_assoc]
  have := Nat.mul_le_mul_left a.n h
  omega

end LinftySVP.Layered.Main.Impl.Basic
