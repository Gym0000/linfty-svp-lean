import LinftySVP.Layered.Impl.Terminal.Program

/-! After the initial reservation, recover both the work balance and the
exact pending fee from the parked frame. No live state is needed from C2/C11. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Query
open Algorithm Structured Model Kit Merge

theorem budget_le_page (n S : ℕ) : Wcap n S ≤ page n S := by
  let x := n+S+2
  have two : 2 ≤ x := by dsimp [x]; omega
  have hmajor : 2^h n ≤ hMajor n := by exact_mod_cast two_pow_h_poly_bound n
  have constant : 8*32^14 ≤ x^73 := (by decide : 8*32^14 ≤ 2^73).trans (Nat.pow_le_pow_left two 73)
  have major : hMajor n ≤ x^(73+94) := by
    unfold hMajor
    rw [pow_add]
    exact Nat.mul_le_mul constant (Nat.pow_le_pow_left (by dsimp [x]; omega) _)
  have fee : overhead n S ≤ x^(200+128) := by
    change 10^60*(n+S+1)^128 ≤ _
    rw [pow_add]
    exact Nat.mul_le_mul ((by decide : 10^60 ≤ 2^200).trans (Nat.pow_le_pow_left two _))
      (Nat.pow_le_pow_left (by dsimp [x]; omega) _)
  have term : (2^h n)^8*overhead n S ≤ x^((73+94)*8+(200+128)) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (hmajor.trans major) _) fee
  change 3^n*2^(8*h n)*overhead n S ≤ 3^n*pageFactor n S
  rw [Nat.mul_assoc,Nat.mul_comm 8 (h n),pow_mul]
  exact Nat.mul_le_mul_left _ (term.trans ((Nat.pow_le_pow_right (by omega : 1 ≤ x) (by decide :
    (73+94)*8+(200+128) ≤ 2048)).trans (Nat.le_add_left _ _)))

def openOps : Ops := Machine.restore ++ [.sub 120 4 Machine.one]
def loadOps : Ops := Machine.loadSlot 7 Machine.Slot.child ++ Machine.loadSlot 9 Machine.Slot.remaining ++
  Machine.loadSlot 120 Machine.Slot.phase ++ [.sub 121 120 Machine.one]
def chargeOps (report : Bool) := Machine.loadSlot 10 (if report then Machine.Slot.fee else Machine.Slot.cost)
def writes : Finset ℕ := {7,9,10,120,121,240,241,242,243,244,245,ctl}

private def spillRead (reg : Fin 256) (s ix val : ℕ) : List Words.Instruction :=
  [.lit 245 ix,.add 245 244 245 s ix,.load reg 245 (s+ix) val]
private def openTrace (w : Window) (len : ℕ) : List Words.Instruction :=
  [.lit 240 0,.lit 241 1,.lit 242 2,.lit 243 3,.load 244 0 w.ptr len,.add 244 0 244 w.ptr len,
   .add 244 244 241 (w.ptr+len) 1,.sub 120 4 241 1 1]
private def loadTrace (s c left phase : ℕ) : List Words.Instruction :=
  spillRead 7 s 0 c ++ spillRead 9 s 3 left ++ spillRead 120 s 4 phase ++ [.sub 121 120 241 phase 1]

local macro "query_words" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [spillRead,Words.valid,Words.replay,Words.Instruction.legal,
    Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,writes,
    show ctl=256 by rfl, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption | rfl) | skip))

private theorem open_path {w : Window} {m : Memory} {len : ℕ} (base : m 0 = w.ptr)
    (header : m w.ptr = (len : ℤ)) (active : m 4 = 1) (room : w.ptr+len+1 ≤ w.hi) :
    let u := evalBlock openOps m
    Steps w (block openOps) m u 8 ∧ SameOutside writes m u ∧ u 120 = 0 ∧
      u 244 = ((w.ptr+len+1 : ℕ) : ℤ) ∧ u 241 = 1 := by
  have above := w.above
  have ok : Words.valid w writes (openTrace w len) m := by unfold openTrace; query_words
  obtain ⟨safe,touch,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w openOps m at safe
  change writesIn writes openOps m at touch
  change evalBlock openOps m = Words.replay (openTrace w len) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_,?_,?_⟩ <;> rw [eqn] <;> unfold openTrace <;> query_words

structure Loaded (m : Memory) (s c left phase : ℕ) : Prop where
  child : m 7 = c
  balance : m 9 = left
  spill : m 244 = s
  mode : m 121 = ((phase-1 : ℕ) : ℤ)

private theorem load_path {w : Window} {m : Memory} {s c left phase : ℕ} (ptr : m 244 = s) (one : m 241 = 1)
    (child : m s = c) (balance : m (s+3) = left) (pending : m (s+4) = phase)
    (high : 257 < s) (fit : s+4 < c) (room : c ≤ w.hi) (wb : left ≤ w.hi) (mode : phase = 1 ∨ phase = 2) :
    let v := evalBlock loadOps m
    Steps w (block loadOps) m v 10 ∧ SameOutside writes m v ∧ Loaded v s c left phase := by
  have ok : Words.valid w writes (loadTrace s c left phase) m := by unfold loadTrace; query_words
  obtain ⟨safe,touch,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w loadOps m at safe
  change writesIn writes loadOps m at touch
  change evalBlock loadOps m = Words.replay (loadTrace s c left phase) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  constructor <;> rw [eqn] <;> unfold loadTrace <;> query_words

private theorem fee_path {w : Window} {m : Memory} {s amount : ℕ} (slot : ℕ) (ptr : m 244 = s)
    (read : m (s+slot) = amount) (high : 257 < s) (room : s+slot < w.hi) (fee : amount ≤ w.hi) :
    let u := evalBlock (Machine.loadSlot 10 slot) m
    Steps w (block (Machine.loadSlot 10 slot)) m u 3 ∧ SameOutside {10,245} m u ∧ u 10 = amount := by
  have ok : Words.valid w {10,245} (spillRead 10 s slot amount) m := by query_words
  obtain ⟨safe,touch,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w (Machine.loadSlot 10 slot) m at safe
  change writesIn {10,245} (Machine.loadSlot 10 slot) m at touch
  change evalBlock (Machine.loadSlot 10 slot) m = Words.replay (spillRead 10 s slot amount) m at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  rw [eqn]; query_words

theorem pending_path {w : Window} {m : Memory} {len c left fee setup : ℕ} (report : Bool)
    (base : m 0 = w.ptr) (header : m w.ptr = (len : ℤ)) (flag : m 4 = 1) :
    let s := w.ptr+len+1
    m s = c → m (s+3) = left → m (s+4) = (if report then 2 else 1) →
    (report = true → m (s+8) = fee) → (report = false → m (s+27) = setup) → s+27 < c → c ≤ w.hi →
    left ≤ w.hi → (if report then fee else setup) ≤ w.hi →
    ∃ u k, Steps w terminalQuery m u k ∧ k ≤ 27 ∧ SameOutside writes m u ∧
      u 7 = c ∧ u 9 = left ∧ u 10 = (if report then (fee : ℤ) else setup) := by
  intro s cp balance phase cf cs gap room lw selected
  have high := w.above
  have hi : 257 < s := by dsimp [s]; omega
  have reg : ctl < w.hi := by change 256 < w.hi; omega
  have old (t : Memory) (f : SameOutside writes m t) {p : ℕ} (hp : 256 < p) :=
    f p (by simp [writes,show ctl=256 by rfl]; omega)
  obtain ⟨start,f,cmp,sp,one⟩ := open_path base header flag (show s ≤ w.hi by omega)
  let v := evalBlock openOps m
  change v 120 = 0 at cmp
  let mode := if report then 2 else 1
  have md : v (s+4) = (mode : ℕ) := (old _ f (by omega)).trans (by cases report <;> exact phase)
  obtain ⟨load,g,ready⟩ := load_path (w := w) (s := s) sp one ((old _ f (p := s) (by omega)).trans cp) ((old _ f (by omega)).trans balance) md hi
    (by omega) room lw (by cases report <;> simp [mode])
  let t := evalBlock loadOps v
  have same := f.trans g
  have give : ∃ z j, Steps w (.ifPos 121 (block (chargeOps true)) (block (chargeOps false))) t z j ∧
      j ≤ 6 ∧ SameOutside {10,245,ctl} t z ∧ z 10 = (if report then (fee : ℤ) else setup) := by
    cases report with
    | true =>
      have on : t 121=1 := ready.mode
      have fcell := (old _ same (p := s+8) (by omega)).trans (cf rfl)
      obtain ⟨run,frame,out⟩ := fee_path (w := w) 8 ready.spill fcell hi (by omega) selected
      exact ⟨_,4,Steps.ifTrue (r := (121 : Fin 256)) (by change 0 < t 121; omega) reg
        (on ▸ Merge.Rank.address_word w (show 1 ≤ w.hi by omega)) run,by decide,
        frame.mono (by decide),out⟩
    | false =>
      have off : t 121=0 := ready.mode
      have scell := (old _ same (p := s+27) (by omega)).trans (cs rfl)
      obtain ⟨run,frame,out⟩ := fee_path (w := w) 27 ready.spill scell hi (by omega) selected
      exact ⟨_,6,Steps.ifFalse (r := (121 : Fin 256)) (by change ¬0 < t 121; omega) reg
        (off ▸ (show bits (0 : ℤ) ≤ _ from Nat.zero_le _)) run,by decide,
        (frame.mono (by decide)).update (by simp) 1,by simpa [Finsupp.update_apply,show ctl=256 by rfl] using out⟩
  obtain ⟨z,j,run,jb,zframe,out⟩ := give
  have branch := Steps.ifFalse (r := (120 : Fin 256)) (a := Machine.startWork) (by change ¬0 < v 120; omega)
    reg (cmp ▸ (show bits (0 : ℤ) ≤ _ from Nat.zero_le _)) (load.seq (run.seq (Steps.skip w z)))
  have endFrame := ((same.trans (zframe.mono (by decide : {10,245,ctl} ⊆ writes))).update (a := ctl) (by simp [writes]) 1)
  have childReg := (zframe 7 (by decide)).trans ready.child
  have balanceReg := (zframe 9 (by decide)).trans ready.balance
  refine ⟨_,8+(1+(10+(j+0))+2+0),start.seq (branch.seq (Steps.skip w _)),by omega,endFrame,?_,?_,?_⟩ <;>
    simp [Finsupp.update_apply,show ctl=256 by rfl,childReg,balanceReg,out]

end LinftySVP.Layered.Main.Impl.Terminal.Query
