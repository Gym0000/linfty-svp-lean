import LinftySVP.Layered.Impl.Gamma.Packet
import LinftySVP.Layered.Impl.Gamma.Shift

/-! Move the matrix and digits into the success packet, then restore the
packet header and break. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Publish
open Algorithm Structured Kit

def moveMatrix : Ops :=
  [.sub 83 8 9, .add 80 0 8, .add 81 80 5, .add 81 81 9, .add 81 81 9]

def moveDigits : Ops :=
  [.add 80 15 5, .const 85 3, .add 81 0 5, .add 81 81 85,
    .add 83 5 10, .add 84 8 5, .add 84 84 9]

def code : Text := .seq (block moveMatrix) (.seq Shift.code
  (.seq (block moveDigits) (.seq Shift.code (block successOps))))

def regWrites : Finset ℕ := {80,81,83,84,85}

structure Input (w : Window) (m : Memory) (ptr p : ℕ) (ds bs : List ℤ) : Prop where
  base : m 0 = w.ptr
  breakReg : m 1 = 257
  top : m 2 = w.hi
  modulus : m 6 = p
  one : m 9 = 1
  zero : m 10 = 0
  count : m 5 = ds.length
  oldLen : m 8 = ((bs.length+1 : ℕ) : ℤ)
  digitPtr : m 15 = ptr
  matrix : ∀ i (hi : i < bs.length), m (w.ptr+1+i) = bs[i]
  digits : ∀ i (hi : i < ds.length), m (ptr+i) = ds[i]

private theorem word (w : Window) {n : ℕ} (h : n ≤ w.hi) :
    bits (n : ℤ) ≤ (w.env 0).width := by
  change n.size ≤ w.width + (max w.hi 0).size + 2
  have := Nat.size_le_size h
  simp
  omega

private theorem moveMatrix_run {w : Window} {m : Memory} {p ptr : ℕ} {ds bs : List ℤ}
    (init : Input w m ptr p ds bs) (room : w.ptr+3+ds.length+bs.length ≤ w.hi) :
    let u := evalBlock moveMatrix m
    Steps w (block moveMatrix) m u 5 ∧ SameOutside regWrites m u ∧
      u 80 = ((w.ptr+1+bs.length : ℕ) : ℤ) ∧
      u 81 = ((w.ptr+3+ds.length+bs.length : ℕ) : ℤ) ∧ u 83 = bs.length := by
  have top := w.above
  have wp : addressBits w.ptr ≤ (w.env 0).width := word w (by omega)
  have ws : addressBits ds.length ≤ (w.env 0).width := word w (by omega)
  have wo : bits (1 : ℤ) ≤ (w.env 0).width := word w (n := 1) (by omega)
  have bound (k : ℕ) (h : k ≤ w.hi) : bits (k : ℤ) ≤ (w.env 0).width := word w h
  have wLen : bits ((bs.length : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (bs.length : ℤ)+1 = ((bs.length+1 : ℕ) : ℤ) by simp]
    exact bound _ (by omega)
  have wSrc : bits ((w.ptr : ℤ)+((bs.length : ℤ)+1)) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+((bs.length : ℤ)+1) = ((w.ptr+bs.length+1 : ℕ) : ℤ) by simp [add_assoc]]
    exact bound _ (by omega)
  have wDst (k : ℕ) (hk : k ≤ 1) :
      bits ((w.ptr : ℤ)+((bs.length : ℤ)+1)+ds.length+k) ≤ (w.env 0).width := by
    rw [show (w.ptr : ℤ)+((bs.length : ℤ)+1)+ds.length+k =
      ((w.ptr+bs.length+1+ds.length+k : ℕ) : ℤ) by push_cast; ring]
    exact bound _ (by omega)
  have w0 : bits ((w.ptr : ℤ)+((bs.length : ℤ)+1)+ds.length) ≤ (w.env 0).width := by
    simpa using wDst 0 (by decide)
  have w1 : bits ((w.ptr : ℤ)+((bs.length : ℤ)+1)+ds.length+1) ≤ (w.env 0).width := wDst 1 le_rfl
  have safe : safeBlock w moveMatrix m := by
    simp [moveMatrix, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, init.base, init.count, init.oldLen,
      init.one, wp,ws,wo,wLen,wSrc,w0,w1]
    omega
  have touched : writesIn regWrites moveMatrix m := by
    simp [moveMatrix, regWrites, writesIn, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ?_, ?_, ?_⟩
  all_goals simp [moveMatrix, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    init.base, init.count, init.oldLen, init.one]
  all_goals ring

private theorem moveDigits_run {w : Window} {m : Memory} {ptr : ℕ} {ds bs : List ℤ}
    (base : m 0 = w.ptr) (len : m 8 = ((bs.length+1 : ℕ) : ℤ)) (n : m 5 = ds.length)
    (digit : m 15 = ptr) (one : m 9 = 1) (zero : m 10 = 0)
    (room : w.ptr+3+ds.length+bs.length ≤ ptr) (bound : ptr+ds.length ≤ w.hi) :
    let u := evalBlock moveDigits m
    Steps w (block moveDigits) m u 7 ∧ SameOutside regWrites m u ∧
      u 80 = ((ptr+ds.length : ℕ) : ℤ) ∧ u 81 = ((w.ptr+3+ds.length : ℕ) : ℤ) ∧
      u 83 = ds.length ∧ u 84 = ((ds.length+bs.length+2 : ℕ) : ℤ) := by
  have above := w.above
  have wp : addressBits w.ptr ≤ (w.env 0).width := word w (by omega)
  have ws : addressBits ds.length ≤ (w.env 0).width := word w (by omega)
  have wd : addressBits ptr ≤ (w.env 0).width := word w (by omega)
  have wo : bits (1 : ℤ) ≤ (w.env 0).width := word w (n := 1) (by omega)
  have wt : bits (3 : ℤ) ≤ (w.env 0).width := word w (n := 3) (by omega)
  have wLen : bits ((bs.length : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (bs.length : ℤ)+1 = ((bs.length+1 : ℕ) : ℤ) by simp]
    exact word w (by omega)
  have wDst : bits ((w.ptr : ℤ)+ds.length) ≤ (w.env 0).width := by
    rw [← Int.natCast_add]
    exact word w (by omega)
  have wFull : bits ((bs.length : ℤ)+1+ds.length) ≤ (w.env 0).width := by
    rw [show (bs.length : ℤ)+1+ds.length = ((bs.length+1+ds.length : ℕ) : ℤ) by simp]
    exact word w (by omega)
  have safe : safeBlock w moveDigits m := by
    simp [moveDigits, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      memoryAddresses, operands, Finsupp.update_apply, base,len,n,digit,one,zero,
      wp,ws,wd,wo,wt,wLen,wDst,wFull,show bits (0 : ℤ) = 0 from rfl]
    omega
  have touched : writesIn regWrites moveDigits m := by
    simp [moveDigits, regWrites, writesIn, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ?_, ?_, ?_, ?_⟩
  all_goals simp [moveDigits, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    base,len,n,digit,one,zero]
  all_goals ring

private theorem shift_frame {w : Window} {dst n : ℕ} (lo : w.ptr ≤ dst) (hi : dst+n ≤ w.hi) :
    Shift.writes dst n ⊆ footprint w := by
  intro j hj
  simp [Shift.writes, footprint, show ctl = 256 from rfl] at *
  omega

theorem run {w : Window} {m : Memory} {ptr p : ℕ} {ds bs : List ℤ}
    (init : Input w m ptr p ds bs) (room : w.ptr+3+ds.length+bs.length ≤ ptr)
    (bound : ptr+ds.length ≤ w.hi)
    (width : ∀ z ∈ (p : ℤ)::ds++bs, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w code m u (8*bs.length+8*ds.length+26) ∧
      SameOutside (footprint w) m u ∧ PacketData w (0 :: (p : ℤ) :: (ds++bs)) u := by
  let dst := w.ptr+3+ds.length
  have high := w.above
  have fit : dst+bs.length ≤ w.hi := by dsimp [dst] at *; omega
  obtain ⟨head,frame,src,tar,cnt⟩ := moveMatrix_run init fit
  have windows : Shift.Room w (w.ptr+1) dst bs.length :=
    ⟨by omega,by dsimp [dst]; omega,by dsimp [dst] at fit; omega,fit,Or.inl (by dsimp [dst]; omega)⟩
  have noTouch (j : ℕ) (hj : 257 < j) : j ∉ regWrites := by simp [regWrites]; omega
  obtain ⟨t,moveB,frameB,copiedB⟩ := Shift.run windows
    (fun z hz => width z (by simp [hz])) ((frame 9 (by decide)).trans init.one) src tar cnt
    (fun i hi => (frame _ (noTouch _ (by omega))).trans (init.matrix i hi))
  have keep (j : ℕ) (hj : j ≤ 15) : t j = m j := by
    have away : j ∉ Shift.writes dst bs.length := by
      simp [Shift.writes, show ctl = 256 from rfl]; dsimp [dst]; omega
    exact (frameB j away).trans (frame j (by simp [regWrites]; omega))
  have tOne := (keep 9 (by decide)).trans init.one
  obtain ⟨start,frameD,sp,tp,cn,len⟩ := moveDigits_run ((keep 0 (by decide)).trans init.base)
    ((keep 8 (by decide)).trans init.oldLen) ((keep 5 (by decide)).trans init.count)
    ((keep 15 (by decide)).trans init.digitPtr) tOne ((keep 10 (by decide)).trans init.zero) room bound
  have windowsD : Shift.Room w ptr (w.ptr+3) ds.length :=
    ⟨by omega,by omega,bound,by omega,Or.inr (by omega)⟩
  obtain ⟨v,moveD,frameV,copiedD⟩ := Shift.run windowsD
    (fun z hz => width z (by simp [hz])) ((frameD 9 (by decide)).trans tOne) sp tp cn (by
      intro i hi
      have outside : ptr+i ∉ Shift.writes dst bs.length := by
        simp [Shift.writes, show ctl = 256 from rfl]; dsimp [dst]; omega
      exact (frameD _ (noTouch _ (by omega))).trans ((frameB _ outside).trans
        ((frame _ (noTouch _ (by omega))).trans (init.digits i hi))))
  have back (j : ℕ) (hj : j ≤ 15) : v j = m j := by
    have outside : j ∉ Shift.writes (w.ptr+3) ds.length := by
      simp [Shift.writes, show ctl = 256 from rfl]; omega
    exact (frameV _ outside).trans ((frameD _ (by simp [regWrites]; omega)).trans (keep j hj))
  have vlen := (frameV 84 (by simp [Shift.writes, show ctl = 256 from rfl]; omega)).trans len
  have data (i : ℕ) (hi : i < (ds++bs).length) : v (w.ptr+3+i) = (ds++bs)[i] := by
    by_cases left : i < ds.length
    · rw [List.getElem_append_left left]
      exact copiedD i left
    · have hl : ds.length ≤ i := by omega
      rw [List.getElem_append_right hl]
      have addr : w.ptr+3+i = dst+(i-ds.length) := by dsimp [dst]; omega
      have outside : w.ptr+3+i ∉ Shift.writes (w.ptr+3) ds.length := by
        simp [Shift.writes,show ctl = 256 from rfl]
        omega
      rw [frameV _ outside]
      have jlt : i-ds.length < bs.length := by
        simp only [List.length_append] at hi
        omega
      have original : t (w.ptr+3+i) = bs[i-ds.length] := by
        rw [addr]
        exact copiedB (i-ds.length) jlt
      exact (frameD _ (noTouch _ (by omega))).trans original
  have finalRoom : w.ptr + (ds++bs).length + 3 ≤ w.hi := by
    simp
    omega
  obtain ⟨tail,ret,packet⟩ := success_run
    ((back 0 (by decide)).trans init.base) ((back 1 (by decide)).trans init.breakReg)
    ((back 2 (by decide)).trans init.top) ((back 6 (by decide)).trans init.modulus)
    ((back 9 (by decide)).trans init.one) ((back 10 (by decide)).trans init.zero)
    (by simpa using vlen) finalRoom (width (p : ℤ) (by simp)) data
  have small : regWrites ⊆ footprint w :=
    (show regWrites ⊆ Finset.range 258 by decide).trans Finset.subset_union_left
  refine ⟨_, ?_, (frame.mono small).trans ((frameB.mono (shift_frame (by dsimp [dst]; omega) fit)).trans
    ((frameD.mono small).trans ((frameV.mono (shift_frame (by omega) (by omega))).trans ret))), packet⟩
  rw [code, show 8*bs.length+8*ds.length+26 = 5+(8*bs.length+3+(7+(8*ds.length+3+8))) by omega]
  exact head.seq (moveB.seq (start.seq (moveD.seq tail)))

end LinftySVP.Layered.Main.Impl.Gamma.Publish
