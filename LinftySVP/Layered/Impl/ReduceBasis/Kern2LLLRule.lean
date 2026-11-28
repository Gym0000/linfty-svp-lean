import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLLoop
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLFrozenFee

/-! `LLL.arrayCode` in the caller's public window, with the frozen model
work `(C5.lll B).work` as the explicit count (cslide's `paidFromPasses`; its
premise `SlideLLL.Numerical hp B` is `SlideLLL.numerical hp B full` for full column
rank, and `SlideLLL.installNumerical` for the install tail), the canonical frame `LLL.owned` and the same outputs as
`SlideMemory.lllRegs`. The only remaining premise is window safety, which
`lllSafe_of_parts` reduces to the per-visit bounded paths `LLLParts`. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern
open SlideMemory (Slice Known reg field change basis)

/-- Window safety of the LLL array kernel from its canonical seed. -/
def LLLSafe (w : Window) {m d : ℕ} (p : ℕ) (hp : 257<p) (B : Mat m d) : Prop :=
  ∀ u, Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.bare B).grid) u →
    ∃ v k, Steps w LLL.arrayCode u v k

theorem lllEntry {m d : ℕ} (B : Mat m d) (p : ℕ) (hp : 257<p) (u : Memory)
    (h : Known [reg 160 m,reg 161 d,reg 164 p,basis p B] u) :
    Represents ((LLL.layout p m d hp (fun _ => none)).store (LLL.basicHeaders p m d) (LLL.bare B).grid) u := by
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds,
    SlideMemory.basis_holds] at h
  obtain ⟨hm,hd,hp',mat⟩ := h
  apply SlideArray.entry (LLL.layout p m d hp (fun _ => none)) (LLL.basicHeaders p m d) _ u (SlideArray.heads u hm hd hp')
  intro k q hit
  rcases k with (k|k)|k
  · cases k with
    | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact SlideWire.toPairs B p u mat i j
    | _ => contradiction
  · cases k <;> simp [LLL.bare,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
  · cases k <;> contradiction

/-- `SlideMemory.lllRegs` in the public window with the frozen LLL work as
count. -/
theorem lllRegsP (w : Window) {m d : ℕ} (B : Mat m d) (p : ℕ) (hp : 257<p) (funds : SlideLLL.Numerical hp B)
    (safe : LLLSafe w p hp B) :
    Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
        change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work := by
  have paid := SlideLLL.paidFromPasses hp B funds
  exact fragP (SlideMemory.lllRegs B p hp) (fun u hu => paidCount paid u (lllEntry B p hp u hu))
    (fun u hu => safe u (lllEntry B p hp u hu))

set_option maxHeartbeats 1000000 in
/-- The stop branch (`LLL.onStop`, three header instructions) is bounded as
soon as the pending ledger word fits the width. -/
theorem stopT {T X p m d : ℕ} (hp : 257<p) (B A : Mat m d) (U : Change d) (n ops pk : ℕ) (hT : 257 ≤ T)
    (hX : T.size ≤ X)
    (wops : bits ((ops+arithmeticFee (LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U))+1 : ℕ) : ℤ) ≤ X) :
    let C := reduceSuffix A 0
    let w := LLL.chargeWidth B A C (LLL.updated A U)
    TPath T X LLL.onStop
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.tagged (LLL.active p m d (n+1) (ops+arithmeticFee w+1) (max pk w) (C5.width B)) 0)
        (LLL.reducedData A U).grid)
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.active p m d 0 (ops+arithmeticFee w) (max pk w) (C5.width B)) (LLL.onlyU (LLL.updated A U))) := by
  intro C w
  let l := LLL.layout p m d hp (fun _ => none)
  let a := LLL.reducedData A U
  let h := LLL.tagged (LLL.active p m d (n+1) (ops+arithmeticFee w+1) (max pk w) (C5.width B)) 0
  let out := LLL.active p m d 0 (ops+arithmeticFee w) (max pk w) (C5.width B)
  have ok : defined LLL.stopOps h := by
    simp [LLL.stopOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,h,LLL.tagged,LLL.active]
  have bd : ArithBd X LLL.stopOps h := by
    simp [LLL.stopOps,ArithBd,Arith.update,Arith.dst,Arith.val,h,LLL.tagged,LLL.active,Function.update_apply]
    (repeat' apply And.intro) <;> first
      | exact bits_le (by norm_num) (by omega) hX
      | exact wops
      | exact_mod_cast wops
      | exact ab_le (by omega) hX
      | omega
  have run := TPath.ofB (arithB l a.grid hT LLL.stopOps h ok bd)
  refine run.weaken ((LLL.returnU hp (fun _ => none) a (LLL.updated A U) (fun _ _ => rfl)).trans ?_)
  apply headers_inc
  intro i z hx
  by_cases ix : i=30 <;> by_cases op : i=56 <;> by_cases tag : i=29 <;> by_cases aux : i=61
  all_goals simp_all [h,out,LLL.tagged,LLL.active,LLL.stopOps,result,Arith.update,Arith.val,Arith.dst,
    Function.update_apply,LLL.headers,SizePass.headers,Gram.headers]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
