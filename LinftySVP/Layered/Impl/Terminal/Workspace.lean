import LinftySVP.Layered.Impl.Terminal.UpdateReturn
import LinftySVP.Layered.Impl.Terminal.BudgetReturn

/-! The parked terminal workspace. Only a current update packet, the order
and masks of occurrences, and one heavy-group binary directory are live. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Machine
open Algorithm Structured Model Kit

abbrev Reg := Fin 256
abbrev Op := Named.Op Reg
abbrev zero : Reg := 240
abbrev one : Reg := 241
abbrev two : Reg := 242
abbrev three : Reg := 243
abbrev spill : Reg := 244
abbrev slotAddr : Reg := 245

def seqs (ts : List Text) : Text := ts.foldr .seq .skip
def mov (d s : Reg) : Op := .add d s zero
def set (r : Reg) (i : ℤ) : Text := .atom (.const r i)
def loadSlot (d : Reg) (i : ℕ) : Ops := [.const slotAddr i,.add slotAddr spill slotAddr,.load d slotAddr]
def saveSlot (i : ℕ) (s : Reg) : Ops := [.const slotAddr i,.add slotAddr spill slotAddr,.store slotAddr s]
def counted (r : Reg) (t : Text) : Text := .whilePos r (.seq t (.atom (.sub r r one)))

/-- Recompute the spill pointer from the original header after any child. -/
def restore : Ops := [.const zero 0,.const one 1,.const two 2,.const three 3,
  .load spill 0,.add spill 0 spill,.add spill spill one]

namespace Slot
abbrev child := 0
abbrev best := 1
abbrev stride := 2
abbrev remaining := 3
abbrev phase := 4
abbrev leftPair := 5
abbrev rightPair := 6
abbrev template := 7
abbrev fee := 8
abbrev pitch := 9
abbrev leftCount := 10
abbrev rightCount := 11
abbrev leftRows := 12
abbrev rightRows := 13
abbrev records := 14
abbrev masks := 15
abbrev counts := 16
abbrev offsets := 17
abbrev ids := 18
abbrev links := 19
abbrev nextGroup := 20
abbrev groupStart := 21
abbrev leftEnd := 22
abbrev groupEnd := 23
abbrev currentLeft := 24
abbrev position := 25
abbrev light := 26
abbrev cost := 27
abbrev total := 30
abbrev radixTemp := 31
abbrev digits := 32
abbrev modulus := 33
abbrev ell := 34
abbrev center := 35
abbrev matrices := 36
abbrev dim := 37
abbrev matrixWords := 38
abbrev coefficients := 39
abbrev pivot := 40
abbrev bezout := 41
abbrev numeratorScale := 42
abbrev denominator := 43
end Slot

def fixedSlots := 44

/-- The four cell streams using l+r words per occurrence are two two-word
sort buffers. The fifth holds each occurrence's binary class mask. -/
def used (n l r : ℕ) :=
  fixedSlots + (2+2*n*n+4*n) + 5*(l+r) + (4*(n+1)+1)*2^n + r + 3*n*n+n

theorem workspace_room (a : Input) {l r : ℕ} (hl : l ≤ Lcap a.n) (hr : r ≤ Lcap a.n) :
    used a.n l r+1 ≤ page a.n a.S := by
  let n := a.n
  let reserve := 4*(n+1)+1 + fixedSlots+3+5*n*n+5*n
  have pad : reserve ≤ (n+a.S+2)^2048 := by
    let x := n+a.S+2
    have x1 : 2 ≤ x := by dsimp [x]; omega
    have nx : n ≤ x := by dsimp [x]; omega
    have hmul := Nat.mul_le_mul nx nx
    have large : 128 ≤ x^7 := Nat.pow_le_pow_left x1 7
    have xx : 1 ≤ x^2 := Nat.one_le_pow _ _ (by omega)
    have ax : x ≤ x^2 := Nat.le_self_pow (by decide) _
    have h9 : 128*x^2 ≤ x^9 := by rw [show 9=7+2 by decide,pow_add]; gcongr
    dsimp [reserve,fixedSlots]
    change _ ≤ x^2048
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 1 ≤ x) (by decide : 9 ≤ 2048))
    nlinarith [show x*x=x^2 by ring]
  apply le_trans _ (list_table_capacity n a.S reserve pad)
  have amount : 5*(l+r)+r ≤ (4*n+16)*Lcap n := by
    change l ≤ Lcap n at hl
    change r ≤ Lcap n at hr
    have big := Nat.mul_le_mul_right (Lcap n) (show 11 ≤ 4*n+16 by omega)
    omega
  have powers : 2^n ≤ 3^n := Nat.pow_le_pow_left (by decide) _
  have base : 1 ≤ 3^n := Nat.one_le_pow _ _ (by decide)
  have layer := Nat.mul_le_mul_left (4*(n+1)+1) powers
  have extra := Nat.mul_le_mul_left (fixedSlots+3+5*n*n+5*n) base
  change used n l r+1 ≤ _
  calc
    _ = (5*(l+r)+r) + ((4*(n+1)+1)*2^n + (fixedSlots+3+5*n*n+5*n)) := by unfold used; ring
    _ ≤ (4*n+16)*Lcap n + ((4*(n+1)+1)*3^n + (fixedSlots+3+5*n*n+5*n)*3^n) :=
      Nat.add_le_add amount (Nat.add_le_add layer (by simpa only [Nat.mul_one] using extra))
    _ = _ := by dsimp [reserve]; ring

/-- From S, n and H=2^h compute the child offset and the exact initial
work cap. The original break stays the base of the single spill page. -/
def prices : Text :=
  let Mpow := Merge.Machine.literalPower
  seqs [block Merge.Machine.constants, Merge.Machine.inputSizeCode, Merge.Machine.height,
    Merge.Machine.power 42 15 40, Mpow 44 89 8,block [.mul 44 44 42,.add 91 40 80,.add 91 91 one],
    Mpow 45 91 128,block [.const 92 (10^60),.mul 45 45 92,.mul 44 44 45],
    block [.add 82 40 two],Mpow 82 82 94,block [.const 83 (8*32^14),.mul 82 82 83],
    Mpow 82 82 5,block [.const 83 4,.mul 83 83 40,.const 84 16,.add 83 83 84,
      .mul 82 82 83,.add 83 40 80,.add 83 83 two],Mpow 83 83 2048,
    block ([.add 82 82 83,.mul 82 82 42,.add 7 spill 82] ++ saveSlot Slot.child 7 ++
      saveSlot Slot.remaining 44 ++ saveSlot Slot.fee 45),Merge.Machine.power 42 14 40,
    block (saveSlot Slot.pitch 42)]

def layout : Text := block (
  [.mul 150 40 40,.mul 151 two 40,.mul 152 two 150,.add 152 152 one,.add 153 0 one,
   .add 153 153 152,.load 154 153,.add 155 153 one,.add 156 155 40,.add 156 156 152,
   .const 157 4,.add 158 156 157,.add 159 158 151,.load 160 159,.add 161 159 one,
   .mul 162 151 160,.add 162 161 162,.load 163 162,.add 164 162 one,.add 165 160 163] ++
  saveSlot Slot.dim 40 ++ saveSlot Slot.matrixWords 152 ++ saveSlot Slot.stride 151 ++
  saveSlot Slot.modulus 154 ++ saveSlot Slot.digits 155 ++ saveSlot Slot.ell 156 ++ saveSlot Slot.center 158 ++
  saveSlot Slot.leftCount 160 ++ saveSlot Slot.rightCount 163 ++ saveSlot Slot.leftRows 161 ++
  saveSlot Slot.rightRows 164 ++ saveSlot Slot.total 165 ++
  [.const 166 fixedSlots,.add 166 spill 166,.add 167 166 one,.add 167 167 152,
   .mul 168 151 two,.add 169 167 168,.mul 170 two 165,.add 171 169 170,.add 172 171 170,
   .add 173 172 165,.add 174 40 one,.mul 174 174 42,.add 175 173 174,.add 176 175 42,
   .add 177 176 163,.mul 178 174 three,.add 178 177 178,.mul 179 150 three,.add 179 178 179] ++
  saveSlot Slot.template 166 ++ saveSlot Slot.best 167 ++ saveSlot Slot.records 169 ++
  saveSlot Slot.radixTemp 171 ++ saveSlot Slot.masks 172 ++ saveSlot Slot.counts 173 ++
  saveSlot Slot.offsets 175 ++ saveSlot Slot.ids 176 ++ saveSlot Slot.links 177 ++
  saveSlot Slot.matrices 178 ++ saveSlot Slot.coefficients 179 ++ saveSlot Slot.phase zero ++
  saveSlot Slot.nextGroup zero ++ [.add 10 165 one,.mul 10 10 45,mov 9 44])

/-- The template is reused across the entire terminal call. C2 writes only
its incumbent field, and Difference writes only the proposal field. -/
def initTemplate : Text := seqs [
  block (loadSlot 120 Slot.template ++ loadSlot 121 Slot.best ++ loadSlot 122 Slot.matrixWords ++
    loadSlot 123 Slot.stride ++ [.store 120 one,.add 16 0 one,.add 17 120 one,mov 18 122]),
  Leaf.Copy.code,block [.sub 16 spill 123,mov 17 121,mov 18 123],Leaf.Copy.code]

def startWork : Text := seqs [block [.add 81 0 one,.load 40 81],prices,layout,initTemplate,
  block (loadSlot 7 Slot.child ++ loadSlot 9 Slot.remaining ++ loadSlot 10 Slot.total ++
    loadSlot 45 Slot.fee ++ [.add 10 10 one,.mul 10 10 45])]

end LinftySVP.Layered.Main.Impl.Terminal.Machine
