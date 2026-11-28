import LinftySVP.Layered.Impl.Grid.RootMesh
import LinftySVP.Layered.Impl.Grid.Call

namespace LinftySVP.Layered.Main.Impl.Grid.MeshChoice
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def code : Text := .ifPos 180 (block Machine.readMesh) MeshPass.code
def writes := RootMesh.writes ∪ {200}
def fuel (a : Input) := RootMesh.fuel a+5

private theorem read_shift {a : Input} (d : GridData a.n) (w : Window) (m : Memory)
    (p : PacketData w (Layout.payload a.B .shift d) m)
    (addr : m 184=Layout.scaleBase w a.n) (one : m 176=1) (two : m 177=2)
    (width : WordBound a (wordsQ d.delta)) (fit : stdWidth a ≤ w.width) (B : ℕ) :
    let u := evalBlock Machine.readMesh m
    Gamma.Charge.Steps w B (block Machine.readMesh) m u 4 ∧ SameOutside {185,186,200} m u ∧
      u 185=(d.delta.den:ℤ) ∧ u 186=d.delta.num := by
  let ea := Layout.scaleBase w a.n
  have eq : ea+4=Layout.scratch w a.B .shift d := by
    have len (A : RationalBasis a.n) : (wordsB A).length=1+2*a.n*a.n := by
      change ((a.n:ℤ)::Gamma.InputSize.fractionWords A).length=_
      simp [Gamma.InputSize.fraction_length,Nat.add_comm]
    simp [ea,Layout.scaleBase,Layout.matrixBase,Layout.gammaBase,Layout.scratch,Layout.payload,
      Layout.suffix,gridWords,gammaWords,wordsQ,len]; omega
  have above : 256<ea := by have := w.above; dsimp [ea,Layout.scaleBase,Layout.matrixBase,Layout.gammaBase]; omega
  have cap : ea+4 ≤ w.hi := eq ▸ p.room
  have read := (Layout.read a.B d p).mesh
  have mn : m (ea+2)=d.delta.num := read 0 (by simp [Layout.suffix,wordsQ])
  have md : m ((ea+2)+1)=(d.delta.den:ℤ) := read 1 (by simp [Layout.suffix,wordsQ])
  change m 184=ea at addr
  have wa : addressBits ea ≤ (w.env 0).width := addressWidth (show ea ≤ w.hi by omega)
  have wa' : bits ((ea:ℤ)+2) ≤ (w.env 0).width := by
    rw [show (ea:ℤ)+2=((ea+2:ℕ):ℤ) by simp]; exact addressWidth (by omega)
  have wa'' : bits ((ea:ℤ)+2+1) ≤ (w.env 0).width := by
    rw [show (ea:ℤ)+2+1=((ea+2+1:ℕ):ℤ) by simp]; exact addressWidth (by omega)
  have full := (payload_fits_word a).trans (fit.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega))
  have wn := (width d.delta.num (by simp [wordsQ])).trans full
  have wd : addressBits d.delta.den ≤ (w.env 0).width := (width (d.delta.den:ℤ) (by simp [wordsQ])).trans full
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1≤w.hi by omega)
  have w2 : bits 2 ≤ (w.env 0).width := addressWidth (show 2≤w.hi by omega)
  have v2 : ((ea:ℤ)+2).toNat=ea+2 := by omega
  have v3 : ((ea:ℤ)+2+1).toNat=ea+2+1 := by omega
  have far (i : ℕ) (h : i ≤ 256) : ea+2 ≠ i := by omega
  have far' (i : ℕ) (h : i ≤ 256) : ea+2+1 ≠ i := by omega
  have reg (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_,evalBlock_frame ?_,?_,?_⟩
  all_goals simp (disch := omega) [Machine.readMesh,safeBlock,safeOp,writesIn,evalBlock,Gamma.Charge.smallBlock,
    Gamma.Charge.arithmeticFits,Named.Op.lower,reg,Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,
    Finsupp.update_apply,ite_eq_right,addr,one,two,v2,v3,mn,md,far,far',wa,wa',wa'',wn,wd,w1,w2] <;> omega

theorem run {r : Reduction} {a : Input} (j : Call r a) (w : Window) (fit : stdWidth a ≤ w.width) (m : Memory)
    (p : PacketData w j.payload m) (headers : Headers.Fields (a := a) (mode := j.mode) (d := j.data) w m)
    (one : m 9=1) (zero : m 10=0) (dim : m 5=a.n) :
    ∃ u k, Gamma.Charge.Steps w (Gamma.Preparation.width a) code m u k ∧ k ≤ fuel a ∧
      SameOutside writes m u ∧ u 185=(j.data.delta.den:ℤ) ∧ u 186=j.data.delta.num := by
  have cap := p.room
  have above := w.above
  have room : 256 < w.hi := by omega
  have flag := headers.modeWord
  obtain ⟨md,g,ell,he,hg,words⟩ := j
  cases md with
  | root =>
    change m 180=0 at flag
    have ok : (Request.root (a := a) g ell).widthOK := by rw [Request.widthOK,Layout.root_payload]; exact words
    obtain ⟨v,i,path,charge,fr,den,num⟩ := RootMesh.run a g ell he hg ok w fit m p headers one zero dim
    have sel := Gamma.Charge.Steps.ifFalse (r := (180:Fin 256)) (a := block Machine.readMesh)
      (by change ¬0 < m 180; omega) room (show bits (m 180) ≤ _ by rw [flag]; exact Nat.zero_le _) path
    refine ⟨_,_,sel,by unfold fuel; omega,(fr.mono Finset.subset_union_left).update
      (Finset.mem_union_left _ (by decide : ctl∈RootMesh.writes)) 1,?_,?_⟩
    · simpa [Finsupp.update_apply,show ctl=256 from rfl,Call.data,rootData] using den
    · simpa [Finsupp.update_apply,show ctl=256 from rfl,Call.data,rootData] using num
  | shift =>
    change m 180=1 at flag
    obtain ⟨path,fr,den,num⟩ := read_shift (rootData a.B g ell) w m p headers.scale headers.one headers.two
      (Domain.mesh_words he hg) fit (Gamma.Preparation.width a)
    have sel := Gamma.Charge.Steps.ifTrue (r := (180:Fin 256)) (d := MeshPass.code)
      (by change 0 < m 180; omega) room (flag ▸ addressWidth (show 1≤w.hi by omega)) path
    exact ⟨_,_,sel,by unfold fuel; omega,fr.mono (by decide),den,num⟩

theorem paid (a : Input) {w : Window} (hw : stdWidth a ≤ w.width) (L : ℕ) :
    Gamma.Charge.unit w (Gamma.Preparation.width a) L * fuel a ≤ w.unit L := by
  apply Gamma.Billing.body_fee a hw
  let m := a.n
  let P := payloadBits a
  let X := Gamma.Preparation.scale a
  have budget (n T J : ℕ) (hj : J ≤ 304*(n+1)^6) :
      n*n*(12*Bounds.budget n T+13)+7 + (7*J+16) +
        (MeshPass.setupWidths.length+((J+1)*(12*Bounds.budget n T+13)+3)+2)+5 ≤
        10^7*(n+2)^14*(T+1) := by
    let K := 12*Bounds.budget n T+13
    change n*n*K+7+(7*J+16)+(19+((J+1)*K+3)+2)+5 ≤ _
    calc
      _ ≤ n*n*K+7+(7*(304*(n+1)^6)+16)+(19+((304*(n+1)^6+1)*K+3)+2)+5 := by gcongr
      _ ≤ _ := by unfold K Bounds.budget; ring_nf; omega
  have maj : 10^7*(m+2)^14 ≤ P := by
    have e := (Nat.pow_le_pow_left (show m+2 ≤ a.n+a.S+2 by dsimp [m]; omega) 14).trans
      (Nat.pow_le_pow_right (show 0<a.n+a.S+2 by omega) (by decide : 14≤256))
    have z := Nat.mul_le_mul (by decide : 10^7 ≤ 10^20) e
    unfold P payloadBits; omega
  apply (budget m P (computedDepth m) (computedDepth_le_searchBound m)).trans
  have b : P+1 ≤ X := by dsimp [P,X,Gamma.Preparation.scale]; omega
  have power := Nat.mul_le_mul (maj.trans (by omega : P ≤ X)) b
  rw [← pow_two] at power
  exact power.trans (Nat.le_mul_of_pos_left _ (by decide : 0<1000))

end LinftySVP.Layered.Main.Impl.Grid.MeshChoice
