import LinftySVP.Layered.Impl.Grid.Mesh
import LinftySVP.Layered.Impl.Grid.Period
import LinftySVP.Layered.Impl.Gamma.Depth

namespace LinftySVP.Layered.Main.Impl.Grid.MeshPass
open Algorithm Structured Model Kit

def setupBasis : Ops := [.const 159 1,.add 150 181 9,.add 151 179 10,.const 162 2]
def loadDen : Ops := [.load 158 150,.add 152 159 10,.add 154 158 10]
def updateDen : Ops := [.mul 159 159 158,.ediv 159 159 152,.add 150 150 162,.sub 151 151 9]
def basisStep : Text := .seq (block loadDen) (.seq Period.euclid (block updateDen))
def basisLoop : Text := .whilePos 151 basisStep

/-- 181 points at the first original numerator. The p tag and scale
numerator are addressed by 182 and 184. The depth scan returns its index in 92. -/
def setupWidths : Ops :=
  [.load 164 184,.add 165 184 9,.load 165 165,.mul 163 178 179,
   .add 157 163 9,.mul 157 157 164,.mul 158 163 165,
   .load 166 182,.const 167 6,.mul 159 159 166,.mul 159 159 167,.mul 159 159 165,
   .mul 166 179 179,.mul 166 166 166,.mul 166 166 179,.mul 159 159 166,
   .const 160 19,.const 161 20,.add 151 92 9]
def widthArgs : Ops := [.add 152 157 10,.add 154 158 10]
def widthNext : Ops := [.ediv 156 158 152,.mul 159 159 156,
  .mul 157 157 161,.mul 158 158 160,.sub 151 151 9]
def widthStep : Text := .seq (block widthArgs) (.seq Period.euclid (block widthNext))
def widths : Text := .whilePos 151 widthStep
def finish : Ops := [.add 185 159 10,.const 186 1]
def code : Text := .seq (block setupBasis) (.seq basisLoop (.seq Gamma.Depth.code
  (.seq (block setupWidths) (.seq widths (block finish)))))

/-- The bounds are on words that the loop actually reads. The numerator and
denominator grow by 20 and 19 at every taken edge. -/
def supported (B U V a : ℕ) : ℕ → Prop
  | 0 => True
  | t+1 => U.size ≤ B ∧ V.size ≤ B ∧ a.size ≤ B ∧
      supported B (20*U) (19*V) (a*(V/(U.gcd V))) t

def widthCells : Finset ℕ := {151,152,154,156,157,158,159,ctl}
structure WidthState (m : Memory) (U V a t : ℕ) : Prop where
  one : m 9=1
  zero : m 10=0
  count : m 151=t
  num : m 157=U
  den : m 158=V
  product : m 159=a
  nineteen : m 160=19
  twenty : m 161=20

private theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "mesh_block" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,Gamma.Charge.smallBlock,
    Gamma.Charge.arithmeticFits,writesIn,evalBlock,Named.Op.lower,regAddr,Op.instruction,
    Op.writeAddress,Op.eval,Finsupp.update_apply,memoryAddresses,operands,widthCells,show ctl=256 from rfl,
    Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

theorem widths_run {w : Window} {B : ℕ} (room : 256 < w.hi) (fit : B ≤ (w.env 0).width)
    (constants : 5 ≤ B) (t U V a : ℕ) (m : Memory) (st : WidthState m U V a t)
    (denPos : 0 < V) (tw : t.size ≤ B) (data : supported B U V a t) :
    ∃ u k, Gamma.Charge.Steps w B widths m u k ∧ k ≤ t*(12*B+13)+3 ∧
      SameOutside widthCells m u ∧ u 159 = ((a*Mesh.widthProduct U V t : ℕ):ℤ) := by
  induction t generalizing m U V a with
  | zero =>
    have off : m 151 = 0 := st.count
    have quit := Gamma.Charge.Steps.whileDone (w := w) (b := B) (r := 151) (body := widthStep)
      (by change ¬0 < m 151; omega) room (show bits (m 151) ≤ _ by rw [off]; exact Nat.zero_le _)
    exact ⟨_,3,quit,by simp,(SameOutside.refl widthCells m).update (by decide) 1,
      by simpa [Mesh.widthProduct,Finsupp.update_apply,show ctl=256 from rfl] using st.product⟩
  | succ t ih =>
    obtain ⟨uW,vW,aW,tail⟩ := data
    have us : addressBits U ≤ (w.env 0).width := uW.trans fit
    have vs : addressBits V ≤ (w.env 0).width := vW.trans fit
    have asz : addressBits a ≤ (w.env 0).width := aW.trans fit
    have ub : addressBits U ≤ B := uW
    have vb : addressBits V ≤ B := vW
    have ab : addressBits a ≤ B := aW
    have tW : bits ((t:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact tw.trans fit
    have up : bits 20 ≤ B := constants
    have vp : bits 19 ≤ B := constants
    have oneB : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; omega
    obtain ⟨one,zero,count,num,den,acc,nineteen,twenty⟩ := st
    let z := evalBlock widthArgs m
    have prepare : Gamma.Charge.Steps w B (block widthArgs) m z 2 := by
      apply Gamma.Charge.Steps.block <;> unfold widthArgs <;> mesh_block
    have frame : SameOutside ({152,154}:Finset ℕ) m z :=
      evalBlock_frame (ops := widthArgs) (by unfold widthArgs; mesh_block)
    have vals : z 152 = U ∧ z 154 = V := by unfold z widthArgs; mesh_block
    obtain ⟨v,path,keep,gcd⟩ := Period.euclid_run room fit U V z
      ((frame 10 (by decide)).trans zero) vals.1 vals.2 uW vW
    have fr := (frame.mono (by decide : ({152,154}:Finset ℕ) ⊆ Period.scratch)).trans keep
    have cl := (fr 151 (by decide)).trans count
    have one' := (fr 9 (by decide)).trans one
    have nv := (fr 157 (by decide)).trans num
    have dv := (fr 158 (by decide)).trans den
    have av := (fr 159 (by decide)).trans acc
    have k19 := (fr 160 (by decide)).trans nineteen
    have k20 := (fr 161 (by decide)).trans twenty
    have gW : addressBits (U.gcd V) ≤ B := (Nat.size_le_size (Nat.gcd_le_right _ denPos)).trans vW
    have gw := gW.trans fit
    have qB : bits ((V:ℤ)/(U.gcd V : ℕ)) ≤ B :=
      (Nat.size_le_size (Nat.div_le_self V _)).trans vW
    have qw := qB.trans fit
    let y := evalBlock widthNext v
    have next : Gamma.Charge.Steps w B (block widthNext) v y 5 := by
      apply Gamma.Charge.Steps.block <;> unfold widthNext <;> mesh_block
    have ff : SameOutside widthCells v y := evalBlock_frame (ops := widthNext) (by unfold widthNext; mesh_block)
    let mem := y.update ctl 1
    have whole : SameOutside widthCells m mem := ((fr.mono (by decide)).trans ff).update (by decide) 1
    have stage : WidthState mem (20*U) (19*V) (a*(V/(U.gcd V))) t := by
      refine ⟨(whole 9 (by decide)).trans one,(whole 10 (by decide)).trans zero,?_,?_,?_,?_,
        (whole 160 (by decide)).trans nineteen,(whole 161 (by decide)).trans twenty⟩
      all_goals unfold mem y widthNext
      all_goals simp [evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
        cl,nv,dv,av,k19,k20,one',gcd,Int.natCast_ediv]
      all_goals ring
    obtain ⟨u,k,rest,hk,fu,out⟩ := ih _ _ _ _ stage (Nat.mul_pos (by decide) denPos)
      ((Nat.size_le_size (Nat.le_succ t)).trans tw) tail
    have on : 0 < m 151 := by omega
    refine ⟨u,_,Gamma.Charge.Steps.whileMore (r := 151) on room (count ▸ tw.trans fit)
      (prepare.seq (path.seq next)) rest,?_,whole.trans fu,?_⟩
    · have iter := (FasterSVP.GDD26.Lib.Binary.gcdIterations_le_size U V).trans (Nat.mul_le_mul_left 2 vW)
      rw [Nat.succ_mul t (12*B+13)]; omega
    · simpa only [Mesh.widthProduct,Nat.mul_assoc] using out

end LinftySVP.Layered.Main.Impl.Grid.MeshPass
