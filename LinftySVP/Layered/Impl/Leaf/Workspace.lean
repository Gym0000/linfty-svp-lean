import LinftySVP.Layered.Impl.Leaf.GeometryLayout
import LinftySVP.Layered.Impl.Leaf.LimitCall

/-! Place the proposal, inverse, coefficients and ordered result list in the
same frozen spill page. The child starts immediately after the page. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Workspace

open Algorithm Structured Model Kit GeometryLayout

structure View (a : Input) (w : Window) (d : GridData a.n) (c : Vec a.n) where
  fits : sized w a 5 (Request.leaf d c : Request a .leaf).payload

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

abbrev View.req (_ : View a w d c) : Request a .leaf := .leaf d c
abbrev View.geom (x : View a w d c) := forInput w d c x.fits
def View.spill (x : View a w d c) := w.ptr+x.req.payload.length+1
def View.child (x : View a w d c) := childWindow x.req w 1
def View.retained (x : View a w d c) := x.geom.coeff+2*a.n
def View.dest (x : View a w d c) (len : ℕ) := x.retained+2*a.n*len

theorem View.proposal_def (x : View a w d c) : x.geom.proposal = x.spill+6 := rfl
theorem View.inverse_def (x : View a w d c) :
    x.geom.inverse = x.spill+6+3*(a.n*a.n) := rfl
theorem View.coeff_def (x : View a w d c) :
    x.geom.coeff = x.spill+6+3*(a.n*a.n)+2*(a.n*a.n) := rfl

theorem View.child_def (x : View a w d c) : x.child.ptr = x.spill+page a.n a.S := by
  change x.spill+1*page a.n a.S = _
  rw [Nat.one_mul]

theorem View.spill_room (x : View a w d c) : x.spill+5*page a.n a.S ≤ w.hi := x.fits.1

theorem View.list_room (x : View a w d c) {len : ℕ} (hl : len ≤ Lcap a.n) :
    x.dest len+1 ≤ x.child.ptr := by
  have cap := packet_capacity a.n a.S
  have count := Nat.mul_le_mul_left (2*a.n) hl
  have add : (2*a.n)*Lcap a.n ≤ (4*a.n+16)*Lcap a.n :=
    Nat.mul_le_mul_right _ (by omega)
  rw [View.child_def]
  unfold View.dest View.retained packetPadding at *
  rw [View.coeff_def]
  omega

theorem View.retained_low (x : View a w d c) : w.ptr+3 ≤ x.retained := by
  unfold View.retained
  rw [View.coeff_def]
  unfold View.spill
  omega

theorem View.child_room (x : View a w d c) : x.child.ptr+4 ≤ w.hi := by
  have fit := x.spill_room
  have pad := packet_capacity a.n a.S
  unfold packetPadding at pad
  rw [View.child_def]
  omega

theorem View.proposal_room (x : View a w d c) :
    x.geom.proposal+2*a.n ≤ x.retained := by
  have proposalEnd := x.geom.proposalEnd
  have b := x.geom.inverseEnd
  unfold View.retained
  omega

private def addresses : Ops :=
  [.const 178 2,.mul 179 27 178,.load 180 1,.const 185 6,.add 180 180 185,
    .mul 185 27 27,.const 186 3,.mul 186 185 186,.add 182 180 186,
    .mul 185 185 178,.add 181 182 185,.add 209 181 179,
    .const 190 0,.add 183 110 190,.add 184 113 190]

def code : Text := .seq Wire.addresses (block addresses)
def writes : Finset ℕ :=
  Wire.writes ∪ {178,179,180,181,182,183,184,185,186,190,209}

private theorem geometry_path (x : View a w d c) {m : Memory}
    (arg : PacketData w x.req.payload m) (dim : m 27 = a.n)
    (addr : Wire.Addressed w a.n m) :
    let u := evalBlock addresses m
    Steps w (block addresses) m u 15 ∧
      SameOutside ({178,179,180,181,182,183,184,185,186,190,209} : Finset ℕ) m u ∧
      GeometryLayout.Params x.geom u ∧ u 209 = x.retained := by
  let n := a.n
  let p := x.spill
  let Q := x.geom
  have lo := w.above
  have avail := x.spill_room
  have nfit := Nat.le_mul_self n
  have bottom : x.retained ≤ w.hi := by
    have h : x.retained+1 ≤ x.child.ptr := by
      simpa [View.dest] using x.list_room (len := 0) (Nat.zero_le _)
    have t := x.child_room
    omega
  have top : Q.coeff+2*n ≤ w.hi := bottom
  have start := x.proposal_def
  have inverse := x.inverse_def
  have coeff := x.coeff_def
  have rf : m 257 = (p : ℤ) := arg.brk
  have bank : ctl < w.hi := by change 256 < w.hi; have := arg.room; omega
  obtain ⟨_,_,_,_,_,_,_⟩ := words_bounds (x := Q)
  have center := Q.centerEnd
  have before := Q.basisEnd
  let tr : List Merge.Words.Instruction :=
    [.lit 178 2,.mul 179 27 178 n 2,.load 180 1 257 p,.lit 185 6,.add 180 180 185 p 6,
      .mul 185 27 27 n n,.lit 186 3,.mul 186 185 186 (n*n) 3,.add 182 180 186 (p+6) ((n*n)*3),
      .mul 185 185 178 (n*n) 2,.add 181 182 185 (p+6+(n*n)*3) ((n*n)*2),
      .add 209 181 179 (p+6+(n*n)*3+(n*n)*2) (n*2),
      .lit 190 0,.add 183 110 190 Q.basis 0,.add 184 113 190 Q.center 0]
  have valid : Merge.Words.valid w {178,179,180,181,182,183,184,185,186,190,209} tr m := by
    have w₁ : m 110 = Q.basis := addr.basis
    have w₂ : m 113 = Q.center := addr.node
    have d₀ : m 27 = n := dim
    simp [tr,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,d₀,w₁,w₂,rf,arg.brkReg] <;>
      (change Q.coeff = p+6+3*(n*n)+2*(n*n) at coeff; omega)
  obtain ⟨safe,frame,eval⟩ := Merge.Words.trace bank valid
  change safeBlock w addresses m at safe
  change writesIn _ addresses m at frame
  change evalBlock addresses m = _ at eval
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  rw [eval]
  constructor
  · constructor <;>
      simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
        Merge.Words.Instruction.value,Finsupp.update_apply,dim,start,inverse,coeff,n,p,Q,Nat.mul_comm] <;> ring
  · change _ = ((Q.coeff+2*n : ℕ) : ℤ)
    simp [tr,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
        Merge.Words.Instruction.value,Finsupp.update_apply,coeff,n,p,Q,Nat.mul_comm]

theorem path (x : View a w d c) {m : Memory} (arg : PacketData w x.req.payload m) (dim : m 27 = a.n) :
    ∃ u, Steps w code m u 25 ∧ SameOutside writes m u ∧ GeometryLayout.Params x.geom u ∧
      u 209 = x.retained := by
  have cap := x.geom.coeffEnd
  have ends := x.geom.centerEnd
  have proposalEnd := x.geom.proposalEnd
  have b := x.geom.inverseEnd
  have bound : Wire.node w a.n ≤ w.hi := by
    change x.geom.center ≤ w.hi
    omega
  obtain ⟨init,ff,atAddr⟩ := Wire.addresses_path arg.base dim bound
  have widened : Wire.writes ⊆ InputScalars.scratch := by decide
  obtain ⟨go,gf,ctx,ret⟩ :=
    geometry_path x (InputScalars.packet_keep arg (ff.mono widened)) ((ff 27 (by decide)).trans dim) atAddr
  exact ⟨_,init.seq go,(ff.mono Finset.subset_union_left).trans (gf.mono Finset.subset_union_right),ctx,ret⟩

end LinftySVP.Layered.Main.Impl.Leaf.Workspace
