import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerParts
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBitLength
import LinftySVP.Layered.Impl.ReduceBasis.MVBasisWidthCostV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.MatrixMeter
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformPreparedLayerParts (WIn)
open FasterSVP.GDD26 Preprocessing
set_option linter.unusedSimpArgs false

def addOps : Ops := [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]
def term : Text := seqs [basisCell 63 58 61,bitLength 63 65,bitLength 64 66,block addOps]
def addArgs (q : ℚ) (c : ℤ) : List (ℕ × ℤ) := [(65,q.num.natAbs.size),(66,q.den.size),(152,c),(67,3)]
noncomputable def cellWords (q : ℚ) (c : ℤ) :=
  max (max 2 (UniformPreparedScore.wq q)) (blockWords addOps (addArgs q c))

def rowSum {m d} (B : Mat m d) (i : Fin m) : ℤ := ∑ j, cellBill (B i j)
def rowStart {m d} (B : Mat m d) (i : ℕ) : ℤ := (LLL.shape m d:ℤ)+LLL.prefSum (rowSum B) i
def cellStart {m d} (B : Mat m d) (i : Fin m) (j : ℕ) := rowStart B i.val+LLL.prefSum (fun j => cellBill (B i j)) j

noncomputable def allCellWords {m d} (B : Mat m d) :=
  Finset.univ.sup fun k : Fin m × Fin d => cellWords (B k.1 k.2) (cellStart B k.1 k.2.val)

theorem cellIn {m d p s T X : ℕ} (B : Mat m d) (i : Fin m) (j : Fin d) (c : ℤ)
    (space : p+i.val*s+2*j.val+2≤T) (cap : 257≤T) (hm : m≤T) (hs : s≤T) (aw : T.size≤X)
    (budget : cellWords (B i j) c≤X) :
    FragmentIn term widthCellWrites (fun v => WIn B p s v ∧ v 58=(i.val:ℤ) ∧ v 61=(j.val:ℤ) ∧ v 152=c)
      (fun u => u 152=c+cellBill (B i j)) ⟨29+5*C5.width B,T,X⟩ := by
  rintro w fit u ⟨h,ix,jx,amount⟩
  let q := B i j
  have intrinsic : max (max 2 (UniformPreparedScore.wq q)) (blockWords addOps (addArgs q c))≤X := budget
  have wq : UniformPreparedScore.wq q≤X := by omega
  have cond := UniformPreparedScore.width_of q wq
  have iX := (Nat.size_le_size (i.isLt.le.trans hm)).trans aw
  obtain ⟨b,kr,read,fr,ub,stored⟩ := basisCellIn 63 58 61 p s i.val j.val T X q (by decide) (by decide) (by decide) h.1.above
    space aw iX ((Nat.size_le_size hs).trans aw) cond w fit u ⟨h.1.first,h.1.pitch,ix,jx,h.2.1.2.1,h.1.cell i j⟩
  have lb := local_literals (ub.mono (by decide : pairWrites 63 ⊆ locals 67)) h.2.1
  have room := cap.trans fit.1
  have nw : max 2 (bits q.num)≤X := max_le (by omega) cond.num
  have dw : max 2 (bits (q.den:ℤ))≤X := max_le (by omega) cond.den
  obtain ⟨e,kn,num,fn,be,nx⟩ := bitLengthIn 63 65 q.num w ⟨room,nw.trans fit.2⟩ b ⟨lb,stored.num⟩
  have le := local_literals (be.mono (by decide : insert 65 integerScratch ⊆ locals 67)) lb
  obtain ⟨g,kd,den,fd,eg,dx⟩ := bitLengthIn 64 66 (q.den:ℤ) w ⟨room,dw.trans fit.2⟩ e
    ⟨le,(be _ (by decide)).trans stored.den⟩
  have ug : SameOutside digitWrites u g := ((ub.mono (by decide)).trans (be.mono (by decide))).trans (eg.mono (by decide))
  have actual (k : ℕ × ℤ) (hk : k∈addArgs q c) : g k.1=k.2 := by
    simp only [addArgs,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl
    exacts [(eg 65 (by decide)).trans nx,dx,(ug 152 (by decide)).trans amount,(ug 67 (by decide)).trans h.2.2]
  have checked : (UniformVEnum.Scalar.check (block addOps) (registerKeys (addArgs q c))).isSome=true := by
    rw [show registerKeys (addArgs q c)={65,66,152,67} from rfl]
    decide
  have add := scalarBlockRun addOps (addArgs q c) g checked (by simp [addOps,Named.Op.lower]) actual w room
    ((le_max_right ..).trans (budget.trans fit.2))
  have fin := evalBlock_frame (ops := addOps) (m := g) (d := widthCellWrites) (by
    simp [addOps,writesIn,Named.Op.lower,bank,Op.writeAddress,wb,widthCellWrites,digitWrites])
  refine ⟨_,_,read.seq (num.seq (den.seq (add.seq (Steps.skip _ _)))),?_,(ug.mono (Finset.subset_insert ..)).trans fin,?_⟩
  · have sizes : bits q.num+bits (q.den:ℤ)≤C5.width B := MV.cell_bits B i j
    change kr≤7 at fr
    change kn≤9+5*bits q.num at fn
    change kd≤9+5*bits (q.den:ℤ) at fd
    change kr+(kn+(kd+(4+0)))≤29+5*C5.width B
    omega
  · have nc : g 65=(q.num.natAbs.size:ℤ) := (eg _ (by decide)).trans nx
    have dc : g 66=(q.den.size:ℤ) := dx
    have val : g 152=c := (ug _ (by decide)).trans amount
    have three : g 67=3 := (ug _ (by decide)).trans h.2.2
    simp [addOps,wb,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nc,dc,val,three,cellBill,Encoding.encRat_length,q]
    ring

theorem rowIn {m d p s T X : ℕ} (B : Mat m d) (i : Fin m) (bank : 257≤T) (hm : m≤T) (hs : s≤T)
    (cells : ∀ j : Fin d, p+i.val*s+2*j.val+2≤T) (aw : T.size≤X) (ctrW : max 1 d.size≤X) (words : allCellWords B≤X) :
    FragmentIn (MV.times 61 62 rank term) widthRowWrites (fun v => WIn B p s v ∧ v 58=(i.val:ℤ) ∧ v 152=rowStart B i.val)
      (fun v => v 152=rowStart B (i.val+1)) ⟨SlideMeasure.cost d (29+5*C5.width B),T,X⟩ := by
  let I (j : ℕ) (v : Memory) := WIn B p s v ∧ v 58=(i.val:ℤ) ∧ v 152=cellStart B i j
  have one (j : Fin d) :
      FragmentIn term widthCellWrites (fun v => I j.val v ∧ v 61=(j.val:ℤ) ∧ v 62=((d-j.val:ℕ):ℤ) ∧ v 45=1)
        (I (j.val+1)) ⟨29+5*C5.width B,T,X⟩ := by
    let f := fun k : Fin m × Fin d => cellWords (B k.1 k.2) (cellStart B k.1 k.2.val)
    have w := (Finset.le_sup (f:=f) (s:=Finset.univ) (Finset.mem_univ (i,j))).trans words
    have x := cellIn B i j (cellStart B i j.val) (cells j) bank hm hs aw w
    refine x.retainInput (fun _ h => ⟨h.1.1,h.1.2.1,h.2.1,h.1.2.2⟩) ?_
    intro a b ha fr value
    exact ⟨ha.1.1.keep fr (by decide) (by decide),(fr _ (by decide)).trans ha.1.2.1,
      by simpa only [cellStart,LLL.sum_step,add_assoc] using value⟩
  have loop := FragmentIn.times 61 62 rank term d _ T X I widthCellWrites (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ _ _ fr h =>
      ⟨h.1.keep fr (by decide) (by decide),(fr _ (by decide)).trans h.2.1,(fr _ (by decide)).trans h.2.2⟩) bank ctrW one
  apply loop.weaken
  · intro v h
    exact ⟨⟨h.1,h.2.1,by simpa [cellStart] using h.2.2⟩,h.1.1.columns,h.1.2.1.1,h.1.2.1.2.1⟩
  · intro v h
    simpa only [I,cellStart,LLL.sum_full,rowStart,LLL.sum_step,rowSum,add_assoc] using h.2.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.MatrixMeter
