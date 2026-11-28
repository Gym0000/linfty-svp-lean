import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBasisCells
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedStages

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV MatrixMeter
open UniformPreparedLayerParts (WIn)
set_option maxRecDepth 12000

private def shapeArgs (m d : ℕ) : List (ℕ × ℤ) := [(65,m.size),(66,d.size),(160,m),(161,d)]

noncomputable def basisMeterWords {m d : ℕ} (B : Mat m d) :=
  max (max 2 (max m.size d.size)) (max (blockWords SlideMemory.shapeOps (shapeArgs m d)) (allCellWords B))

def basisMeterSteps {m d : ℕ} (B : Mat m d) :=
  (9+5*m.size)+((9+5*d.size)+(6+SlideMeasure.cost m (SlideMeasure.cost d (29+5*C5.width B))))

/-- A strided basis meter at a fixed top, including the two dimension digit
loops, all rational entries and every intermediate encoding subtotal. -/
theorem basisMeterIn {m d p s T X : ℕ} (B : Mat m d) (cap : 257≤T) (hm : m≤T) (hs : s≤T)
    (cells : ∀ (i : Fin m) (j : Fin d), p+i.val*s+2*j.val+2≤T)
    (aw : T.size≤X) (words : basisMeterWords B≤X) :
    FragmentIn basisWidth widthWrites (fun v => BasisAt B p s v ∧ Literals v) (fun u => u wb.val=(C5.width B:ℤ))
      ⟨basisMeterSteps B,T,X⟩ := by
  apply runWithSpec (fun v h => basisWidth_path B p s v h.1 h.2)
  rintro win fit v ⟨mat,lit⟩
  change max (max 2 (max m.size d.size)) (max (blockWords SlideMemory.shapeOps (shapeArgs m d)) (allCellWords B))≤X at words
  have room :=  cap.trans fit.1
  obtain ⟨mw,dw⟩ : max 2 m.size≤X ∧ max 2 d.size≤X := by omega
  obtain ⟨a,k,srm,km,va,mv⟩ := bitLengthIn rows 65 (m:ℤ) win ⟨room,mw.trans fit.2⟩ v ⟨lit,mat.height⟩
  have la := local_literals (va.mono (by decide : insert 65 integerScratch⊆locals 67)) lit
  obtain ⟨b,j,srd,jm,ab,dv⟩ := bitLengthIn rank 66 (d:ℤ) win ⟨room,dw.trans fit.2⟩ a ⟨la,(va _ (by decide)).trans mat.columns⟩
  have vb : SameOutside widthWrites v b := (va.mono (by decide)).trans (ab.mono (by decide))
  let c := evalBlock SlideMemory.shapeOps b
  have pins : ∀ k∈shapeArgs m d, b k.1=k.2 := by
    simp only [shapeArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(ab 65 (by decide)).trans mv, dv, (vb 160 (by decide)).trans mat.height,
      (vb 161 (by decide)).trans mat.columns⟩
  have chk : (UniformVEnum.Scalar.check (block SlideMemory.shapeOps) (registerKeys (shapeArgs m d))).isSome=true := by
    rw [show registerKeys (shapeArgs m d)={65,66,160,161} from rfl]
    decide
  have init := scalarBlockRun SlideMemory.shapeOps (shapeArgs m d) b chk (by simp [SlideMemory.shapeOps,Named.Op.lower]) pins win room
    ((by omega : blockWords SlideMemory.shapeOps (shapeArgs m d)≤X).trans fit.2)
  have fc : SameOutside widthWrites b c := evalBlock_frame (by simp [SlideMemory.shapeOps,wb,widthWrites,locals,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have vc := vb.trans fc
  have old := vc.mono (by decide : widthWrites⊆locals 153)
  have matC := mat.keep (by decide : 153≤160) old
  have litC := local_literals old lit
  have nn : b 65=(m.size:ℤ) := (ab 65 (by decide)).trans mv
  have dd : b 66=(d.size:ℤ) := dv
  have rowsR : b 160=(m:ℤ) := (vb 160 (by decide)).trans mat.height
  have colsR : b 161=(d:ℤ) := (vb 161 (by decide)).trans mat.columns
  have initial : c 67=3 ∧ c 152=rowStart B 0 := by
    simp [c,SlideMemory.shapeOps,rowStart,LLL.shape,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nn,dd,rowsR,colsR]
    ring
  let I (i : ℕ) (u : Memory) := WIn B p s u ∧ u 152=rowStart B i
  have each (i : Fin m) : FragmentIn (MV.times 61 62 rank term) widthRowWrites
      (fun u => I i.val u ∧ u 58=(i.val:ℤ) ∧ u 59=((m-i.val:ℕ):ℤ) ∧ u 45=1)
      (I (i.val+1)) ⟨SlideMeasure.cost d (29+5*C5.width B),T,X⟩ := by
    have row := rowIn B i cap hm hs (cells i) aw (by omega) (by omega)
    refine row.retainInput (fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩) ?_
    intro a b h fr value
    exact ⟨h.1.1.keep fr (by decide) (by decide),value⟩
  have loop := FragmentIn.times 58 59 rows _ m _ T X I widthRowWrites (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun _ _ _ fr h => ⟨h.1.keep fr (by decide) (by decide),(fr _ (by decide)).trans h.2⟩) cap (by omega) each
  obtain ⟨u,l,go,fee,_⟩ := loop win fit c ⟨⟨⟨matC,litC,initial.1⟩,initial.2⟩,matC.height,litC.1,litC.2.1⟩
  refine ⟨_,_,srm.seq (srd.seq (init.seq (go.seq (Steps.skip _ _)))),?_⟩
  change k≤9+5*m.size at km
  change j≤9+5*d.size at jm
  change l≤SlideMeasure.cost m (SlideMeasure.cost d (29+5*C5.width B)) at fee
  change k+(j+(6+(l+0)))≤(9+5*m.size)+((9+5*d.size)+(6+SlideMeasure.cost m (SlideMeasure.cost d (29+5*C5.width B))))
  omega

/-- The middle positive-rank stage of the genuine prepared program, in its
v3 envelope. This does not require full column rank. -/
theorem basisMeterAtRank {m r t : ℕ} (C : Mat m (r+1)) (ht : 257<t) :
    StageRuns basisWidth (fun u => BasisAt C t (2*(r+1)) u ∧ Literals u)
      ((UniformPreparedResources.ofBounds (fun _ B => basisMeterSteps B) (fun B => basisMeterWords B)).budget t C) := by
  let d := r+1
  let T := Rank.limit t m d
  have store : t+2*m*d+2*2^d*d≤T := Rank.work_le_limit t m d
  have p2 : 0<(2:ℕ)^d := by positivity
  have pitch := Nat.mul_le_mul_right d (by omega : 2≤2*2^d)
  have rows : m≤2*m*d := (by omega : m≤2*m).trans (Nat.le_mul_of_pos_right _ (by (dsimp [d]; omega)))
  have raw := basisMeterIn (p:=t) (s:=2*d) (T:=T) (X:=basisMeterWords C+addressBits T+2) C
    (by omega) (by omega) (by omega : 2*d≤T) (fun i j => by
      have before := Rank.matrix_before t i j
      change t+i.val*(2*d)+2*j.val+1<t+2*m*d at before
      omega) (by change T.size≤basisMeterWords C+T.size+2; omega) (by omega)
  exact raw.runs

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
