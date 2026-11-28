import LinftySVP.Layered.Impl.ReduceBasis.SlideDualColumnFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideDual
import LinftySVP.Layered.Impl.ReduceBasis.KernSize

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost Preprocessing FasterSVP.GDD26
private theorem straightLimit {t s u N} (path : Nonempty (Path t s u)) (limit : (SlideStraightCost.price t).any (·≤N)) : Within t s u N := by
  cases eq : SlideStraightCost.price t with
  | none => simp [eq] at limit
  | some f =>
    obtain ⟨p,bd⟩ := Within.ofStraight path eq
    exact ⟨p,bd.trans (by simpa [eq] using limit)⟩

def emitFee (m d W : ℕ) := 3+(columnFee m d W+(5+(20+6)*m))
def arrayFee {m d} (B : Mat m d) :=
  let W := SlideSizeBounds.dataWidth B
  29+(Kern.gramSteps m d W+(5+(emitFee m d W+6)*d))

private theorem savePaid {p m d cut h} {hp : 257<p} {bg : Store} (s : SizePass.Static p m d cut h)
    (g : Gram.Data m d) (t : SizePass.Tables m d) (v : Point m) (j : Fin d) (num : Bool)
    (cj : h 24=some (j.val : ℤ)) (free : Gram.Free Gram.rows h) (fresh : h 22=none)
    (input : ∀ r, g.residual r=some (v r)) :
    let f := fun r => takeValue num (v (source num r))
    Within (save num) ((SizePass.layout p m d hp bg).store h (SizePass.image g t))
      ((SizePass.layout p m d hp bg).store h (SizePass.image g {t with output := Function.update t.output j (fun r => some (f r))})) (5+(20+6)*m) := by
  intro f
  let l := SizePass.layout p m d hp bg
  let state (k : ℕ) := {t with output := Function.update t.output j (Gram.partialVec (t.output j) f k)}
  have loop := SlideArrayCost.counter Gram.rows l h (fun k => SizePass.image g (state k)) m 20 (saveCell num) s.n free.1 free.2
  apply (by simpa [state,save] using loop : _ → _)
  intro r
  let hh := Gram.rows.env h m r.val
  let rr := source num r
  let hh' := Function.update hh (22 : Port) (some (rr.val : ℤ))
  have st := s.counter Gram.rows (by decide) (by decide) m r.val
  have sx := keepStatic st 22 (by decide) (rr.val : ℤ)
  have ix : hh 20=some (r.val : ℤ) := Gram.row_index h m r
  obtain ⟨pre⟩ := indexPath l hh (SizePass.image g (state r.val)) num 0 20 22 r st.n ix
  have read : AtCell l hh' (Gram.elem Gram.resCol 22) (.inl (.residual rr)) :=
    (sx.toStatic.resAt (hp := hp) (bg := fun _ => none) (by simp [hh'])).left
      (SizePass.extra p m d hp bg) (SizePass.separated hp bg)
  have out := sx.outputAt (hp := hp) (bg := bg) (a := 20) (b := 24) (i := r) (j := j)
    (by simpa [hh'] using ix) (by simp [hh',hh,Gram.rows,Counter.env,cj])
  obtain ⟨copy⟩ := storePath (a := SizePass.image g (state r.val)) num read out _ (input rr)
  obtain ⟨path⟩ := scope l l hh 22 (rr.val : ℤ) (by simp [hh,Gram.rows,Counter.env,fresh]) pre copy
  have priced : Within (saveCell num) _ _ 20 := straightLimit ⟨path⟩ (by cases num <;> decide)
  simpa [SizePass.updateOutput,state,Gram.partial_step,Function.update_idem,rr,f] using priced

private theorem emitPaid {p m d T X} (hp : 257 < p) (bg : Store) (B : Mat m d) (rev num : Bool) (full : FullColRank B)
    (E : Kern.Env T X (SizePass.layout p m d hp bg) (SizePass.headers p m d 0))
    (wd : Kern.Widths m (SlideSizeBounds.dataWidth B) X) (dm : m≤T) (dd : d≤T) (j : Fin d) :
    let h := outputCols.env (SizePass.headers p m d 0) d j.val
    let g := Gram.stage B d
    let A := resultMatrix B rev num
    Within (emit rev num) ((SizePass.layout p m d hp bg).store h (SizePass.image g (table A j.val)))
      ((SizePass.layout p m d hp bg).store h (SizePass.image g (table A (j.val+1)))) (emitFee m d (SlideSizeBounds.dataWidth B)) := by
  intro h g A
  let l := SizePass.layout p m d hp bg
  let i := source rev j
  let h' := Function.update h (16 : Port) (some (i.val : ℤ))
  let t := table A j.val
  have cj : h 24=some (j.val : ℤ) := by simp [h,outputCols,Counter.env]
  have s := (SizePass.Static.initial p m d 0).counter outputCols (by decide) (by decide) d j.val
  have st := keepStatic s 16 (by decide) (i.val : ℤ)
  obtain ⟨init⟩ := indexPath l h (SizePass.image g t) rev 1 24 16 j s.rank cj
  have setup := straightLimit (Nonempty.intro init) (N := 3) (by cases rev <;> decide)
  have head := (E.counter outputCols dd j.isLt.le).set 16 i.val (i.isLt.le.trans dd)
  have compute : Within column (l.store h' (SizePass.image (Gram.stage B d) t))
      (l.store h' (SizePass.image (workVec B (col (dual B) i)) t)) (columnFee m d (SlideSizeBounds.dataWidth B)) := by
    dsimp only [l,SizePass.layout,SizePass.image]; rw [Layout.banks_store,Layout.banks_store]
    exact columnPaid st.toStatic B full i (head.gram _) wd dm dd (by simp [h']) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have write := savePaid (hp := hp) (bg := bg) st (workVec B (col (dual B) i)) t
    (col (dual B) i) j num (by simpa using cj) ⟨rfl,rfl⟩ rfl (fun _ => rfl)
  apply (setup.seq (compute.seq write)).weaken
  apply (Included.trans (b := l.store h (SizePass.image (workVec B (col (dual B) i))
    {t with output := Function.update t.output j (fun r => some (takeValue num (col (dual B) i (source num r))))})))
  swap
  · rw [l.setPort]; exact Included.add _ (by simp [h,outputCols,Counter.env,SizePass.headers,Gram.headers])
  apply Gram.grid_le
  intro key x hit
  rcases key with key|key
  · cases key <;> first | exact hit | contradiction
  · cases key with
    | coeff a | change a b => exact hit
    | output r k =>
      by_cases eq : k=j
      · subst k; simpa [SizePass.image,SizePass.Tables.grid,table,A,resultMatrix,col,i] using hit
      · have ne : k.val≠j.val := fun e => eq (Fin.ext e)
        have lt : k.val < j.val+1 ↔ k.val<j.val := by omega
        simpa [SizePass.image,SizePass.Tables.grid,t,table,eq,lt,ne,le_iff_lt_or_eq] using hit

theorem arrayPaid {p m d} (hp : 257 < p) (B : Mat m d) (rev num : Bool) (full : FullColRank B) (bg : Store) :
    let l := SizePass.layout p m d hp bg
    Within (code rev num) (l.store (LLL.basicHeaders p m d) (inputGrid B))
      (l.store (SizePass.headers p m d 0) (outputGrid B (resultMatrix B rev num))) (arrayFee B) := by
  intro e
  let h := SizePass.headers p m d 0
  let A := resultMatrix B rev num
  have s := SizePass.Static.initial p m d 0
  obtain ⟨prep⟩ := LLL.preparePath e (inputGrid B) p m d
  have first : Path LLL.prepare (e.store (LLL.basicHeaders p m d) (inputGrid B)) (e.store h (inputGrid B)) := by
    apply prep.weaken (headers_inc _ _ ?_)
    intro b z hz
    fin_cases b <;> first | exact hz | contradiction
  let W := SlideSizeBounds.dataWidth B
  let T := SizePass.limit p m d + m + d
  let X := T.size + (1+m*(2*W+1))+(3*W+2)
  have one : 1≤W := by dsimp only [W,SlideSizeBounds.dataWidth]; omega
  have wd : Kern.Widths m W X := by refine ⟨one,?_,?_,?_,?_⟩ <;> dsimp only [X] <;> omega
  have env := Kern.sizeEnv (m := m) (d := d) (cut := 0) hp bg (T := T) (X := X) (by dsimp only [T]; omega)
    (Nat.zero_le _) (by dsimp only [X]; omega)
  have dm : m≤T := by dsimp only [T]; omega
  have dd : d≤T := by dsimp only [T]; omega
  have gram : Kern.BRow T X e h Gram.code (inputGrid B) (SizePass.image (Gram.stage B d) (table A 0)) (Kern.gramSteps m d W) := by
    change Kern.BRow T X e h Gram.code (SizePass.image (Gram.Data.start B) (table A 0)) _ _
    apply Kern.liftB bg (table A 0)
    intro rest
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    exact Kern.tableB (env.gram rest) wd s.toStatic B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      (SlideSizeBounds.sizeOperands B full 0).gram (by dsimp [T,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC]; omega) dm dd
  have go := SlideArrayCost.counter outputCols e h (fun k => SizePass.image (Gram.stage B d) (table A k))
    d (emitFee m d W) (emit rev num) s.rank rfl rfl (emitPaid hp bg B rev num full env wd dm dd)
  have openP := Within.ofStraight ⟨first⟩ (show SlideStraightCost.price LLL.prepare=some 29 from rfl)
  obtain ⟨gp,pr⟩ := gram
  exact openP.seq ((show Within Gram.code _ _ _ from ⟨gp,pr.steps⟩).seq go)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
