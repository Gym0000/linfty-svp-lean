import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxDecision
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit ArrayKernel C5

private theorem occupied_count {m d B t p s tp a} (src : @Prices m d B t p s tp a) (w : Coeff d) (k : ℕ)
    (keyPtr : a slot.val=(k : ℤ)) (rep : CoeffAt a (k+1) w)
    (K : ℕ) (wb : C5.width B≤K) (wt : pwidth t≤K) (ww : zwidth w≤K) :
    Executed.count (seqs occupiedParts) a ≤ 8+SlideMemory.vectorFee d K+scoreTime m d K := by
  obtain ⟨b,c,e,start,wide,score,⟨rb,ptr,bw⟩,mat,_,_,_⟩ := occupied_prefix src w k keyPtr rep
  have cost := score_count B t w target old mat (Or.inl (by decide)) (by decide) K wb ww (fun j => point_word t j wt)
  have wc := coeffWidth_count old oldWidth (k+1) w b (by decide) (by decide) (by decide) (by decide)
    rb.literals rb.matrix.columns ptr bw
  have feeLe : SlideMemory.vectorFee d (zwidth w) ≤ SlideMemory.vectorFee d K := by dsimp only [SlideMemory.vectorFee,SlideMeasure.cost]; gcongr
  obtain ⟨_,cmp,fc⟩ := straight_count (t := compareOld) (n := 7) rfl e
  let fin := cmp.seq (Physical.skip _)
  change Executed.count (.seq (op (.add old slot one)) (.seq (coeffWidth old oldWidth) (.seq (scoreCode target old) (.seq compareOld .skip)))) a≤_
  rw [Executed.seq start (wide.seq (score.seq fin)),Executed.seq wide (score.seq fin),Executed.seq score fin,
    Executed.seq cmp (Physical.skip _),Executed.skip,Executed.atom _ _ (by simp [Named.Op.lower])]; omega

private theorem inspect_count {m d B t p s tp a} (src : @Prices m d B t p s tp a) (base : ℕ)
    (A : Table d) (j : Fin A.size) (x : ℚ) (tbl : Slots.At A base a) (ptr : a table.val=(base : ℤ))
    (ix : a key.val=(j.val : ℤ)) (q0 : Rational.Pair a 188 x) (initB : a 194=1)
    (K : ℕ) (wb : C5.width B≤K) (wt : pwidth t≤K) (oldB : priorWidth A[j]≤K) :
    Executed.count inspect a ≤ 13+SlideMemory.vectorFee d K+scoreTime m d K := by
  let k := Slots.atIndex base d j.val
  obtain ⟨b,c,loc,fetch,ac,tag,pc,high⟩ := inspect_entry src base A j tbl ptr ix
  have stored := (tbl.keep ac (by decide)).entries j
  have locC := Executed.straight_bound loc (k := 3) rfl
  let branch := Named.Stmt.ifPos flag (seqs occupiedParts) .skip
  have inner : ∃ u, Physical branch c u ∧ Executed.count branch c≤9+SlideMemory.vectorFee d K+scoreTime m d K := by
    cases val : A[j] with
    | none =>
      have off : ¬0<c flag.val := by norm_num [tag,val,Pop.tag]
      refine ⟨_,Physical.no off (Physical.skip _),?_⟩
      change Executed.count (.ifPos flag (seqs occupiedParts) .skip) c≤_
      rw [Executed.no off (Physical.skip c),Executed.skip]; omega
    | some oldValue =>
      obtain ⟨w,tg⟩ := oldValue
      rw [val] at stored oldB
      have on : 0<c flag.val := by cases tg <;> norm_num [tag,val,Pop.tag]
      have vc : CoeffAt c (k+1) w := Or.inr ⟨by omega,stored.2⟩
      have rc := src.keep ac (by decide) (by decide)
      obtain ⟨u,run,_,_,_⟩ := occupied_path rc w x k high pc vc (keepPair ac (by decide) (by decide) q0) ((ac 194 (by decide)).trans initB)
      have billed := occupied_count rc w k pc vc K wb wt oldB
      refine ⟨_,Physical.yes on run,?_⟩
      change Executed.count (.ifPos flag (seqs occupiedParts) .skip) c ≤ _
      rw [Executed.yes on run]; omega
  obtain ⟨u,run,cost⟩ := inner
  change Executed.count (.seq (Slots.entry slot key) (.seq (op (.load flag slot)) (.seq branch .skip))) a ≤ _
  rw [Executed.seq loc (fetch.seq (run.seq (Physical.skip _))),Executed.seq fetch (run.seq (Physical.skip _)),
    Executed.seq run (Physical.skip _),Executed.skip,Executed.atom _ _ (by simp [Named.Op.lower])]; omega

theorem decision_count {m d B t p s tp a} (src : @Prices m d B t p s tp a) (base : ℕ) (A : Table d) (j : ℕ)
    (x : ℚ) (tab : Slots.At A base a) (ptr : a table.val=(base : ℤ)) (sz : a slots.val=(A.size : ℤ))
    (ix : a key.val=(j : ℤ)) (q0 : Rational.Pair a 188 x)
    (K : ℕ) (wb : C5.width B≤K) (wt : pwidth t≤K) (oldB : priorWidth A[j]?.join≤K) :
    Executed.count (seqs decisionParts) a ≤ 17+SlideMemory.vectorFee d K+scoreTime m d K := by
  let os : Ops := [.const oldWidth 0,.const improve 1]
  obtain ⟨b,c,init,go,ac,guard,cw,cb⟩ := decision_entry a sz ix
  let branch := Named.Stmt.ifPos flag inspect (op (.const improve 0))
  have priced : ∃ u, Physical branch c u ∧ Executed.count branch c≤14+SlideMemory.vectorFee d K+scoreTime m d K := by
    by_cases inside : j<A.size
    · let k : Fin A.size := ⟨j,inside⟩
      have rc := src.keep ac (by decide) (by decide)
      have tc := tab.keep ac (by decide)
      have pc := (ac table.val (by decide)).trans ptr
      have jc := (ac key.val (by decide)).trans ix
      have qc := keepPair ac (by decide) (by decide) q0
      obtain ⟨u,run,_,_,_,_⟩ := inspect_path rc base A k x tc pc jc qc cw cb
      have ob : priorWidth A[k]≤K := by simpa [Array.getElem?_eq_getElem inside,k] using oldB
      have cc := inspect_count rc base A k x tc pc jc qc cb K wb wt ob
      have on : 0<c flag.val := by rw [guard]; omega
      refine ⟨_,Physical.yes on run,?_⟩
      change Executed.count (.ifPos _ _ _) _ ≤ _
      rw [Executed.yes on run]; omega
    · have off : ¬0<c flag.val := by rw [guard]; omega
      obtain ⟨u,set,sc⟩ := straight_count (t := op (.const improve 0)) (n := 1) rfl c
      refine ⟨_,Physical.no off set,?_⟩
      change Executed.count (.ifPos _ _ _) _ ≤ _
      rw [Executed.no off set]; omega
  obtain ⟨_,run,bcost⟩ := priced
  let choice := go.seq run
  change Executed.count (.seq (block os) (.seq (.seq (op (.sub flag slots key)) branch) .skip)) a ≤ _
  rw [Executed.seq init (choice.seq (Physical.skip _)),Executed.seq choice (Physical.skip _),Executed.seq go run,
    Executed.skip,Executed.block os _ (by simp [os,Named.Op.lower]),Executed.atom _ _ (by simp [Named.Op.lower])]
  change 2+(1+_+0)≤_; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
