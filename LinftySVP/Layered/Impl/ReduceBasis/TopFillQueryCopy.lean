import LinftySVP.Layered.Impl.ReduceBasis.TopFillLoop
import LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

theorem fillBorrowReadP (w : Window) (src j : ℕ) (x : ℤ)
    (high : 256<w.hi) (jb : j<w.hi) (whereSrc : src=0 ∨ 257<src)
    (endSrc : src+j<w.hi) (null : src=0 → x=0) (wide : bits x ≤ (w.env 0).width) :
    PFrag w (getZ 118 146 116) {48,118,ctl}
      (fun u => u 146=(src : ℤ) ∧ u 116=(j : ℤ) ∧ (src≠0 → u (src+j)=x))
      (fun v => v 118=x) 4 := by
  intro u h
  rcases whereSrc with rfl|hs
  · have st := Steps.atom (w := w) (m := u) (.const 118 0) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
      window_close)
    refine ⟨_,4,Steps.ifFalse (by change ¬0 < u 146; rw [h.1]; decide) high (by change bits (u 146) ≤ _; rw [h.1]; exact Nat.zero_le _) st,le_rfl,?_,?_⟩
    · change SameOutside _ u ((u.update 118 0).update ctl 1)
      exact ((SameOutside.refl _ u).update (by simp) 0).update (by simp) 1
    · simp [Op.eval,Named.Op.lower,bank,Finsupp.update_apply,show ctl=256 from rfl,null rfl]
  · have loc : ((src : ℤ)+j).toNat=src+j := by omega
    have ne : src+j≠48 := by omega
    have st := Steps.block (w := w) (m := u) [.add 48 146 116,.load 118 48] (by
      simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
        Finsupp.update_apply,h.1,h.2.1,loc,ne,h.2.2 (by omega)]
      (repeat' apply And.intro) <;> first | exact wide | window_close)
    refine ⟨_,3,Steps.ifTrue (by change 0 < u 146; rw [h.1]; omega) high (by change bits (u 146) ≤ _; rw [h.1]; exact bitsBelow (by omega)) st,
      by omega,?_,?_⟩
    · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
    · simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,loc,ne,h.2.2 (by omega)]

theorem fillBorrowStoreP (w : Window) (dst j : ℕ) (x : ℤ)
    (high : 256<w.hi) (jb : j<w.hi) (endDst : dst+j<w.hi) (wide : bits x ≤ (w.env 0).width) :
    PFrag w (setZ 170 116 118) {48,dst+j}
      (fun u => u 170=(dst : ℤ) ∧ u 116=(j : ℤ) ∧ u 118=x) (fun v => v (dst+j)=x) 2 := by
  intro u h
  have loc : ((dst : ℤ)+j).toNat=dst+j := by omega
  refine ⟨evalBlock [.add 48 170 116,.store 48 118] u,2,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,h.1,h.2.1,h.2.2,loc]
    (repeat' apply And.intro) <;> first | exact wide | window_close
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,
      h.1,h.2.1,loc])
  · simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2,loc]

def fillCopyWrites (dst d : ℕ) := {48,118,ctl} ∪ Finset.Ico dst (dst+d)

theorem fillBorrowCopyP (w : Window) {d} (z : Coeff d) (src dst : ℕ)
    (hd : 257<dst) (sep : src=0 ∨ dst+d ≤ src) (dstEnd : dst+d ≤ w.hi)
    (srcEnd : src=0 ∨ src+d ≤ w.hi) (wide : ∀ i, bits (z i) ≤ (w.env 0).width) :
    PFrag w (copyZ 170 146) (MV.cursors 116 117 ∪ fillCopyWrites dst d)
      (fun u => SlideQuery.CopyInput z src dst u ∧ u 161=(d : ℤ) ∧ u 44=0 ∧ u 45=1)
      (SlideInstall.Data z dst) (SlideMeasure.cost d 6) := by
  let W := fillCopyWrites dst d
  let I (j : ℕ) (u : Memory) := SlideQuery.CopyInput z src dst u ∧ ∀ i : Fin d, i.val<j → u (dst+i.val)=z i
  have keep {u v : Memory} {E : Finset ℕ} (fr : SameOutside E u v)
      (s : 146∉E) (t : 170∉E) (miss : ∀ i : Fin d, src≠0 → src+i.val∉E)
      (h : SlideQuery.CopyInput z src dst u) : SlideQuery.CopyInput z src dst v := by
    refine ⟨(fr _ s).trans h.1,(fr _ t).trans h.2.1,?_⟩
    rcases h.2.2 with f|⟨p,rd⟩
    · exact Or.inl f
    · exact Or.inr ⟨p,fun i => (fr _ (miss i (by omega))).trans (rd i)⟩
  have go := fillTimesP w 116 117 rank (.seq (getZ 118 146 116) (setZ 170 116 118)) d 6 I W
    (by omega) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by simp [W,fillCopyWrites,show ctl=256 from rfl]; omega)
    (by simp [W,fillCopyWrites,show ctl=256 from rfl]; omega)
    (by simp [W,fillCopyWrites,show ctl=256 from rfl]; omega) (by
      intro j u v fr h
      refine ⟨keep fr (by decide) (by decide) (fun i nz => ?_) h.1,
        fun i lt => (fr _ ?_).trans (h.2 i lt)⟩
      · have lo := sep.resolve_left nz; simp [MV.cursors,show ctl=256 from rfl]; omega
      · simp [MV.cursors,show ctl=256 from rfl]; omega) (by
      intro j
      let E : Finset ℕ := {48,118,ctl,dst+j.val}
      have sub : E⊆W := by intro i hi; simp [E,W,fillCopyWrites] at *; omega
      intro a h
      have sh : src=0 ∨ 257<src := by rcases sep with h|h <;> omega
      have se : src+j.val<w.hi := by rcases srcEnd with h|h <;> omega
      have null : src=0 → z j=0 := by
        intro hz
        rcases h.1.1.2.2 with ⟨_,eq⟩|⟨lo,_⟩
        · rw [eq]; rfl
        · omega
      obtain ⟨b,k,st,bk,fr,bx⟩ := fillBorrowReadP w src j.val (z j) (by omega) (by omega) sh se null (wide j) a
        ⟨h.1.1.1,h.2.1,fun nz => by
          rcases h.1.1.2.2 with ⟨hz,_⟩|⟨_,rd⟩; exact (nz hz).elim; exact rd j⟩
      obtain ⟨c,k',st',bk',fr',cx⟩ := fillBorrowStoreP w dst j.val (z j) (by omega) (by omega) (by omega) (wide j) b
        ⟨(fr 170 (by simp [show ctl=256 from rfl])).trans h.1.1.2.1,
          (fr 116 (by simp [show ctl=256 from rfl])).trans h.2.1,bx⟩
      have ff : SameOutside E a c := (fr.mono (by intro i hi; simp [E] at *; tauto)).trans
        (fr'.mono (by intro i hi; simp [E] at *; tauto))
      refine ⟨c,k+k',st.seq st',by omega,ff.mono sub,keep ff
        (by simp [E,show ctl=256 from rfl]; omega) (by simp [E,show ctl=256 from rfl]; omega)
        (fun i nz => by have lo := sep.resolve_left nz; simp [E,show ctl=256 from rfl]; omega) h.1.1,?_⟩
      intro i lt
      by_cases eq : i=j
      · exact eq ▸ cx
      · have ne : i.val≠j.val := fun e => eq (Fin.ext e)
        exact (ff _ (by simp [E,show ctl=256 from rfl,ne]; omega)).trans (h.1.2 _ (by omega)))
  apply go.weaken
  · intro u h; exact ⟨⟨h.1,by simp⟩,h.2⟩
  · intro _ _ _ _ h i; exact h.2 i i.isLt
  · exact fun _ h => h
  · exact le_rfl

theorem fillQueryCopyP (w : Window) {m d} (B : Mat m d) (z : Coeff d) (rp dst p src ops pk : ℕ)
    (r : SlideQuery.Room rp dst p d) (mb : m<w.hi) (db : d<w.hi) (pb : p<w.hi)
    (above : src=0 ∨ p+2*m*d ≤ src) (srcEnd : src=0 ∨ src+d ≤ w.hi)
    (wide : ∀ i, bits (z i) ≤ (w.env 0).width) :
    PFrag w SlideQuery.copyCode (SlideQuery.bankCells ∪ words dst d)
      (SlideQuery.Borrowed B z rp dst p src ops pk) (SlideQuery.Ready B z rp dst p ops pk)
      (9+SlideMeasure.cost d 6) := by
  have rh := r.above; have gap := r.desc; have dz := r.output
  let E := SlideQuery.bankCells ∪ words dst d
  let Q (u : Memory) := SlideQuery.CopyInput z src dst u ∧ u 161=(d : ℤ) ∧ u 44=0 ∧ u 45=1
  have setup : PFrag w (Layered.block SlideQuery.setupOps) E
      (SlideQuery.Borrowed B z rp dst p src ops pk) Q 9 := by
    intro u h
    have fr : SameOutside SlideQuery.setupCells u (evalBlock SlideQuery.setupOps u) := evalBlock_frame (by
      simp [SlideQuery.setupOps,SlideQuery.setupCells,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have fixed : CoeffAt (evalBlock SlideQuery.setupOps u) src z := by
      rcases h.2.2.2.1 with null|⟨hi,rd⟩
      · exact Or.inl null
      · exact Or.inr ⟨hi,fun i => (fr _ (by simp [SlideQuery.setupCells]; omega)).trans (rd i)⟩
    refine ⟨_,9,Steps.block _ ?_,le_rfl,
      fr.mono ((by decide : SlideQuery.setupCells⊆SlideQuery.bankCells).trans Finset.subset_union_left),
      ⟨(fr 146 (by decide)).trans h.2.2.1,?_,fixed⟩,?_,?_,?_⟩
    · simp [SlideQuery.setupOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
        Op.eval,Finsupp.update_apply,h.1.rows,h.1.rank,h.1.src,h.1.answer]
      window_close
    all_goals simp [SlideQuery.setupOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      h.1.rank,h.1.answer]
  have copy := (fillBorrowCopyP w z src dst (by omega) (above.imp_right (fun h => by omega))
    (by omega) srcEnd wide).weaken (D' := E) (fun _ h => h) (fun _ _ _ _ h => h) (by
      intro i h; simp [E,cursors,fillCopyWrites,SlideQuery.bankCells,words,show ctl=256 from rfl] at *; omega) le_rfl
  apply fillResultP (setup.seq copy)
  intro u h
  exact SlideQuery.copied B z rp dst p src ops pk u r h.1 h.2.1 h.2.2.1 h.2.2.2.1 above
    h.2.2.2.2.1 h.2.2.2.2.2

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
