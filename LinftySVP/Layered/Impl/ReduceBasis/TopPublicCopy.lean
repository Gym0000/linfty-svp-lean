import LinftySVP.Layered.Impl.ReduceBasis.TopPublicGlue
import LinftySVP.Layered.Impl.ReduceBasis.TopWidths

/-! Counted loops and the word copy in the caller's public window. The copy
needs only the window to cover both arrays and the copied words' widths. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps

theorem PFrag.done {w : Window} {r : Fin 256} {body : Text} {D : Finset ℕ} {P Q : Memory → Prop} (x : ℤ)
    (off : ¬0<x) (source : ∀ m, P m → m r.val=x) (reg : ctl<w.hi) (word : bits x ≤ (w.env 0).width)
    (hc : ctl∈D) (stable : ∀ m, P m → Q (m.update ctl 1)) : PFrag w (.whilePos r body) D P Q 3 := by
  intro u h
  have e := source u h
  exact ⟨_,3,Steps.whileDone (e ▸ off) reg (e ▸ word),le_rfl,(SameOutside.refl D u).update hc 1,stable u h⟩

theorem PFrag.more {w : Window} {r : Fin 256} {body : Text} {D : Finset ℕ} {P Q S : Memory → Prop} {f g : ℕ}
    (x : ℤ) (pos : 0<x) (source : ∀ m, P m → m r.val=x) (reg : ctl<w.hi) (word : bits x ≤ (w.env 0).width)
    (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (first : PFrag w body D P Q f) (rest : PFrag w (.whilePos r body) D Q S g) :
    PFrag w (.whilePos r body) D P S (1+f+2+g) := by
  intro u h
  have e := source u h
  obtain ⟨v,i,st,bi,fr,hv⟩ := first u h
  obtain ⟨z,j,tt,bj,fz,hz⟩ := rest _ (stable v hv)
  exact ⟨z,1+i+2+j,Steps.whileMore (e ▸ pos) reg (e ▸ word) st tt,by omega,(fr.update hc 1).trans fz,hz⟩

/-- `SlideCount.run` in the public window, with explicit count. -/
theorem countP (w : Window) (c : Counter) (n : ℕ) (D : Finset ℕ) (t : Text) (P : ℕ → Memory → Prop) (fee : ℕ)
    (sub : SlideCount.scratch c ⊆ D) (high : 256<w.hi) (nb : n<w.hi)
    (dim : ∀ i u, P i u → u c.length.reg.val=(n : ℤ))
    (stable : ∀ i {u v}, SameOutside (SlideCount.scratch c) u v → P i u → P i v)
    (step : ∀ i : Fin n, PFrag w t D (fun m => P i.val m ∧ SlideCount.head c n i.val m)
      (fun m => P (i.val+1) m ∧ m c.index.reg.val=(i.val : ℤ)) fee) :
    PFrag w (c.code t) D (P 0) (P n) (2+(n*(fee+6)+3)) := by
  let S := SlideCount.scratch c
  have di := (not_congr (Port.reg_inj (a := c.length) (b := c.index))).mpr c.li
  have il := (not_congr (Port.reg_inj (a := c.index) (b := c.left))).mpr c.ir
  have hi (p : Port) : p.reg.val≠130 := by have := p.high; omega
  have ctlFree (p : Port) : p.reg.val≠ctl := by have := p.reg.isLt; change _≠256; omega
  have hc : ctl∈D := sub (by simp [SlideCount.scratch])
  let I (j : ℕ) (m : Memory) := P j m ∧ SlideCount.head c n j m
  have clear (j : ℕ) (u : Memory) (h : I j u) : I j (u.update ctl 1) := by
    refine ⟨stable j ((SameOutside.refl S u).update (by simp [S,SlideCount.scratch]) 1) h.1,?_,?_⟩
    · simpa [Finsupp.update_apply,ctlFree] using h.2.1
    · simpa [Finsupp.update_apply,ctlFree] using h.2.2
  have init : PFrag w (block c.start) D (P 0) (I 0) 2 := by
    intro m hm
    have len := dim 0 m hm
    refine ⟨evalBlock c.start m,2,Steps.block _ ?_,le_rfl,?_,?_⟩
    · simp [safeBlock,Counter.start,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,
        operands,Finsupp.update_apply,di,len]
      window_close
    · have f : SameOutside S m (evalBlock c.start m) := by
        apply evalBlock_frame; simp [Counter.start,writesIn,Named.Op.lower,bank,Op.writeAddress,S,SlideCount.scratch]
      exact f.mono sub
    · have f : SameOutside S m (evalBlock c.start m) := by
        apply evalBlock_frame; simp [Counter.start,writesIn,Named.Op.lower,bank,Op.writeAddress,S,SlideCount.scratch]
      exact ⟨stable 0 f hm,by simp [Counter.start,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,il],
        by simp [Counter.start,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,di,len]⟩
  have tick (j : Fin n) : PFrag w (block c.tick) D
      (fun m => P (j.val+1) m ∧ m c.index.reg.val=(j.val : ℤ)) (I (j.val+1)) 3 := by
    intro m hm
    have len := dim _ m hm.1
    refine ⟨evalBlock c.tick m,3,Steps.block _ ?_,le_rfl,?_,?_⟩
    · simp [safeBlock,Counter.tick,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,
        operands,Finsupp.update_apply,hi,di,len,hm.2]
      window_close
    · have f : SameOutside S m (evalBlock c.tick m) := by
        apply evalBlock_frame; simp [Counter.tick,writesIn,Named.Op.lower,bank,Op.writeAddress,S,SlideCount.scratch]
      exact f.mono sub
    · have f : SameOutside S m (evalBlock c.tick m) := by
        apply evalBlock_frame; simp [Counter.tick,writesIn,Named.Op.lower,bank,Op.writeAddress,S,SlideCount.scratch]
      refine ⟨stable _ f hm.1,?_,?_⟩
      · simp [Counter.tick,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,il,hi,hm.2]
      · simp [Counter.tick,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,di,hi,hm.2,len]
  let loop := Named.Stmt.whilePos c.left.reg (.seq t (block c.tick))
  have go (rem j : ℕ) (eq : j+rem=n) : PFrag w loop D (I j) (P n) (rem*(fee+6)+3) := by
    induction rem generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      apply PFrag.fee (PFrag.done (x := 0) (by decide) (fun m h => by simpa using h.2.2) (by change 256<w.hi; omega)
        (by change (0:ℤ).natAbs.size ≤ _; simp) hc (fun u h => (clear _ u h).1)) (by omega)
    | succ rem ih =>
      have jn : j<n := by omega
      apply PFrag.fee (PFrag.more (x := ((n-j : ℕ) : ℤ)) (by omega) (fun _ h => h.2.2) (by change 256<w.hi; omega)
        (bitsBelow (by omega)) hc (clear _) ((step ⟨j,jn⟩).seq (tick ⟨j,jn⟩)) (ih (j+1) (by omega)))
      rw [Nat.succ_mul]; omega
  exact PFrag.fee (init.seq (go n 0 (by simp))) (by omega)

/-- `SlideCopy.run` in the public window: both arrays below hi and every
copied word within the window's operand width. -/
theorem copyCodeP (w : Window) {n} (x : Fin n → ℤ) (src dst : ℕ) (high : 256<w.hi) (hs : 257<src)
    (srcEnd : src+n ≤ w.hi) (dstEnd : dst+n ≤ w.hi) (wide : ∀ i, bits (x i) ≤ (w.env 0).width) :
    PFrag w SlideCopy.code (SlideCopy.area dst n) (SlideCopy.Input x src dst) (fun v => ∀ i, v (dst+i.val)=x i)
      (2+(n*(4+6)+3)) := by
  let regs (u : Memory) := u 161=(n : ℤ) ∧ u 164=(src : ℤ) ∧ u 166=(dst : ℤ)
  let P (k : ℕ) (u : Memory) := regs u ∧ 257<src ∧ 257<dst ∧ (dst ≤ src ∨ src+n ≤ dst) ∧
    (∀ i : Fin n, k ≤ i.val → u (src+i.val)=x i) ∧ (∀ i : Fin n, i.val<k → u (dst+i.val)=x i)
  have sub : SlideCount.scratch SlideCopy.ctr⊆SlideCopy.area dst n :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have go := countP w SlideCopy.ctr n _ (block SlideCopy.ops) P 4 sub high (by omega) (fun _ _ h => h.1.1) (by
    rintro k a b fr ⟨⟨len,ap,bp⟩,ha,hb,sep,l,r⟩
    refine ⟨⟨(fr 161 (by decide)).trans len,(fr 164 (by decide)).trans ap,(fr 166 (by decide)).trans bp⟩,ha,hb,sep,?_,?_⟩
    · intro i hi; exact (fr _ (by simp [SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)).trans (l i hi)
    · intro i hi; exact (fr _ (by simp [SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)).trans (r i hi))
    (by
      intro i
      rintro a ⟨⟨⟨len,ap,bp⟩,ha,hb,sep,l,r⟩,head⟩
      have ix : a 178=(i.val : ℤ) := head.1
      have sloc : ((src : ℤ)+i.val).toNat=src+i.val := by omega
      have dloc : ((dst : ℤ)+i.val).toNat=dst+i.val := by omega
      have an : src+i.val≠140 := by omega
      have src_i : a (src+i.val)=x i := l i le_rfl
      refine ⟨evalBlock SlideCopy.ops a,4,Steps.block _ ?_,le_rfl,?_⟩
      · simp [safeBlock,SlideCopy.ops,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
          Finsupp.update_apply,ap,bp,ix,sloc,dloc,an,src_i]
        (repeat' apply And.intro) <;> first
          | omega
          | exact wide i
          | exact abBelow (by omega)
          | exact bitsBelow (by omega)
          | (rw [← Nat.cast_add]; exact bitsBelow (by omega))
      · let S : Finset ℕ := {140,141,dst+i.val}
        have fr : SameOutside S a (evalBlock SlideCopy.ops a) := evalBlock_frame (by
          simp [SlideCopy.ops,S,writesIn,Op.writeAddress,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,bp,ix,dloc])
        have cut : S⊆SlideCopy.area dst n := by
          intro z hit
          rcases Finset.mem_insert.mp hit with rfl|hit
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          rcases Finset.mem_insert.mp hit with rfl|hit
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          obtain rfl : z=dst+i.val := Finset.mem_singleton.mp hit
          exact Finset.mem_union_right _ (by simp)
        refine ⟨fr.mono cut,⟨⟨(fr 161 (by simp [S]; omega)).trans len,(fr 164 (by simp [S]; omega)).trans ap,
          (fr 166 (by simp [S]; omega)).trans bp⟩,ha,hb,sep,?_,?_⟩,(fr 178 (by simp [S]; omega)).trans ix⟩
        · intro j bound; exact (fr _ (by simp [S]; have := j.isLt; omega)).trans (l j (by omega))
        · intro j bound
          by_cases eq : j=i
          · subst j
            simp [SlideCopy.ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,ap,bp,sloc,dloc,an,
              src_i]
          · have ne : j.val≠i.val := fun e => eq (Fin.ext e)
            exact (fr _ (by simp [S,ne]; omega)).trans (r j (by omega)))
  apply go.weaken
  · intro u h; exact ⟨⟨h.size,h.source,h.dest⟩,h.sourceHigh,h.destHigh,h.forward,fun i _ => h.data i,by simp⟩
  · intro _ _ _ _ h i; exact h.2.2.2.2.2 i i.isLt
  · exact fun _ h => h
  · exact le_rfl

open SlideMemory (Slice Known Journal reg field basis) in
/-- The copy kernel as a public rule on known slices. -/
theorem copyRuleP (w : Window) {n} (x : Fin n → ℤ) (src dst : ℕ) (high : 256<w.hi) (hs : 257<src) (hd : 257<dst)
    (sep : dst ≤ src ∨ src+n ≤ dst) (srcEnd : src+n ≤ w.hi) (dstEnd : dst+n ≤ w.hi)
    (wide : ∀ i, bits (x i) ≤ (w.env 0).width) :
    PRule w SlideCopy.code (SlideCopy.area dst n) [reg 161 n,reg 164 src,reg 166 dst,⟨src,n,x⟩] [⟨dst,n,x⟩]
      (2+(n*(4+6)+3)) := by
  apply (copyCodeP w x src dst high hs srcEnd dstEnd wide).weaken
  · intro u h
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
    exact ⟨h.1,h.2.1,h.2.2.1,hs,hd,sep,h.2.2.2⟩
  · intro _ v _ _ h; exact ⟨h,trivial⟩
  · exact fun _ h => h
  · exact le_rfl

macro "copy_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr <;> simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,
        SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,show ctl=256 from rfl] <;> omega)
    | (apply SlideMemory.park_plane; intro _ _ _; simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,
        SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,show ctl=256 from rfl] at * <;> omega)))
macro "copy_writes" : tactic => `(tactic|
  (intro i h; simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,SlideMemory.copyWrites,
    SlideMemory.fieldWrites,SlideDescriptors.bank,show ctl=256 from rfl] at h ⊢; omega))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· copy_reads); (· copy_writes)))
open SlideMemory (Slice Known Journal reg field basis) in
/-- `SlideMemory.copyPlane` in the public window. -/
theorem copyPlaneP (w : Window) {m d} (A : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257<fp) (hs : 257<src)
    (hd : 257<dst) (apart : src+2*(m*d) ≤ fp+48 ∨ fp+48<src) (si : ss≠48) (di : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d) ≤ dst) (slots : fp+50<w.hi) (hms : ms<50) (hds : ds<50)
    (hss : ss<50) (hts : ts<50) (mb : m<w.hi) (db : d<w.hi)
    (srcEnd : src+2*(m*d) ≤ w.hi) (dstEnd : dst+2*(m*d) ≤ w.hi) (srcLt : src<w.hi) (dstLt : dst<w.hi)
    (wide : ∀ i, bits (SlideWire.word A i) ≤ (w.env 0).width) :
    PRule w (SlideMatrices.copyMat ms ds ss ts) (SlideMemory.copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A] [basis dst A]
      (11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0))))) := by
  apply beginP
  stp advanceP (PFrag.weaken (twoWordsP w fp 48 ms ds m d hf (by omega) (by omega) (by omega) mb db (by omega))
    (P' := Known [reg 3 fp,field fp ms m,field fp ds d]) (Q' := Known [field fp 48 (2*(m*d))])
    (fun _ h => h) (fun _ _ _ _ h => by rw [two_mul]; exact h) (fun _ h => h) le_rfl)
  stp advanceP (loadP w fp 48 (2*(m*d)) 161 hf (by omega) (by omega))
  stp advanceP (loadP w fp ss src 164 hf (by omega) (by omega))
  stp advanceP (loadP w fp ts dst 166 hf (by omega) (by omega))
  have cr : PRule w SlideCopy.code (SlideCopy.area dst (2*(m*d)))
      [reg 161 (2*(m*d)),reg 164 src,reg 166 dst,basis src A] [basis dst A] (2+(2*(m*d)*(4+6)+3)) :=
    copyRuleP w (SlideWire.word A) src dst (by omega) hs hd sep srcEnd dstEnd wide
  stp advanceP cr
  exact finishP (by copy_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
