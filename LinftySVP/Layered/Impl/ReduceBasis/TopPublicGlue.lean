import LinftySVP.Layered.Impl.ReduceBasis.TopOpen
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallLayout
import LinftySVP.Layered.Impl.ReduceBasis.SlideStraightCost

/-! Rules in the caller's actual public window. The count is explicit and no
existential budget is chosen; every read address, written address and
operand of the straight frame glue is checked against the window itself. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known Journal reg field)
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

/-- A same-run execution in the window w itself, with explicit count. -/
def PFrag (w : Window) (t : Text) (D : Finset ℕ) (P Q : Memory → Prop) (fee : ℕ) : Prop :=
  ∀ u, P u → ∃ v k, Steps w t u v k ∧ k ≤ fee ∧ SameOutside D u v ∧ Q v

abbrev PRule (w : Window) (t : Text) (D : Finset ℕ) (needs gives : List Slice) (fee : ℕ) :=
  PFrag w t D (Known needs) (Known gives) fee

theorem PFrag.seq {w a b D P Q S f g} (x : PFrag w a D P Q f) (y : PFrag w b D Q S g) :
    PFrag w (.seq a b) D P S (f+g) := by
  intro u h
  obtain ⟨v,i,s,bi,fr,hv⟩ := x u h
  obtain ⟨z,j,t,bj,fz,hz⟩ := y v hv
  exact ⟨z,i+j,s.seq t,Nat.add_le_add bi bj,fr.trans fz,hz⟩

theorem PFrag.weaken {w t D P Q f} (x : PFrag w t D P Q f) {P' Q' : Memory → Prop} {D' : Finset ℕ} {f' : ℕ}
    (pre : ∀ u, P' u → P u) (post : ∀ u v, P' u → SameOutside D u v → Q v → Q' v) (inc : D ⊆ D') (le : f ≤ f') :
    PFrag w t D' P' Q' f' := by
  intro u h
  obtain ⟨v,k,s,bk,fr,hv⟩ := x u (pre u h)
  exact ⟨v,k,s,bk.trans le,fr.mono inc,post u v h fr hv⟩

theorem beginP {w t E xs ys f} (run : PFrag w t E (Journal.At (.entry xs)) (Known ys) f) :
    PRule w t E xs ys f :=
  fun u h => run u (fun _ hx => SlideMemory.known_of_mem h hx)

theorem advanceP {w t rest D E needs outputs j Q f g} (r : PRule w t D needs outputs f)
    (read : Journal.Reads j needs) (inc : D ⊆ E)
    (next : PFrag w rest E (Journal.At (j.write D outputs)) Q g) : PFrag w (.seq t rest) E j.At Q (f+g) := by
  intro u h
  obtain ⟨v,i,s,bi,fr,out⟩ := r u (Journal.read h read)
  obtain ⟨z,k,t',bk,fz,hz⟩ := next v (Journal.record h fr out)
  exact ⟨z,i+k,s.seq t',Nat.add_le_add bi bk,(fr.mono inc).trans fz,hz⟩

/-- `stepP (rd) (wr) t`: apply the chain rule `t`, closing its read and write side goals by `rd`, `wr`. -/
macro "stepP " "(" rd:tacticSeq ") " "(" wr:tacticSeq ") " t:term : tactic => `(tactic| (apply $t; (· $rd); (· $wr)))

/-- Last rule of a chain without a trailing skip. -/
theorem lastP {w t D E needs outputs j xs f} (r : PRule w t D needs outputs f)
    (read : Journal.Reads j needs) (inc : D ⊆ E) (final : Journal.Reads (j.write D outputs) xs) :
    PFrag w t E j.At (Known xs) f := by
  intro u h
  obtain ⟨v,i,s,bi,fr,out⟩ := r u (Journal.read h read)
  exact ⟨v,i,s,bi,fr.mono inc,Journal.read (Journal.record h fr out) final⟩

theorem finishP {w j E xs} (read : Journal.Reads j xs) : PFrag w .skip E j.At (Known xs) 0 :=
  fun u h => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,Journal.read h read⟩

theorem bitsBelow {w : Window} {x : ℕ} (h : x < w.hi) : bits (x : ℤ) ≤ (w.env 0).width := by
  change (x : ℤ).natAbs.size ≤ w.width+(max w.hi 0).size+2
  have e : (x : ℤ).natAbs=x := by simp
  rw [e,Nat.max_zero]
  have := Nat.size_le_size h.le
  omega

theorem abBelow {w : Window} {x : ℕ} (h : x < w.hi) : addressBits x ≤ (w.env 0).width := by
  change x.size ≤ w.width+(max w.hi 0).size+2
  rw [Nat.max_zero]
  have := Nat.size_le_size h.le
  omega

macro "window_close" : tactic => `(tactic| ((repeat' apply And.intro) <;> first
  | omega
  | exact abBelow (by omega)
  | exact bitsBelow (by omega)
  | (rw [← Nat.cast_add]; exact bitsBelow (by omega))
  | (rw [← Nat.cast_mul]; exact bitsBelow (by omega))))

/-! ### Window-checked leaves -/

theorem loadP (w : Window) (fp s n : ℕ) (r : MV.R) (hp : 257<fp) (slot : fp+s<w.hi) (val : n<w.hi) :
    PRule w (SlideWorkspace.get s r) {155,r.val} [reg 3 fp,field fp s n] [reg r.val n] 3 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds] at h
  obtain ⟨h3,hs⟩ := h
  have loc : ((fp : ℤ)+s).toNat=fp+s := by omega
  have ne : fp+s≠155 := by omega
  refine ⟨evalBlock (SlideWorkspace.getOps s r) u,3,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,SlideWorkspace.getOps,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,h3,hs,loc,ne]
    window_close
  · exact evalBlock_frame (by simp [SlideWorkspace.getOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,SlideWorkspace.getOps,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,h3,hs,loc,ne]

theorem storeP (w : Window) (fp s n : ℕ) (r : MV.R) (nr : r.val≠155) (hp : 257<fp) (slot : fp+s<w.hi)
    (val : n<w.hi) :
    PRule w (SlideWorkspace.put s r) {155,fp+s} [reg 3 fp,reg r.val n] [field fp s n] 3 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨h3,hr⟩ := h
  have loc : ((fp : ℤ)+s).toNat=fp+s := by omega
  refine ⟨evalBlock (SlideWorkspace.putOps s r) u,3,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,SlideWorkspace.putOps,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,h3,hr,loc,nr]
    window_close
  · exact evalBlock_frame (by simp [SlideWorkspace.putOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,h3,loc])
  · simp [SlideMemory.known_cons,field,SlideMemory.scalar_holds,SlideWorkspace.putOps,evalBlock,Named.Op.lower,
      bank,Op.eval,Finsupp.update_apply,h3,hr,nr,loc]

/-- A register constant. -/
theorem constP (w : Window) (r : MV.R) (n : ℕ) (high : 256<w.hi) (val : n<w.hi) :
    PRule w (MV.op (.const r (n : ℤ))) {r.val} [] [reg r.val n] 1 := by
  intro u _
  refine ⟨evalBlock [.const r (n : ℤ)] u,1,?_,le_rfl,?_,?_⟩
  · exact Steps.atom (.const r (n : ℤ)) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
      window_close)
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

theorem PFrag.fee {w t D P Q f f'} (x : PFrag w t D P Q f) (le : f ≤ f') : PFrag w t D P Q f' :=
  x.weaken (fun _ h => h) (fun _ _ _ _ h => h) (fun _ h => h) le

/-- Register-only straight blocks of the frame macros. -/
theorem bumpP (w : Window) (x n : ℕ) (high : 256<w.hi) (sum : x+n<w.hi) :
    PRule w (Layered.block [.const 153 (n : ℤ),.add 152 152 153]) {152,153} [reg 152 x] [reg 152 (x+n)] 2 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  refine ⟨evalBlock [.const 153 (n : ℤ),.add 152 152 153] u,2,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,h]
    window_close
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]

theorem sumP (w : Window) (x y : ℕ) (high : 256<w.hi) (sum : x+y<w.hi) :
    PRule w (MV.op (.add 152 152 153)) {152} [reg 152 x,reg 153 y] [reg 152 (x+y)] 1 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨hx,hy⟩ := h
  refine ⟨evalBlock [.add 152 152 153] u,1,?_,le_rfl,?_,?_⟩
  · exact Steps.atom (.add 152 152 153) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,hx,hy]
      window_close)
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hx,hy]

theorem doubleP (w : Window) (x y : ℕ) (high : 256<w.hi) (hxw : x<w.hi) (hyw : y<w.hi)
    (sum : x*y+x*y<w.hi) :
    PRule w (Layered.block [.mul 152 152 153,.add 152 152 152]) {152} [reg 152 x,reg 153 y]
      [reg 152 (x*y+x*y)] 2 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨hx,hy⟩ := h
  refine ⟨evalBlock [.mul 152 152 153,.add 152 152 152] u,2,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,hx,hy]
    window_close
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hx,hy]

theorem openBlockP (w : Window) (p fp n : ℕ) (hp : 257<p) (hf : fp<w.hi) (pb : p+2<w.hi) (nb : n<w.hi) :
    PRule w (Layered.block openOps) {3,140,141,142}
      [reg 0 p,reg 1 257,reg 257 fp,reg (p+1) n] [reg 3 fp,reg 141 n,reg 140 (p+2)] 5 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨h0,h1,h257,hn⟩ := h
  have neq : p+1≠3 ∧ p+1≠140 ∧ p+1≠142 := by omega
  have ix : ((p : ℤ)+1).toNat=p+1 := by omega
  refine ⟨evalBlock openOps u,5,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,openOps,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,h0,h1,h257,hn,ix,neq.1,neq.2.1,neq.2.2]
    window_close
  · exact evalBlock_frame (by simp [openOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,openOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      h0,h1,h257,hn,ix,neq.1,neq.2.1,neq.2.2]
    ring

theorem cursorBlockP (w : Window) (fp : ℕ) (hp : 257<fp) (hf : fp+96<w.hi) :
    PRule w (Layered.block cursorOps) {142} [reg 3 fp] [reg 142 (fp+96)] 2 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  refine ⟨evalBlock cursorOps u,2,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,cursorOps,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,h,SlideCalls.frameWords]
    window_close
  · exact evalBlock_frame (by simp [cursorOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,cursorOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      h,SlideCalls.frameWords]

macro "glue_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (SlideMemory.park_scalar ..).mpr <;> simp <;> omega))
macro "glue_writes" : tactic => `(tactic| (intro i h; simp [rootWrites] at h ⊢; omega))
macro "glue_step " t:term : tactic => `(tactic| stepP (glue_reads) (glue_writes) advanceP $t)
macro "glue_last " t:term : tactic => `(tactic| (stepP (glue_reads) (glue_writes) lastP $t; (· glue_reads)))

/-! ### Frame macros -/

theorem setP (w : Window) (fp i n : ℕ) (hp : 257<fp) (slot : fp+i<w.hi) (val : n<w.hi) :
    PRule w (SlideWorkspace.set i (n : ℤ)) {152,155,fp+i} [reg 3 fp] [field fp i n] 4 := by
  apply beginP
  refine PFrag.fee (f := 1+3) ?_ (by norm_num)
  glue_step (constP w 152 n (by omega) val)
  glue_last (storeP w fp i n 152 (by decide) hp slot val)

theorem moveP (w : Window) (fp dst src x : ℕ) (hp : 257<fp) (s1 : fp+src<w.hi) (s2 : fp+dst<w.hi)
    (val : x<w.hi) :
    PRule w (SlideWorkspace.move dst src) {152,155,fp+dst} [reg 3 fp,field fp src x] [field fp dst x] 6 := by
  apply beginP
  refine PFrag.fee (f := 3+3) ?_ (by norm_num)
  glue_step (loadP w fp src x 152 hp s1 val)
  glue_last (storeP w fp dst x 152 (by decide) hp s2 val)

theorem offsetP (w : Window) (fp dst a x n : ℕ) (hp : 257<fp) (s1 : fp+a<w.hi) (s2 : fp+dst<w.hi)
    (val : x+n<w.hi) :
    PRule w (SlideWorkspace.offset dst a n) {152,153,155,fp+dst} [reg 3 fp,field fp a x]
      [field fp dst (x+n)] 8 := by
  apply beginP
  refine PFrag.fee (f := 3+(2+(3+0))) ?_ (by norm_num)
  glue_step (loadP w fp a x 152 hp s1 (by omega))
  glue_step (bumpP w x n (by omega) val)
  glue_step (storeP w fp dst (x+n) 152 (by decide) hp s2 val)
  exact finishP (by glue_reads)

theorem addSlotP (w : Window) (fp dst a b x y : ℕ) (hp : 257<fp) (s1 : fp+a<w.hi) (s2 : fp+b<w.hi)
    (s3 : fp+dst<w.hi) (val : x+y<w.hi) :
    PRule w (SlideWorkspace.addSlot dst a b) {152,153,155,fp+dst} [reg 3 fp,field fp a x,field fp b y]
      [field fp dst (x+y)] 10 := by
  apply beginP
  refine PFrag.fee (f := 3+(3+(1+(3+0)))) ?_ (by norm_num)
  glue_step (loadP w fp a x 152 hp s1 (by omega))
  glue_step (loadP w fp b y 153 hp s2 (by omega))
  glue_step (sumP w x y (by omega) val)
  glue_step (storeP w fp dst (x+y) 152 (by decide) hp s3 val)
  exact finishP (by glue_reads)

theorem twoWordsP (w : Window) (fp dst m d x y : ℕ) (hp : 257<fp) (s1 : fp+m<w.hi) (s2 : fp+d<w.hi)
    (s3 : fp+dst<w.hi) (hx : x<w.hi) (hy : y<w.hi) (val : x*y+x*y<w.hi) :
    PRule w (SlideWorkspace.twoWords dst m d) {152,153,155,fp+dst} [reg 3 fp,field fp m x,field fp d y]
      [field fp dst (x*y+x*y)] 11 := by
  apply beginP
  refine PFrag.fee (f := 3+(3+(2+(3+0)))) ?_ (by norm_num)
  glue_step (loadP w fp m x 152 hp s1 hx)
  glue_step (loadP w fp d y 153 hp s2 hy)
  glue_step (doubleP w x y (by omega) hx hy val)
  glue_step (storeP w fp dst (x*y+x*y) 152 (by decide) hp s3 val)
  exact finishP (by glue_reads)

theorem allocP (w : Window) (fp out size c s : ℕ) (hp : 257<fp) (s1 : fp+out<w.hi) (s2 : fp+size<w.hi)
    (s3 : fp+11<w.hi) (val : c+s<w.hi) (no : out≠11) (ns : size≠out) :
    PRule w (SlideCalls.alloc out size) {152,153,155,fp+out,fp+11}
      [reg 3 fp,field fp 11 c,field fp size s] [field fp out c,field fp 11 (c+s)] 16 := by
  apply beginP
  refine PFrag.fee (f := 6+10) ?_ (by norm_num)
  glue_step (moveP w fp out 11 c hp s3 s1 (by omega))
  glue_last (addSlotP w fp 11 11 size c s hp s3 s2 s3 val)

theorem matrixP (w : Window) (fp out m d x y c : ℕ) (hp : 257<fp) (s1 : fp+out<w.hi) (s2 : fp+m<w.hi)
    (s3 : fp+d<w.hi) (s4 : fp+50<w.hi) (hx : x<w.hi) (hy : y<w.hi) (val : c+(x*y+x*y)<w.hi)
    (no : out≠11) (n50 : out≠50) :
    PRule w (SlideCalls.matrix out m d) {152,153,155,fp+50,fp+out,fp+11}
      [reg 3 fp,field fp m x,field fp d y,field fp 11 c]
      [field fp 50 (x*y+x*y),field fp out c,field fp 11 (c+(x*y+x*y))] 27 := by
  apply beginP
  refine PFrag.fee (f := 11+16) ?_ (by norm_num)
  glue_step (twoWordsP w fp 50 m d x y hp s2 s3 s4 hx hy (by omega))
  glue_last (allocP w fp out 50 c (x*y+x*y) hp s1 s4 (by omega) val no (by omega))

/-! ### The root entry in the public window -/

/-- Number of real instructions of the fixed entry text. -/
def enterSteps : ℕ := 5+(3+(3+(3+(2+(3+(4+(4+(4+(27+(6+(8+(16+(27+(27+(3+0)))))))))))))))

/-- The final cursor and the four root allocations, exactly as written. -/
def enterCursor (fp n : ℕ) := fp+96+(n*n+n*n)+5+n+(n*n+n*n)+(n*n+n*n)

theorem enterChain (w : Window) (p fp n : ℕ) (hp : 257<p) (hf : 257<fp)
    (top : fp+101+n+6*(n*n)<w.hi) (pb : p+2<w.hi) :
    PRule w enter (rootWrites fp) [reg 0 p,reg 1 257,reg 257 fp,reg (p+1) n]
      [reg 3 fp,field fp 0 n,field fp 1 n,field fp 2 (p+2),field fp 40 0,field fp 41 1,field fp 6 0,
        field fp 19 (fp+96),field fp 24 (fp+96+(n*n+n*n)),field fp 20 (fp+96+(n*n+n*n)+5),
        field fp 22 (fp+96+(n*n+n*n)+5+n),field fp 23 (fp+96+(n*n+n*n)+5+n+(n*n+n*n)),
        field fp 11 (enterCursor fp n),reg 9 n] enterSteps := by
  apply beginP
  unfold enterSteps enterCursor
  glue_step (openBlockP w p fp n hp (by omega) pb (by omega))
  glue_step (storeP w fp 0 n 141 (by decide) hf (by omega) (by omega))
  glue_step (storeP w fp 1 n 141 (by decide) hf (by omega) (by omega))
  glue_step (storeP w fp 2 (p+2) 140 (by decide) hf (by omega) pb)
  glue_step (cursorBlockP w fp hf (by omega))
  glue_step (storeP w fp 11 (fp+96) 142 (by decide) hf (by omega) (by omega))
  glue_step (setP w fp 40 0 hf (by omega) (by omega))
  glue_step (setP w fp 41 1 hf (by omega) (by omega))
  glue_step (setP w fp 6 0 hf (by omega) (by omega))
  glue_step (matrixP w fp 19 0 1 n n (fp+96) hf (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by decide) (by decide))
  glue_step (moveP w fp 24 11 (fp+96+(n*n+n*n)) hf (by omega) (by omega) (by omega))
  glue_step (offsetP w fp 11 11 (fp+96+(n*n+n*n)) 5 hf (by omega) (by omega) (by omega))
  glue_step (allocP w fp 20 1 (fp+96+(n*n+n*n)+5) n hf (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide))
  glue_step (matrixP w fp 22 1 1 n n (fp+96+(n*n+n*n)+5+n) hf (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by decide))
  glue_step (matrixP w fp 23 0 1 n n (fp+96+(n*n+n*n)+5+n+(n*n+n*n)) hf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by decide) (by decide))
  glue_step (loadP w fp 1 n 9 hf (by omega) (by omega))
  exact finishP (by glue_reads)

private theorem castEq {v : Memory} {i x y : ℕ} (h : v i=(x : ℤ)) (e : x=y) : v i=(y : ℤ) := by
  rw [h,e]

/-- The entry phase runs in the caller's public window itself, with its
exact instruction count and the canonical first loop state. -/
theorem enterPublic {a : Input} (w : Window) (A : RationalBasis a.n) :
    Phase w enter (fun u => holds ((Request.reduceBasis A).input w) u) (RoundState w A 0) enterSteps := by
  intro u entry
  obtain ⟨head,basis,room,_⟩ := BasisPacket.entry A entry
  have hi := w.above
  set fp := frameBase w a.n with hfp
  have fpEq : fp=w.ptr+BasisPacket.length a.n+1 := rfl
  have hf : 257<fp := by omega
  have num := numericRoom fp a.n a.S
  have lim : LLL.limit (workBase fp a.n) a.n a.n=workBase fp a.n+4+14*a.n+12*(a.n*a.n) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
      SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    ring
  have base := rootWords fp a.n
  have top : fp+101+a.n+6*(a.n*a.n)<w.hi := by omega
  have len : BasisPacket.length a.n=1+2*a.n*a.n := rfl
  have pb : w.ptr+2<w.hi := by omega
  have needs : Known [reg 0 w.ptr,reg 1 257,reg 257 fp,reg (w.ptr+1) a.n] u := by
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds]
    exact ⟨head.base,head.brkReg,head.brk,head.dim⟩
  obtain ⟨v,k,st,bk,fr,out⟩ := enterChain w w.ptr fp a.n hi hf top pb u needs
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds] at out
  obtain ⟨o3,o0,o1,o2,o40,o41,o6,o19,o24,o20,o22,o23,o11,o9⟩ := out
  have wide : rootWrites fp⊆footprint w := by
    intro i h; simp only [rootWrites,footprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range] at *; omega
  refine ⟨v,k,st,bk,fr.mono wide,?_⟩
  have before (i : ℕ) (lo : i < 3 ∨ 256 < i) (ending : i < fp) : v i=u i := fr _ (by simp [rootWrites]; omega)
  have cap : w.ptr+2+2*(a.n*a.n)=fp := by rw [fpEq,len]; ring
  refine ⟨⟨(before _ (by simp) (by omega)).trans head.base,(before _ (by simp) (by omega)).trans head.brkReg,
    (before _ (by simp) (by omega)).trans head.top,(before _ (by simp) (by omega)).trans head.brk,head.room,
    (before _ (by omega) (by omega)).trans head.head,(before _ (by omega) (by omega)).trans head.dim⟩,
    ?_,o3,?_,by simpa using o9⟩
  · intro i j
    have ij := Gram.index_lt i j
    change i.val*a.n+j.val<a.n*a.n at ij
    exact ⟨(before _ (by omega) (by omega)).trans (basis i j).num,(before _ (by omega) (by omega)).trans (basis i j).den⟩
  · intro f mem
    simp only [rootFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [SlideCalls.rows,SlideCalls.rank,SlideCalls.B,SlideCalls.origin,SlideCalls.zeroSlot,
        SlideCalls.oneSlot,projection,queryRecord,coeff,embedded,product,SlideCalls.cursor,Nat.add_zero] at * <;>
      first
      | assumption
      | exact castEq o24 (by unfold recordBase projectBase SlideCalls.frameWords; ring)
      | exact castEq o20 (by unfold coeffBase recordBase projectBase SlideCalls.frameWords; ring)
      | exact castEq o22 (by unfold embedBase coeffBase recordBase projectBase SlideCalls.frameWords; ring)
      | exact castEq o23 (by unfold productBase embedBase coeffBase recordBase projectBase SlideCalls.frameWords; ring)
      | exact castEq o11 (by unfold enterCursor; rw [base]; ring)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
