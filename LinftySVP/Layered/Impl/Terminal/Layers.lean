import LinftySVP.Layered.Impl.Terminal.BinaryPass

/-! All n binary suffix layers in the real count/link arena. A layer grows
only into its two next slices, leaving the histogram, leaf links and parked
caller intact. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy
open Algorithm Structured Kit ReduceBasis Search PrefixRuntimeScheduler
open private Machine.nextLayer from LinftySVP.Layered.Impl.Terminal.Buckets
open private Pass.startSet Pass.endSet from LinftySVP.Layered.Impl.Terminal.BinaryPass

def countBase (a : Arena) (k : ℕ) := a.counts+k*a.pitch
def linkBase (a : Arena) (k : ℕ) := a.links+3*(k*a.pitch)

structure Geometry (a : Arena) (w : Window) : Prop where
  high : 257 < a.counts
  counts : countBase a (a.depth+1) ≤ a.links
  links : linkBase a (a.depth+1) ≤ w.hi

structure Prefix (a : Arena) (f : ℕ → ℕ) (k : ℕ) (m : Memory) : Prop where
  row : ∀ t ≤ k, ∀ i < a.pitch, m (a.countAt t i) = (layerValues 2 f t i : ℤ)
  links : ∀ t < k, ∀ i < a.pitch, let j := firstIndex (2^t) i
    m (a.linkAt (t+1) i) = m (a.countAt t j) ∧
    m (a.linkAt (t+1) i+1) = (a.linkAt t j : ℤ) ∧
    m (a.linkAt (t+1) i+2) = (a.linkAt t (j+2^t) : ℤ)

def layerRegs : Finset ℕ := insert 161 (Pass.startSet ∪ insert 164 Cell.regs ∪ Pass.endSet)
def layerWrites (a : Arena) := layerRegs ∪ (Finset.Ico (countBase a 1) (countBase a (a.depth+1)) ∪
  Finset.Ico (linkBase a 1) (linkBase a (a.depth+1)))

private theorem count_succ (a : Arena) (k : ℕ) : countBase a (k+1) = countBase a k+a.pitch := by
  simp [countBase,Nat.succ_mul,Nat.add_assoc]
private theorem link_succ (a : Arena) (k : ℕ) : linkBase a (k+1) = linkBase a k+3*a.pitch := by
  unfold linkBase; ring

private theorem limits {a : Arena} {w : Window} (g : Geometry a w) {k : ℕ} (hk : k < a.depth) :
    Pass.Bounds w (countBase a k) (linkBase a k) a.pitch (2^k) := by
  obtain ⟨lo,c,l⟩ := g
  have mon := Nat.mul_le_mul_right a.pitch (show k+2 ≤ a.depth+1 by omega)
  simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] at mon
  change a.counts+(a.depth+1)*a.pitch ≤ a.links at c
  change a.links+3*((a.depth+1)*a.pitch) ≤ w.hi at l
  simp only [Nat.add_mul,Nat.one_mul] at c l
  refine ⟨by unfold countBase; omega,Nat.two_pow_pos _,Nat.two_pow_pos _,?_,?_,?_⟩
  · rw [← pow_succ']; exact pow_dvd_pow _ hk
  · unfold countBase linkBase; omega
  · unfold linkBase; omega

private theorem regs_low {j : ℕ} (hj : 256 < j) : j ∉ layerRegs := by
  simp [layerRegs,Pass.startSet,Pass.endSet,Cell.regs,show ctl = 256 by rfl]; omega

private theorem subset {a : Arena} {k : ℕ} (hk : k < a.depth) :
    Pass.writes (countBase a k) (linkBase a k) a.pitch ⊆ layerWrites a := by
  have prev := Nat.mul_le_mul_right a.pitch (Nat.succ_le_succ hk)
  change (k+1+1)*a.pitch ≤ (a.depth+1)*a.pitch at prev
  simp only [Nat.add_mul,Nat.one_mul] at prev
  intro j hj
  simp only [Pass.writes,Pass.changed,Finset.mem_union,Finset.mem_insert,Finset.mem_Ico] at hj
  simp only [layerWrites,layerRegs,Finset.mem_insert,Finset.mem_union,Finset.mem_Ico]
  rcases hj with (s|h)|e
  · tauto
  · rcases h with (r|r)|c|l
    · tauto
    · tauto
    · simp only [countBase,Nat.add_mul,Nat.one_mul,Nat.one_mul] at c ⊢
      omega
    · simp only [linkBase,Nat.add_mul,Nat.one_mul] at l ⊢
      omega
  · tauto

private theorem extend {a : Arena} {w : Window} {m v : Memory} {f : ℕ → ℕ} {k : ℕ} (g : Geometry a w)
    (hk : k < a.depth) (prior : Prefix a f k m)
    (frame : SameOutside (Pass.writes (countBase a k) (linkBase a k) a.pitch) m v)
    (output : ∀ i < a.pitch, Pass.Wrote v (layerValues 2 f k) (linkBase a k)
      (countBase a k+a.pitch) (linkBase a k+3*a.pitch) (2^k) i) : Prefix a f (k+1) v := by
  obtain ⟨high,_,_,_,sep,room⟩ := limits g hk
  have g0 := g.high
  have all := g.counts
  have lc := Nat.mul_le_mul_right a.pitch (show k+2 ≤ a.depth+1 by omega)
  simp only [Nat.add_mul,Nat.one_mul] at lc
  unfold countBase at all
  rw [Nat.add_mul,Nat.one_mul] at all
  have countKeep (t : ℕ) (ht : t ≤ k) (i : ℕ) (hi : i < a.pitch) :
      v (a.countAt t i) = m (a.countAt t i) := by
    have le := Nat.mul_le_mul_right a.pitch ht
    apply frame
    simp only [Pass.writes,Pass.changed,Finset.mem_union,Finset.mem_insert,Finset.mem_Ico]
    simp [Pass.startSet,Pass.endSet,Cell.regs,show ctl=256 by rfl,Arena.countAt,countBase,linkBase] at *
    omega
  have linkKeep (t : ℕ) (ht : t ≤ k) (i : ℕ) (hi : i < a.pitch) (delta : ℕ) (hd : delta ≤ 2) :
      v (a.linkAt t i+delta) = m (a.linkAt t i+delta) := by
    have le := Nat.mul_le_mul_right a.pitch ht
    apply frame
    simp only [Pass.writes,Pass.changed,Finset.mem_union,Finset.mem_insert,Finset.mem_Ico]
    simp [Pass.startSet,Pass.endSet,Cell.regs,show ctl=256 by rfl,Arena.linkAt,countBase,linkBase] at *
    omega
  constructor
  · intro t ht i hi
    by_cases eqn : t=k+1
    · subst t
      have out := (output i hi).1
      rw [Pass.binary_sum _ (Nat.two_pow_pos _) i] at out
      simpa only [Arena.countAt,countBase,Nat.add_mul,Nat.one_mul,Nat.add_assoc,layerValues] using out
    · exact (countKeep t (by omega) i hi).trans (prior.row t (by omega) i hi)
  · intro t ht i hi
    dsimp only
    by_cases eqn : t=k
    · subst t
      have bound := Pass.child_within (Nat.two_pow_pos k) (limits g hk).aligned hi
      have old := (countKeep k le_rfl _ (by omega)).trans (prior.row k le_rfl _ (by omega : firstIndex (2^k) i < a.pitch))
      obtain ⟨_,c,l,r⟩ := output i hi
      rw [old]
      have newBase : a.linkAt (k+1) i = linkBase a k+3*a.pitch+3*i := by unfold Arena.linkAt linkBase; ring
      have child (q : ℕ) : a.linkAt k q = linkBase a k+3*q := by unfold Arena.linkAt linkBase; ring
      rw [newBase,child,child]
      exact ⟨c,l,r⟩
    · obtain ⟨c,l,r⟩ := prior.links t (by omega) i hi
      have bound := Pass.child_within (Nat.two_pow_pos t) (limits g (by omega : t < a.depth)).aligned hi
      rw [countKeep t (by omega) (firstIndex (2^t) i) ((Nat.le_add_right _ _).trans_lt bound)]
      have same : v (a.linkAt (t+1) i) = m (a.linkAt (t+1) i) := by
        simpa only [Nat.add_zero] using linkKeep (t+1) (by omega) i hi 0 (by decide)
      exact ⟨same.trans c,
        (linkKeep (t+1) (by omega) i hi 1 (by decide)).trans l,
        (linkKeep (t+1) (by omega) i hi 2 le_rfl).trans r⟩

private theorem keep_prefix {a : Arena} {w : Window} {m v : Memory} {f k} (g : Geometry a w)
    (h : Prefix a f k m) (same : ∀ j, 256 < j → v j = m j) : Prefix a f k v := by
  have cg := g.high
  have lg : 256 < a.links := by have := g.counts; unfold countBase at this; omega
  constructor
  · intro t ht i hi
    exact (same _ (by unfold Arena.countAt; omega)).trans (h.row t ht i hi)
  · intro t ht i hi
    dsimp only
    obtain ⟨old,left,right⟩ := h.links t ht i hi
    rw [same (a.countAt _ _) (by unfold Arena.countAt; omega)]
    exact ⟨(same _ (by unfold Arena.linkAt; omega)).trans old,
      (same _ (by unfold Arena.linkAt; omega)).trans left,
      (same _ (by unfold Arena.linkAt; omega)).trans right⟩

private theorem keep_stage {src links pitch stride : ℕ} {m v : Memory} (h : Pass.Stage m src links pitch stride)
    (same : ∀ r ∈ ([140,141,157,162,240,241,242,243] : List ℕ), v r = m r) :
    Pass.Stage v src links pitch stride :=
  ⟨(same _ (by decide)).trans h.prevCounts,(same _ (by decide)).trans h.prevLinks,
   (same _ (by decide)).trans h.capacity,(same _ (by decide)).trans h.stepSize,
   (same _ (by decide)).trans h.zero,(same _ (by decide)).trans h.one,
   (same _ (by decide)).trans h.two,(same _ (by decide)).trans h.three⟩

private def LayerInv (a : Arena) (f : ℕ → ℕ) (left : ℕ) (m : Memory) : Prop :=
  ∃ d, d+left=a.depth ∧ m 161 = (left : ℤ) ∧ Pass.Stage m (countBase a d) (linkBase a d) a.pitch (2^d) ∧
    Prefix a f d m

theorem layers_path {a : Arena} {w : Window} {m : Memory} (f : ℕ → ℕ) (g : Geometry a w)
    (bounded : ∀ k ≤ a.depth, ∀ i < a.pitch, layerValues 2 f k i ≤ w.hi)
    (stage : Pass.Stage m a.counts a.links a.pitch 1) (counter : m 161 = a.depth)
    (raw : ∀ i < a.pitch, m (a.counts+i) = (f i : ℤ)) :
    ∃ v k, Steps w (Machine.counted 161 Machine.nextLayer) m v k ∧ k ≤ (31*a.pitch+17)*a.depth+3 ∧
      SameOutside (layerWrites a) m v ∧ Prefix a f a.depth v := by
  have high := g.high
  have boundC := g.counts
  have boundL := g.links
  have pitchPos : 0 < a.pitch := Nat.two_pow_pos _
  have depthLt : a.depth < a.pitch := Nat.lt_two_pow_self
  have scaled : a.pitch ≤ (a.depth+1)*a.pitch := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have size : a.pitch ≤ w.hi := by unfold linkBase at boundL; omega
  have reg : ctl < w.hi := by change 256 < _; unfold countBase at boundC; unfold linkBase at boundL; omega
  have ctlIn : ctl ∈ layerWrites a := Finset.mem_union_left _ (by simp [layerRegs,Cell.regs])
  have init : LayerInv a f a.depth m := by
    refine ⟨0,by omega,counter,by simpa [countBase,linkBase] using stage,⟨?_,by intros; omega⟩⟩
    intro k hk i hi
    obtain rfl : k=0 := by omega
    simpa only [Arena.countAt,Nat.zero_mul,Nat.add_zero,layerValues] using raw i hi
  have guard {n t} (inv : LayerInv a f n t) : t 161 = (n : ℤ) := inv.choose_spec.2.1
  have width {n t} (inv : LayerInv a f n t) : bits (t 161) ≤ (w.env 0).width :=
    guard inv ▸ Merge.Rank.address_word w (by obtain ⟨d,eqn,_⟩ := inv; omega)
  have control {n t} (inv : LayerInv a f n t) : LayerInv a f n (t.update ctl 1) := by
    obtain ⟨d,eqn,cn,st,rows⟩ := inv
    have keep (i : ℕ) (ne : i ≠ 256) : (t.update ctl 1) i = t i := by
      simp [Finsupp.update_apply,show ctl=256 by rfl,ne]
    exact ⟨d,eqn,(keep 161 (by decide)).trans cn,keep_stage st
      (fun r hr => keep r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; omega)),
      keep_prefix g rows (fun _ hj => keep _ (by omega))⟩
  have step {k t} (inv : LayerInv a f (k+1) t) :
      ∃ v j, Steps w (.seq Machine.nextLayer (.atom (.sub 161 161 Machine.one))) t v j ∧
        j ≤ 31*a.pitch+14 ∧ SameOutside (layerWrites a) t v ∧ LayerInv a f k v := by
    obtain ⟨d,eqn,cn,st,rows⟩ := inv
    have hd : d < a.depth := by omega
    have bs := limits g hd
    let vals := layerValues 2 f d
    have nextVal (i : ℕ) : Pass.count vals (2^d) i = layerValues 2 f (d+1) i :=
      Pass.binary_sum vals (Nat.two_pow_pos _) i
    have ok (i : ℕ) (hi : i < a.pitch) : vals i ≤ w.hi ∧ Pass.count vals (2^d) i ≤ w.hi :=
      ⟨bounded _ (by omega) i hi,nextVal i ▸ bounded _ (by omega) i hi⟩
    obtain ⟨u,j,pass,cost,same,next,body⟩ := Pass.nextLayer_path vals bs st ok (fun i hi => rows.row d le_rfl i hi)
    have pp := extend g hd rows same body
    have cs := bs.above
    have sep := bs.separate
    have uc : u 161 = ((k+1 : ℕ) : ℤ) := (same _ (by
      simp [Pass.writes,Pass.startSet,Pass.endSet,Pass.changed,Cell.regs,show ctl=256 by rfl]; omega)).trans cn
    have one := next.one
    have kw : bits ((k : ℤ)+1) ≤ (w.env 0).width := by
      simpa using Merge.Rank.address_word w (show k+1 ≤ w.hi by omega)
    have ow : bits 1 ≤ (w.env 0).width := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
    let v := u.update 161 k
    have dec : Steps w (.atom (.sub 161 161 Machine.one)) u v 1 := by
      simpa [v,Machine.one,Named.Op.lower,bank,Op.eval,uc,one] using
        Steps.atom (w := w) (m := u) (.sub (161 : Fin 256) 161 Machine.one) (by intro r e; cases e) (by
          simp [safeOp,Machine.one,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,uc,one,ow,kw]
          change 256 < w.hi at reg; omega)
    have keep (i : ℕ) (ni : i ≠ 161) : v i = u i := by simp [v,Finsupp.update_apply,ni]
    have st' := keep_stage next (fun r hr => keep r (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; omega))
    refine ⟨v,j+1,pass.seq dec,by omega,(same.mono (subset hd)).update (Finset.mem_union_left _ (by simp [layerRegs])) _,
      d+1,by omega,by simp [v],?_, keep_prefix g pp (fun _ hi => keep _ (by omega))⟩
    simpa only [count_succ,link_succ,pow_succ',Nat.mul_comm (2^d) 2] using st'
  obtain ⟨v,k,path,cost,frame,d,eqn,_,_,rows⟩ := countDown (counter := (161 : Fin 256)) (LayerInv a f)
    (31*a.pitch+14) reg ctlIn guard width control step init
  exact ⟨v,k,path,cost,frame,(show d = a.depth by omega) ▸ rows⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy
