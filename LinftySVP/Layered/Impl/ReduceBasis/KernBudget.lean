import LinftySVP.Layered.Impl.ReduceBasis.SizeContract

/-! Array-kernel paths with explicitly bounded budgets. `BPath T X t s u S`
is a path whose step count is at most `S`, whose addresses stay below `T`
and whose operands have at most `X` bits. No budget is chosen by
`Classical.choice`: every bound is a closed expression. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Kit ArrayKernel

/-- An explicitly bounded budget. -/
structure Bd (b : Budget) (S T X : ℕ) : Prop where
  steps : b.steps ≤ S
  top : b.top ≤ T
  width : b.width ≤ X

theorem Bd.join {a b : Budget} {S S' T X : ℕ} (x : Bd a S T X) (y : Bd b S' T X) :
    Bd (a.join b) (S+S') T X :=
  ⟨Nat.add_le_add x.steps y.steps,max_le x.top y.top,max_le x.width y.width⟩

theorem Bd.mono {b : Budget} {S S' T X : ℕ} (x : Bd b S T X) (h : S ≤ S') : Bd b S' T X :=
  ⟨x.steps.trans h,x.top,x.width⟩

theorem Bd.fits {b : Budget} {S T X : ℕ} (x : Bd b S T X) {w : Window} (hT : T ≤ w.hi)
    (hX : X ≤ (w.env 0).width) : b.fits w :=
  ⟨x.top.trans hT,x.width.trans hX⟩

/-- A path whose budget is within explicit bounds. -/
def BPath (T X : ℕ) (t : Text) (s u : Store) (S : ℕ) : Prop :=
  ∃ f : Path t s u, Bd f.budget S T X

abbrev BRow {K : Type} (T X : ℕ) (l : Layout K) (h : Headers) (t : Text) (a b : Grid K) (S : ℕ) :=
  BPath T X t (l.store h a) (l.store h b) S

namespace BPath
variable {T X : ℕ}

theorem seq {a b : Text} {s u v : Store} {S S' : ℕ} (f : BPath T X a s u S) (g : BPath T X b u v S') :
    BPath T X (.seq a b) s v (S+S') := by
  obtain ⟨f,hf⟩ := f; obtain ⟨g,hg⟩ := g
  exact ⟨f.seq g,hf.join hg⟩

theorem weaken {t : Text} {s u v : Store} {S : ℕ} (f : BPath T X t s u S)
    (post : ∀ i z, v i=some z → u i=some z) : BPath T X t s v S := by
  obtain ⟨f,hf⟩ := f; exact ⟨f.weaken post,hf⟩

theorem pre {t : Text} {s s' u : Store} {S : ℕ} (f : BPath T X t s u S) (h : Included s s') :
    BPath T X t s' u S := by
  obtain ⟨f,hf⟩ := f; exact ⟨f.pre h,hf⟩

theorem mono {t : Text} {s u : Store} {S S' : ℕ} (f : BPath T X t s u S) (h : S ≤ S') :
    BPath T X t s u S' := by
  obtain ⟨f,hf⟩ := f; exact ⟨f,hf.mono h⟩

theorem skip (s : Store) : BPath T X .skip s s 0 :=
  ⟨Path.skip s,⟨le_rfl,Nat.zero_le _,Nat.zero_le _⟩⟩

theorem done {r : Fin 256} {body : Text} (s : Store) (pub : PublicStore s) (v : ℤ)
    (guard : s r.val=some v) (off : ¬0<v) (hT : 257 ≤ T) (hv : bits v ≤ X) :
    BPath T X (.whilePos r body) s s 3 :=
  ⟨Path.done s pub v guard off,⟨le_rfl,hT,hv⟩⟩

theorem more {r : Fin 256} {body : Text} {s u z : Store} {S S' : ℕ} (v : ℤ) (guard : s r.val=some v)
    (on : 0<v) (pub : PublicStore u) (f : BPath T X body s u S) (g : BPath T X (.whilePos r body) u z S')
    (hT : 257 ≤ T) (hv : bits v ≤ X) : BPath T X (.whilePos r body) s z (3+(S+S')) := by
  obtain ⟨f,hf⟩ := f; obtain ⟨g,hg⟩ := g
  exact ⟨Path.more v guard on pub f g,(⟨le_rfl,hT,hv⟩ : Bd ⟨3,257,bits v⟩ 3 T X).join (hf.join hg)⟩

/-- The run of a bounded path in any window that holds its bounds. -/
theorem run {t : Text} {s u : Store} {S : ℕ} (f : BPath T X t s u S) (w : Window) (hT : T ≤ w.hi)
    (hX : X ≤ (w.env 0).width) (m : Memory) (h : Represents s m) :
    ∃ v k, Steps w t m v k ∧ k ≤ S ∧ Represents u v := by
  obtain ⟨f,hf⟩ := f
  obtain ⟨v,k,st,bk,_,hv⟩ := f.run w m (hf.fits hT hX) h
  exact ⟨v,k,st,bk.trans hf.steps,hv⟩

end BPath

/-! ### Straight blocks -/

private theorem foldr_max_le {xs : List ℕ} {B : ℕ} (h : ∀ x ∈ xs, x ≤ B) : xs.foldr max 0 ≤ B := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih => exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Every address of every instruction is below `T`; every operand has at most `X` bits. -/
def BlockBd (T X : ℕ) : Ops → Store → Prop
  | [], _ => True
  | o::os, s => (∀ a ∈ (access s o).addresses, a < T) ∧ (∀ z ∈ (access s o).operands, bits z ≤ X) ∧
      BlockBd T X os (after s o)

theorem atom_bd {T X : ℕ} {s : Store} {op : Named.Op Reg} (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (ok : (access s op).ready s) (ha : ∀ a ∈ (access s op).addresses, a < T)
    (hz : ∀ z ∈ (access s op).operands, bits z ≤ X) (hT : 0 < T) : Bd (atom s op det ok).budget 1 T X := by
  refine ⟨le_rfl,?_,?_⟩
  · change 1+(access s op).addresses.foldr max 0 ≤ T
    by_cases e : (access s op).addresses=[]
    · rw [e]; simp; omega
    · have := foldr_max_le (B := T-1) (fun x hx => by have := ha x hx; omega)
      omega
  · change ((access s op).operands.map bits).foldr max 0 ≤ X
    apply foldr_max_le
    intro x hx
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp hx
    exact hz z hz'

theorem block_bd {T X : ℕ} (hT : 0 < T) : ∀ (ops : Ops) (s : Store) (ok : Ready ops s), BlockBd T X ops s →
    Bd (blockPath ops s ok).budget ops.length T X
  | [], _, _, _ => ⟨le_rfl,Nat.zero_le _,Nat.zero_le _⟩
  | o::os, s, ok, h => by
    obtain ⟨ha,hz,rest⟩ := h
    have a := atom_bd ok.1 ok.2.1 ha hz hT
    have b := block_bd hT os _ ok.2.2 rest
    exact (a.join b).mono (by simp [Nat.add_comm])

theorem ofBlock {T X : ℕ} {ops : Ops} {s u : Store} (ok : Ready ops s) (hT : 0 < T) (h : BlockBd T X ops s)
    (post : ∀ i z, u i=some z → outBlock ops s i=some z) : BPath T X (block ops) s u ops.length :=
  ⟨(blockPath ops s ok).weaken post,block_bd hT ops s ok h⟩

/-! ### Widths of naturals -/

theorem bits_nat {n X : ℕ} (h : n.size ≤ X) : bits (n : ℤ) ≤ X := by
  change (n : ℤ).natAbs.size ≤ X; simpa using h

theorem bits_le {z : ℤ} {T X : ℕ} (h0 : 0 ≤ z) (hz : z ≤ T) (hX : T.size ≤ X) : bits z ≤ X := by
  change z.natAbs.size ≤ X
  exact (Nat.size_le_size (by omega)).trans hX

theorem bits_neg_le {z : ℤ} {T X : ℕ} (hz : |z| ≤ T) (hX : T.size ≤ X) : bits z ≤ X := by
  change z.natAbs.size ≤ X
  have : z.natAbs ≤ T := by have := Int.abs_eq_natAbs z; omega
  exact (Nat.size_le_size this).trans hX

/-! ### Pointer arithmetic and pair transfers -/

theorem ab_le {n T X : ℕ} (h : n ≤ T) (hX : T.size ≤ X) : addressBits n ≤ X :=
  (Nat.size_le_size h).trans hX

set_option hygiene false in
macro "bd_close" : tactic => `(tactic| ((repeat' apply And.intro) <;> first
  | assumption
  | omega
  | exact ab_le (by omega) hX
  | (refine bits_le ?_ ?_ hX <;> omega)))

theorem blockBd_append {T X : ℕ} (a b : Ops) (s : Store) :
    BlockBd T X (a++b) s ↔ BlockBd T X a s ∧ BlockBd T X b (outBlock a s) := by
  induction a generalizing s with
  | nil => simp [BlockBd,outBlock]
  | cons o a ih => simp only [List.cons_append,BlockBd,outBlock,ih]; tauto

theorem pointerBd {T X : ℕ} {s : Store} (e : Entry) (b st r c : ℕ)
    (hb : s e.base.reg.val=some (b : ℤ)) (hs : s e.stride.reg.val=some (st : ℤ))
    (hr : s e.row.reg.val=some (r : ℤ)) (hc : s e.col.reg.val=some (c : ℤ))
    (top : b+(r*st+2*c)+2 ≤ T) (rT : r ≤ T) (sT : st ≤ T) (hT : 257 ≤ T) (hX : T.size ≤ X) :
    BlockBd T X e.pointer s := by
  have hp (p : Port) : 131 < p.reg.val ∧ p.reg.val < 256 := ⟨by have := p.high; omega,p.reg.isLt⟩
  obtain ⟨b1,b2⟩ := hp e.base; obtain ⟨s1,s2⟩ := hp e.stride
  obtain ⟨r1,r2⟩ := hp e.row; obtain ⟨c1,c2⟩ := hp e.col
  simp (disch := omega) [BlockBd,Entry.pointer,access,access.bin,after,Put,word,hb,hs,hr,hc]
  bd_close

theorem loadBd {T X : ℕ} {s : Store} (e : Entry) (b st r c : ℕ) (n d : Reg) (x y : ℤ)
    (hb : s e.base.reg.val=some (b : ℤ)) (hs : s e.stride.reg.val=some (st : ℤ))
    (hr : s e.row.reg.val=some (r : ℤ)) (hc : s e.col.reg.val=some (c : ℤ))
    (nLow : n.val<130) (dLow : d.val<130) (hi : 257<b+(r*st+2*c))
    (top : b+(r*st+2*c)+2 ≤ T) (rT : r ≤ T) (sT : st ≤ T) (hX : T.size ≤ X)
    (vx : s (b+(r*st+2*c))=some x) (vy : s (b+(r*st+2*c)+1)=some y)
    (wx : bits x ≤ X) (wy : bits y ≤ X) : BlockBd T X (loadPair e n d) s := by
  rw [loadPair,blockBd_append,e.pointer_out]
  refine ⟨pointerBd e b st r c hb hs hr hc top rT sT (by omega) hX,?_⟩
  have addr : e.address s=((b+(r*st+2*c) : ℕ) : ℤ) := by
    simp [Entry.address,word,hb,hs,hr,hc]
  rw [addr]
  generalize b+(r*st+2*c)=P at *
  have n1 : P≠130 := by omega
  have n2 : P≠131 := by omega
  have n3 : P+1≠130 := by omega
  have n4 : P+1≠131 := by omega
  have n5 : P+1≠n.val := by omega
  have ix : ((P : ℤ)+1).toNat=P+1 := by omega
  simp (disch := omega) [BlockBd,access,after,Put,word,Function.update_apply,vx,vy,n1,n2,n3,n4,n5,ix]
  bd_close

theorem saveBd {T X : ℕ} {s : Store} (e : Entry) (b st r c : ℕ) (n d : Reg) (x y : ℤ)
    (hb : s e.base.reg.val=some (b : ℤ)) (hs : s e.stride.reg.val=some (st : ℤ))
    (hr : s e.row.reg.val=some (r : ℤ)) (hc : s e.col.reg.val=some (c : ℤ))
    (nLow : n.val<130) (dLow : d.val<130) (hi : 257<b+(r*st+2*c))
    (top : b+(r*st+2*c)+2 ≤ T) (rT : r ≤ T) (sT : st ≤ T) (hX : T.size ≤ X)
    (vx : s n.val=some x) (vy : s d.val=some y)
    (wx : bits x ≤ X) (wy : bits y ≤ X) : BlockBd T X (savePair e n d) s := by
  rw [savePair,blockBd_append,e.pointer_out]
  refine ⟨pointerBd e b st r c hb hs hr hc top rT sT (by omega) hX,?_⟩
  have addr : e.address s=((b+(r*st+2*c) : ℕ) : ℤ) := by
    simp [Entry.address,word,hb,hs,hr,hc]
  rw [addr]
  generalize b+(r*st+2*c)=P at *
  have n1 : n.val≠130 := by omega
  have n2 : n.val≠131 := by omega
  have n3 : d.val≠130 := by omega
  have n4 : d.val≠131 := by omega
  have n5 : d.val≠P := by omega
  have m1 : (131 : ℕ)≠P := by omega
  have m2 : (130 : ℕ)≠P := by omega
  have m3 : P+1≠131 := by omega
  have ix : ((P : ℤ)+1).toNat=P+1 := by omega
  simp (disch := omega) [BlockBd,access,after,Put,word,Function.update_apply,vx,vy,n1,n2,n3,n4,n5,ix,m1,m2,m3]
  bd_close

/-! ### The cell environment -/

/-- Every defined header word is a natural number below `T`. -/
def HeadOK (T : ℕ) (h : Headers) : Prop := ∀ p z, h p=some z → ∃ n : ℕ, z=n ∧ n ≤ T

theorem HeadOK.update {T : ℕ} {h : Headers} (H : HeadOK T h) (p : Port) (n : ℕ) (hn : n ≤ T) :
    HeadOK T (Function.update h p (some (n : ℤ))) := by
  intro q z hz
  by_cases e : q=p
  · subst e; simp only [Function.update_self,Option.some.injEq] at hz; exact ⟨n,hz.symm,hn⟩
  · rw [Function.update_of_ne e] at hz; exact H q z hz

/-- The ambient bounds of a bounded array path. -/
structure Env {K : Type} (T X : ℕ) (l : Layout K) (h : Headers) : Prop where
  head : HeadOK T h
  lay : ∀ k, l.addr k+2 ≤ T
  hT : 257 ≤ T
  hX : T.size ≤ X

theorem Env.set {T X : ℕ} {K} {l : Layout K} {h : Headers} (E : Env T X l h) (p : Port) (n : ℕ) (hn : n ≤ T) :
    Env T X l (Function.update h p (some (n : ℤ))) := ⟨E.head.update p n hn,E.lay,E.hT,E.hX⟩

theorem Env.counter {T X : ℕ} {K} {l : Layout K} {h : Headers} (E : Env T X l h) (c : Counter) {n i : ℕ}
    (hn : n ≤ T) (hi : i ≤ n) : Env T X l (c.env h n i) :=
  (E.set c.index i (by omega)).set c.left (n-i) (by omega)

theorem Env.descent {T X : ℕ} {K} {l : Layout K} {h : Headers} (E : Env T X l h) (c : Descent) {k : ℕ}
    (hk : k ≤ T) : Env T X l (c.env h k) := E.set c.index k hk

theorem cellVals {T : ℕ} {K} {l : Layout K} {h : Headers} {e : Entry} {k : K} (v : AtCell l h e k)
    (head : HeadOK T h) : ∃ b st r c : ℕ, h e.base=some (b : ℤ) ∧ h e.stride=some (st : ℤ) ∧
      h e.row=some (r : ℤ) ∧ h e.col=some (c : ℤ) ∧ b+(r*st+2*c)=l.addr k ∧ r ≤ T ∧ st ≤ T := by
  obtain ⟨zb,eb⟩ := Option.isSome_iff_exists.mp v.base
  obtain ⟨zs,es⟩ := Option.isSome_iff_exists.mp v.stride
  obtain ⟨zr,er⟩ := Option.isSome_iff_exists.mp v.row
  obtain ⟨zc,ec⟩ := Option.isSome_iff_exists.mp v.col
  obtain ⟨b,rfl,-⟩ := head _ _ eb
  obtain ⟨st,rfl,hs⟩ := head _ _ es
  obtain ⟨r,rfl,hr⟩ := head _ _ er
  obtain ⟨c,rfl,-⟩ := head _ _ ec
  have idx := v.index
  simp only [eb,es,er,ec,Option.getD_some] at idx
  exact ⟨b,st,r,c,eb,es,er,ec,by exact_mod_cast idx,hr,hs⟩

theorem width_mono {q : ℚ} {W X : ℕ} (h : Rational.Width q W) (le : W ≤ X) : Rational.Width q X :=
  ⟨h.num.trans le,h.den.trans le⟩

/-! ### Cells -/

theorem fetchB {T X : ℕ} {K} {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (E : Env T X l h) (v : AtCell l h e k) {q : ℚ} (hq : a k=some q) (wq : Rational.Width q X) :
    BPath T X (block (loadPair e 10 11)) (l.store h a) (putPair (l.store h a) 10 q) 8 := by
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := cellVals v E.head
  have lk := E.lay k; have ak := l.above k
  obtain ⟨ok,out⟩ := e.load q (l.addr k) (v.header a) (v.pointer a) (l.above k) (l.known h hq) 10 11
    (by decide) (by decide)
  have hn := (l.known h hq).1; have hd := (l.known h hq).2
  have bd : BlockBd T X (loadPair e 10 11) (l.store h a) :=
    loadBd e b st r c 10 11 q.num q.den (by simp [eb]) (by simp [es]) (by simp [er]) (by simp [ec])
      (by decide) (by decide) (by omega) (by omega) hr hs E.hX (by rw [idx]; exact hn) (by rw [idx]; exact hd)
      wq.num wq.den
  refine ⟨(blockPath _ _ ok).weaken ?_,(block_bd (by omega) _ _ ok bd).mono (by simp [loadPair,Entry.pointer])⟩
  rw [out]
  exact ((prep_includes e (l.publicStore h a 130 (by decide)) (l.publicStore h a 131 (by decide))).put _ _).put _ _

theorem writeB {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (E : Env T X l h) (v : AtCell l h e k) (q : ℚ) (wq : Rational.Width q X) :
    BPath T X (block (savePair e 10 11)) (putPair (l.store h a) 10 q) (l.store h (Function.update a k (some q))) 8 := by
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := cellVals v E.head
  have lk := E.lay k; have ak := l.above k
  let s := l.store h a
  have pub := l.publicStore h a
  have inc := public_pair pub 10 q (by decide) (by decide)
  obtain ⟨head',addr⟩ := header_lift (v.header a) inc
  obtain ⟨ok,out⟩ := e.save q (l.addr k) head' (addr.trans (v.pointer a)) (l.above k) (pair_known s 10 q)
  have port (p : Port) : putPair s 10 q p.reg.val=h p := by
    have := p.high
    simp [putPair,Put,s,show p.reg.val≠10 by omega,show p.reg.val≠10+1 by omega]
  have bd : BlockBd T X (savePair e 10 11) (putPair s 10 q) :=
    saveBd e b st r c 10 11 q.num q.den ((port _).trans eb) ((port _).trans es) ((port _).trans er)
      ((port _).trans ec) (by decide) (by decide) (by omega) (by omega) hr hs E.hX (by simp [putPair,Put])
      (by simp [putPair,Put]) wq.num wq.den
  refine ⟨(blockPath _ _ ok).weaken ?_,(block_bd (by omega) _ _ ok bd).mono (by simp [savePair,Entry.pointer])⟩
  rw [out,l.set]
  apply Included.pair
  apply inc.trans (prep_includes e ?_ ?_)
  · simp [putPair,Put,s,pub 130 (by decide)]
  · simp [putPair,Put,s,pub 131 (by decide)]

theorem copyB {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {x z : Entry} {i j : K}
    (E : Env T X l h) (src : AtCell l h x i) (dst : AtCell l h z j) {q : ℚ} (val : a i=some q)
    (wq : Rational.Width q X) : BRow T X l h (copy x z) a (Function.update a j (some q)) 16 :=
  ((fetchB E src val wq).seq (writeB E dst q wq)).mono (by norm_num)

theorem rational_bd {T X W : ℕ} {s : Store} (op : Rational.Kind) (x y : ℚ) (hx : Known s 10 x) (hy : Known s 12 y)
    (wx : Rational.Width x W) (wy : Rational.Width y W) (hT : 257 ≤ T) (hW : 2*W+1 ≤ X) :
    Bd (rational op x y hx hy).budget (68+60*W) T X := by
  have h1 := wx.num; have h2 := wx.den; have h3 := wy.num; have h4 := wy.den
  refine ⟨?_,?_,?_⟩
  · show 68+60*(max (max (bits x.num) (bits (x.den : ℤ))) (max (bits y.num) (bits (y.den : ℤ)))) ≤ 68+60*W
    omega
  · show 257 ≤ T; exact hT
  · show 2*(max (max (bits x.num) (bits (x.den : ℤ))) (max (bits y.num) (bits (y.den : ℤ))))+1 ≤ X
    omega

theorem binaryB {T X W : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {x y z : Entry}
    {i j k : K} (E : Env T X l h) (op : Rational.Kind) (vx : AtCell l h x i) (vy : AtCell l h y j)
    (vz : AtCell l h z k) {f g : ℚ} (fx : a i=some f) (gy : a j=some g) (wf : Rational.Width f W)
    (wg : Rational.Width g W) (wr : Rational.Width (op.value f g) X) (hW : 2*W+1 ≤ X) :
    BRow T X l h (binary op x y z) a (Function.update a k (some (op.value f g))) (92+60*W) := by
  have wX : W ≤ X := by omega
  let s := l.store h a
  have pub := l.publicStore h a
  let u := putPair s 10 f
  have inc := public_pair pub 10 f (by decide) (by decide)
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := cellVals vy E.head
  have lj := E.lay j; have aj := l.above j
  obtain ⟨hy,ey⟩ := header_lift (vy.header a) inc
  obtain ⟨yn,yd⟩ := l.known h gy
  obtain ⟨ok,out⟩ := y.load g (l.addr j) hy (ey.trans (vy.pointer a)) (l.above j) ⟨inc _ _ yn,inc _ _ yd⟩ 12 13
    (by decide) (by decide)
  have port (p : Port) : u p.reg.val=h p := by
    have := p.high
    simp [u,putPair,Put,s,show p.reg.val≠10 by omega,show p.reg.val≠10+1 by omega]
  have bdR : BlockBd T X (loadPair y 12 13) u :=
    loadBd y b st r c 12 13 g.num g.den ((port _).trans eb) ((port _).trans es) ((port _).trans er)
      ((port _).trans ec) (by decide) (by decide) (by omega) (by omega) hr hs E.hX
      (by rw [idx]; exact inc _ _ yn) (by rw [idx]; exact inc _ _ yd) (wg.num.trans wX) (wg.den.trans wX)
  have right : BPath T X (block (loadPair y 12 13)) u (putPair u 12 g) 8 := by
    refine ⟨(blockPath _ _ ok).weaken ?_,(block_bd (by have := E.hT; omega) _ _ ok bdR).mono
      (by simp [loadPair,Entry.pointer])⟩
    rw [out]
    exact ((prep_includes y (by simp [u,putPair,Put,s,pub 130 (by decide)])
      (by simp [u,putPair,Put,s,pub 131 (by decide)])).put _ _).put _ _
  have lhs : Known (putPair u 12 g) 10 f := by simp [Known,u,putPair,Put]
  have opB : BPath T X (Rational.code op) (putPair u 12 g) (putPair (finish (putPair u 12 g)) 10 (op.value f g))
      (68+60*W) := ⟨rational op f g lhs (pair_known u 12 g),rational_bd op f g _ _ wf wg E.hT hW⟩
  have clean : finish (putPair u 12 g)=s := by
    funext n
    by_cases hn : n∈temps
    · simp [finish,hn,pub _ hn,s]
    · have ex (i : ℕ) (hi : i∈temps) : n≠i := fun eq => hn (eq ▸ hi)
      simp [finish,hn,u,putPair,Put,ex 10 (by decide),ex 11 (by decide),ex 12 (by decide),ex 13 (by decide)]
  have last : BPath T X (block (savePair z 10 11)) (putPair (finish (putPair u 12 g)) 10 (op.value f g))
      (l.store h (Function.update a k (some (op.value f g)))) 8 := by
    rw [clean]; exact writeB E vz _ wr
  exact ((fetchB E vx fx (width_mono wf wX)).seq (right.seq (opB.seq last))).mono (by omega)

theorem literalB {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (E : Env T X l h) (dst : AtCell l h e k) (z : ℤ) (wz : bits z ≤ X) :
    BRow T X l h (literal z e) a (Function.update a k (some (z : ℚ))) 10 := by
  have hX := E.hX; have hT := E.hT
  let s := l.store h a
  have ok : Ready [.const 10 z,.const 11 1] s := by simp [Ready,Access.ready,access,Named.Op.lower,bank]
  have eq : outBlock [.const 10 z,.const 11 1] s=putPair s 10 (z : ℚ) := by simp [outBlock,after,access,putPair]
  have first : BPath T X (block [.const 10 z,.const 11 1]) s (putPair s 10 (z : ℚ)) 2 := by
    refine ofBlock ok (by omega) ?_ (by rw [eq]; exact fun _ _ h => h)
    simp [BlockBd,access,after]
    bd_close
  have w1 : Rational.Width (z : ℚ) X := ⟨by simpa using wz,by simpa using bits_le (z := 1) (by norm_num) (by omega) hX⟩
  exact (first.seq (writeB E dst (z : ℚ) w1)).mono (by norm_num)

theorem negateB {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {e f : Entry} {i j : K}
    (E : Env T X l h) (src : AtCell l h e i) (dst : AtCell l h f j) (x : ℚ) (val : a i=some x)
    (wx : Rational.Width x X) : BRow T X l h (negateCell e f) a (Function.update a j (some (-x))) 18 := by
  have hX := E.hX; have hT := E.hT
  let s := l.store h a
  let b : Ops := [.const 130 0,.sub 10 130 10]
  have ok : Ready b (putPair s 10 x) := by
    simp [b,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,word,putPair,Put]
  have xn := wx.num
  have mid : BPath T X (block b) (putPair s 10 x) (putPair s 10 (-x)) 2 := by
    refine ofBlock ok (by omega) ?_ ?_
    · simp [b,BlockBd,access,access.bin,after,word,putPair,Put]
      refine ⟨by omega,?_⟩
      bd_close
    · intro i q hi
      by_cases a : i=130 <;> by_cases c : i=10 <;> by_cases d : i=11 <;>
        simp_all [b,outBlock,after,Put,putPair,word,access,access.bin,Function.update_apply,
          show s 130=none from l.publicStore h _ 130 (by decide)]
  have wn : Rational.Width (-x) X := ⟨by simpa [FasterSVP.RAM.bits,Int.natAbs_neg] using wx.num,by simpa using wx.den⟩
  exact ((fetchB E src val wx).seq (mid.seq (writeB E dst (-x) wn))).mono (by norm_num)

theorem roundedB {T X W : ℕ} (s : Store) (pub : PublicStore s) (q : ℚ) (wq : Rational.Width q W)
    (hT : 257 ≤ T) (h3 : 3*W+2 ≤ X) : BPath T X Rounding.code (putPair s 10 q) (Put s 12 (round q)) 4 := by
  let B := max (bits q.num) (bits (q.den : ℤ))
  have b1 := wq.num; have b2 := wq.den
  refine ⟨⟨⟨4,257,3*B+2⟩,∅,?_⟩,⟨le_rfl,hT,by dsimp [B]; omega⟩⟩
  intro w m hw rep
  obtain ⟨cap,wide⟩ := hw; change 257≤w.hi at cap
  have pair := pair_known s 10 q
  obtain ⟨st,fr,val,_⟩ := Rounding.run (w := w) (B := B) (rep _ _ pair.1) (rep _ _ pair.2)
    q.den_pos (le_max_left ..) (le_max_right ..) (by omega) wide
  rw [Rat.num_div_den] at val
  have init : Represents s m := fun i z hz => rep _ _ (public_pair pub 10 q (by decide) (by decide) i z hz)
  have rf := fr.mono (show ({12,13} : Finset ℕ) ⊆ temps by decide)
  refine ⟨_,4,st,le_rfl,by simpa using rf,?_⟩
  intro i z hz; by_cases eq : i=12
  · subst i; simpa [Put,val] using hz
  · exact (represents_frame pub init rf) i z (by simpa [Put,eq] using hz)

theorem roundB {T X W : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {e f : Entry} {i j : K}
    (E : Env T X l h) (src : AtCell l h e i) (dst : AtCell l h f j) (x : ℚ) (val : a i=some x)
    (wx : Rational.Width x W) (h3 : 3*W+2 ≤ X) (wz : bits (round x) ≤ X) :
    BRow T X l h (roundCell e f) a (Function.update a j (some ((round x : ℤ) : ℚ))) 23 := by
  have hX := E.hX; have hT := E.hT
  let s := l.store h a
  let z : ℤ := round x
  let b : Ops := [.const 130 0,.add 10 12 130,.const 11 1]
  have ok : Ready b (Put s 12 z) := by
    simp [b,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,word,Put]
  have transfer : BPath T X (block b) (Put s 12 z) (putPair s 10 (z : ℚ)) 3 := by
    refine ofBlock ok (by omega) ?_ ?_
    · simp [b,BlockBd,access,access.bin,after,word,Put]
      bd_close
    · intro i q hi
      by_cases a : i=130 <;> by_cases c : i=12 <;>
        simp_all [b,outBlock,after,Put,putPair,word,access,access.bin,Function.update_apply,
          show s 130=none from l.publicStore h _ 130 (by decide),show s 12=none from l.publicStore h _ 12 (by decide)]
  have wX : W ≤ X := by omega
  have w1 : Rational.Width (z : ℚ) X := ⟨by simpa using wz,by simpa using bits_le (z := 1) (by norm_num) (by omega) hX⟩
  exact ((fetchB E src val (width_mono wx wX)).seq ((roundedB s (l.publicStore h a) x wx hT h3).seq
    (transfer.seq (writeB E dst _ w1)))).mono (by norm_num)

/-! ### Loops and tests -/

theorem counterInitB {T X : ℕ} {K} (l : Layout K) (c : Counter) (h : Headers) (a : Grid K) (n : ℕ)
    (len : h c.length=some (n : ℤ)) (hT : 257 ≤ T) (nT : n ≤ T) (hX : T.size ≤ X) :
    BPath T X (block c.start) (l.store h a) (l.store (c.env h n 0) a) 2 := by
  have ne : c.length.reg.val ≠ c.index.reg.val := fun e => c.li (Port.reg_inj.mp e)
  have ok : Ready c.start (l.store h a) := by
    simp [Counter.start,Ready,Access.ready,access,access.bin,after,Put,Named.Op.lower,bank,word,ne,len]
  refine ofBlock ok (by omega) ?_ ?_
  · simp [Counter.start,BlockBd,access,access.bin,after,Put,word,ne,len]
    bd_close
  · simp [Counter.start,outBlock,after,access,access.bin,Counter.env,l.setPort,Put,word,ne,len]

theorem counterTickB {T X : ℕ} {K} (l : Layout K) (c : Counter) (h : Headers) (a : Grid K) {n i : ℕ}
    (len : h c.length=some (n : ℤ)) (hi : i<n) (hT : 257 ≤ T) (nT : n ≤ T) (hX : T.size ≤ X) :
    BPath T X (block c.tick) (l.store (c.env h n i) a) (l.store (c.env h n (i+1)) a) 3 := by
  have lenI := not_congr (Port.reg_inj (a := c.length) (b := c.index)) |>.mpr c.li
  have lenL := not_congr (Port.reg_inj (a := c.length) (b := c.left)) |>.mpr c.lr
  have idxL := not_congr (Port.reg_inj (a := c.index) (b := c.left)) |>.mpr c.ir
  have low (p : Port) : p.reg.val ≠ 130 := by have := p.high; omega
  have ok : Ready c.tick (l.store (c.env h n i) a) := by
    simp [Counter.tick,Ready,Access.ready,access,access.bin,after,Put,Named.Op.lower,bank,word,low,
      Counter.env,c.li,c.lr,c.ir,lenI,lenL,idxL,len]
  refine ofBlock ok (by omega) ?_ ?_
  · simp [Counter.tick,BlockBd,access,access.bin,after,Put,word,low,Counter.env,c.li,c.lr,c.ir,lenI,lenL,idxL,len]
    bd_close
  intro j z hz
  simp only [Counter.env,l.setPort] at hz
  by_cases ji : j=c.index.reg.val <;> by_cases jl : j=c.left.reg.val <;> by_cases jt : j=130
  all_goals first
    | subst j; exfalso; solve | contradiction | exact low _ (by assumption) | exact idxL (by assumption)
    | simp_all [Counter.tick,outBlock,after,access,access.bin,Put,Function.update_apply,word,
        l.publicStore h a 130 (by decide),Counter.env,c.li,c.lr,c.ir,l.setPort,ite_eq_right,Nat.cast_add,Nat.cast_one]

/-- A counted loop: two start instructions, `n` iterations of the body, the
tick and the guard, and the final guard. -/
def loopSteps (n S : ℕ) := 2+(n*(S+6)+3)

theorem counterB {T X : ℕ} {K} (c : Counter) (l : Layout K) (h : Headers) (A : ℕ → Grid K)
    (n : ℕ) (body : Text) (S : ℕ) (len : h c.length=some (n : ℤ))
    (emptyI : h c.index=none) (emptyL : h c.left=none) (hT : 257 ≤ T) (nT : n ≤ T) (hX : T.size ≤ X)
    (step : ∀ i : Fin n, BRow T X l (c.env h n i.val) body (A i.val) (A (i.val+1)) S) :
    BRow T X l h (c.code body) (A 0) (A n) (loopSteps n S) := by
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (rem : ℕ) (j : ℕ) (eq : j+rem=n) :
      BPath T X loop (l.store (c.env h n j) (A j)) (l.store (c.env h n n) (A n)) (rem*(S+6)+3) := by
    induction rem generalizing j with
    | zero =>
      have ej : j=n := by omega
      subst j
      exact (BPath.done _ (l.publicStore _ _) 0 (by simp [Counter.env]) (by decide) hT
        (bits_le (le_refl _) (by omega) hX)).mono (by omega)
    | succ rem ih =>
      have hj : j<n := by omega
      have a := step ⟨j,hj⟩
      have b := counterTickB l c h (A (j+1)) len hj hT nT hX
      have g := ih (j+1) (by omega)
      exact (BPath.more ((n-j : ℕ) : ℤ) (by simp [Counter.env]) (by omega) (l.publicStore _ _) (a.seq b) g hT
        (bits_le (by omega) (by omega) hX)).mono (by rw [Nat.succ_mul]; omega)
  have f := counterInitB l c h (A 0) n len hT nT hX
  have g := go n 0 (by simp)
  refine ((f.seq g).weaken ?_).mono (le_refl _)
  simp only [Counter.env,l.setPort]
  apply (Included.add (s := l.store h (A n)) (i := c.index.reg.val) (n : ℤ) (by simpa using emptyI)).trans
  apply Included.add
  have ne : c.left.reg.val ≠ c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,emptyL]

theorem descentInitB {T X : ℕ} {K} (c : Descent) (l : Layout K) (h : Headers) (a : Grid K) (n : ℕ)
    (len : h c.length=some (n : ℤ)) (hT : 257 ≤ T) (nT : n ≤ T) (hX : T.size ≤ X) :
    BPath T X (block c.start) (l.store h a) (l.store (c.env h n) a) 2 := by
  have hi := c.length.high
  have ne : c.length.reg.val≠130 := by omega
  have ok : Ready c.start (l.store h a) := by
    simp [Descent.start,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,Put,word,len,ne]
  have r1 := c.index.reg.isLt; have r3 := c.length.reg.isLt
  refine ofBlock ok (by omega) ?_ ?_
  · simp [Descent.start,BlockBd,access,access.bin,after,Put,word,len,ne]
    bd_close
  simp only [Descent.env,l.setPort]
  have sub := Included.add (s := l.store h a) 0 (l.publicStore h a 130 (by decide))
  simpa [Included,Descent.start,outBlock,after,access,access.bin,Put,word,ne,len] using sub.put c.index.reg.val (n : ℤ)

theorem descentDecB {T X : ℕ} {K} (c : Descent) (l : Layout K) (h : Headers) (a : Grid K) (n : ℕ)
    (hT : 257 ≤ T) (nT : n+1 ≤ T) (hX : T.size ≤ X) :
    BPath T X (block c.dec) (l.store (c.env h (n+1)) a) (l.store (c.env h n) a) 2 := by
  have hi := c.index.high
  have ne : c.index.reg.val≠130 := by omega
  have ok : Ready c.dec (l.store (c.env h (n+1)) a) := by
    simp [Descent.dec,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,Put,word,ne,Descent.env]
  have r1 := c.index.reg.isLt
  refine ofBlock ok (by omega) ?_ ?_
  · simp [Descent.dec,BlockBd,access,access.bin,after,Put,word,ne,Descent.env]
    bd_close
  intro j z hz
  simp only [Descent.env,l.setPort] at hz
  by_cases e : j=c.index.reg.val <;> by_cases v : j=130 <;>
    simp_all [Descent.dec,outBlock,after,access,access.bin,Put,Function.update_apply,word,Descent.env,l.setPort,
      l.publicStore h a 130 (by decide)]

theorem descentMoreB {T X : ℕ} {K} {h : Headers} {a b g : Grid K} {body : Text} (c : Descent) (l : Layout K)
    (k : ℕ) {S S' : ℕ} (step : BRow T X l (c.env h k) body a b S)
    (rest : BPath T X (c.loop body) (l.store (c.env h k) b) (l.store (c.env h 0) g) S')
    (hT : 257 ≤ T) (kT : k+1 ≤ T) (hX : T.size ≤ X) :
    BPath T X (c.loop body) (l.store (c.env h (k+1)) a) (l.store (c.env h 0) g) (3+((2+S)+S')) :=
  BPath.more ((k+1 : ℕ) : ℤ) (by simp [Descent.env]) (by positivity) (l.publicStore _ _)
    ((descentDecB c l h a k hT kT hX).seq step) rest hT (bits_le (by omega) (by omega) hX)

theorem descentDoneB {T X : ℕ} {K} (c : Descent) (l : Layout K) (h : Headers) (a : Grid K) (body : Text)
    (hT : 257 ≤ T) (hX : T.size ≤ X) :
    BPath T X (c.loop body) (l.store (c.env h 0) a) (l.store (c.env h 0) a) 3 :=
  BPath.done _ (l.publicStore _ _) 0 (by simp [Descent.env]) (by decide) hT (bits_le (le_refl _) (by omega) hX)

theorem descentCloseB {T X : ℕ} {K} {h : Headers} {a b : Grid K} {body : Text} (c : Descent) (l : Layout K)
    (n : ℕ) {S : ℕ} (len : h c.length=some (n : ℤ)) (fresh : h c.index=none) (hT : 257 ≤ T) (nT : n ≤ T)
    (hX : T.size ≤ X) (loop : BPath T X (c.loop body) (l.store (c.env h n) a) (l.store (c.env h 0) b) S) :
    BRow T X l h (c.code body) a b (2+S) := by
  have init := descentInitB c l h a n len hT nT hX
  refine (init.seq loop).weaken ?_
  simp only [Descent.env,l.setPort]
  exact Included.add _ (by simpa using fresh)

theorem testLessB {T X : ℕ} {K} (l : Layout K) (h : Headers) (s : Grid K) (a b : Port) (x y : ℤ)
    (ha : h a=some x) (hb : h b=some y) {yes no : Text} {out : Grid K} {S : ℕ}
    (hT : 257 ≤ T) (wx : bits x ≤ X) (wy : bits y ≤ X) (wz : bits (y-x) ≤ X)
    (left : x<y → BRow T X l h yes s out S) (right : ¬x<y → BRow T X l h no s out S) :
    BRow T X l h (testLess a b yes no) s out (1+(3+S)) := by
  let src := l.store h s
  let dst := l.store h out
  let ops : Ops := [.sub 130 b.reg a.reg]
  let z := y-x
  have ok : Ready ops src := by simp [ops,src,Ready,access,access.bin,Access.ready,Named.Op.lower,bank,word,ha,hb]
  have eq : outBlock ops src=Put src 130 z := by simp [ops,src,z,outBlock,after,access,access.bin,word,hb,ha]
  have setup : BPath T X (block ops) src (Put src 130 z) 1 := by
    refine ofBlock ok (by omega) ?_ (by rw [eq]; exact fun _ _ h => h)
    simp [ops,src,BlockBd,access,access.bin,word,ha,hb]
    exact ⟨⟨by omega,by omega,by omega⟩,wy,wx⟩
  have sub := Included.add z (l.publicStore h s 130 (by decide))
  suffices br : BPath T X (.ifPos 130 yes no) (Put src 130 z) dst (3+S) from setup.seq br
  by_cases lt : x<y
  · obtain ⟨f,hf⟩ := left lt
    refine ⟨⟨(⟨1,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩,
      ((⟨le_rfl,hT,wz⟩ : Bd ⟨1,257,bits z⟩ 1 T X).join hf).mono (by omega)⟩
    intro w m room rep
    obtain ⟨⟨cap,width⟩,fit⟩ := Budget.fits_join.mp room
    have vr : m 130=z := rep 130 z (by simp [Put])
    obtain ⟨v,k,st,bd,fr,done⟩ := (f.pre sub).run w m fit rep
    exact ⟨v,_,Steps.ifTrue (by change 0 < m 130; rw [vr]; dsimp [z]; omega) cap (vr ▸ width) st,
      Nat.add_le_add_left bd 1,fr,done⟩
  · obtain ⟨f,hf⟩ := right lt
    refine ⟨⟨(⟨3,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩,(⟨le_rfl,hT,wz⟩ : Bd ⟨3,257,bits z⟩ 3 T X).join hf⟩
    intro w m room rep
    obtain ⟨⟨cap,width⟩,fit⟩ := Budget.fits_join.mp room
    have vr : m 130=z := rep 130 z (by simp [Put])
    obtain ⟨v,k,st,bd,fr,done⟩ := (f.pre sub).run w m fit rep
    have reset := (SameOutside.refl temps v).update (show ctl∈temps by simp [temps]) 1
    refine ⟨_,_,Steps.ifFalse (by change ¬0 < m 130; rw [vr]; dsimp [z]; omega) cap (vr ▸ width) st,?_,
      fr.update (Finset.mem_union_left _ (by simp [temps])) 1,represents_frame (l.publicStore h out) done reset⟩
    change k ≤ f.budget.steps at bd
    change _ ≤ 3+f.budget.steps; omega

/-! ### Dot products -/

def dports (s : Store) (n : ℕ) (v u : DotProduct.View) :=
  Put (Put (Put (Put (Put s 90 v.base) 91 v.stride) 92 u.base) 93 u.stride) 94 n

def dtop (n : ℕ) (v : DotProduct.View) := max (max v.base v.stride) (v.base+n*v.stride+2)

theorem dfits {w : Window} (n : ℕ) (v : DotProduct.View) (above : 257<v.base) (cap : dtop n v ≤ w.hi) :
    v.fits w n := by
  refine ⟨above,(le_max_right _ _).trans ((le_max_left _ _).trans cap),?_⟩
  intro i
  have mul := Nat.mul_le_mul_right v.stride i.isLt.le
  have lim := (le_max_right _ _).trans cap
  dsimp [DotProduct.View.atIndex]; omega

/-- The dot product of two columns into one cell: setup, the fixed kernel
and the store. -/
def dotSteps (n W : ℕ) := 8+((41+20*n+30*(1+n*(2*W+1)))+8)

set_option maxHeartbeats 3000000 in
theorem dotB {T X W : ℕ} {K n} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {x y : Column} {v u : DotProduct.View} {kx ky : Fin n → K} {e : Entry} {key : K}
    (E : Env T X l h) (r : Port) (rn : h r=some (n : ℤ)) (vx : AtColumn l h x v kx) (vy : AtColumn l h y u ky)
    (dst : AtCell l h e key) (f g : Fin n → ℚ)
    (xf : ∀ i, a (kx i)=some (f i)) (yg : ∀ i, a (ky i)=some (g i))
    (wf : ∀ i, Rational.Width (f i) W) (wg : ∀ i, Rational.Width (g i) W)
    (tv : v.base+n*v.stride+2 ≤ T) (tu : u.base+n*u.stride+2 ≤ T) (hD : 1+n*(2*W+1) ≤ X)
    (wr : Rational.Width (f ⬝ᵥ g) X) :
    BRow T X l h (dot r x y e) a (Function.update a key (some (f ⬝ᵥ g))) (dotSteps n W) := by
  have hX := E.hX; have hT := E.hT
  let s := l.store h a
  obtain ⟨bx,ebx⟩ := Option.isSome_iff_exists.mp vx.base
  obtain ⟨ix,ex⟩ := Option.isSome_iff_exists.mp vx.col
  obtain ⟨by',eby⟩ := Option.isSome_iff_exists.mp vy.base
  obtain ⟨iy,ey⟩ := Option.isSome_iff_exists.mp vy.col
  obtain ⟨bx,rfl,bxT⟩ := E.head _ _ ebx
  obtain ⟨ix,rfl,ixT⟩ := E.head _ _ ex
  obtain ⟨by',rfl,byT⟩ := E.head _ _ eby
  obtain ⟨iy,rfl,iyT⟩ := E.head _ _ ey
  obtain ⟨sv,sx,sxT⟩ := E.head _ _ vx.stride
  obtain ⟨su,sy,syT⟩ := E.head _ _ vy.stride
  obtain ⟨nv,nn,nT⟩ := E.head _ _ rn
  have sxe : v.stride=sv := by exact_mod_cast sx
  have sye : u.stride=su := by exact_mod_cast sy
  have nne : n=nv := by exact_mod_cast nn
  have ax : bx+(ix+ix)=v.base := by have := vx.first; simp [ebx,ex] at this; omega
  have ay : by'+(iy+iy)=u.base := by have := vy.first; simp [eby,ey] at this; omega
  have ax' : (bx : ℤ)+((ix : ℤ)+(ix : ℤ))=(v.base : ℤ) := by exact_mod_cast ax
  have ay' : (by' : ℤ)+((iy : ℤ)+(iy : ℤ))=(u.base : ℤ) := by exact_mod_cast ay
  have high (p : Port) : 139 < p.reg.val ∧ p.reg.val < 256 := ⟨by have := p.high; omega,p.reg.isLt⟩
  have hb := high x.base; have hi := high x.col; have hc := high x.stride
  have zb := high y.base; have zi := high y.col; have zc := high y.stride; have zr := high r
  have ok : Ready (dotSetup r x y) s := by
    simp (disch := omega) [dotSetup,Ready,Access.ready,Named.Op.lower,bank,access,access.bin,after,Put,
      Function.update_apply,ite_eq_right,word,s,ebx,ex,eby,ey,vx.stride,vy.stride,rn]
  have setup : BPath T X (block (dotSetup r x y)) s (dports s n v u) 8 := by
    refine ofBlock ok (by omega) ?_ ?_
    · simp (disch := omega) [dotSetup,BlockBd,access,access.bin,after,Put,Function.update_apply,ite_eq_right,word,
        s,ebx,ex,eby,ey,vx.stride,vy.stride,rn]
      bd_close
    · intro j z hz
      by_cases jt : j=130
      · subst j; simp [dports,Put,s,l.publicStore h a 130 (by decide)] at hz
      · simpa (disch := omega) [dotSetup,outBlock,dports,after,access,access.bin,Put,Function.update_apply,
          ite_eq_right,word,s,ebx,ex,eby,ey,ax',ay',vx.stride,vy.stride,rn,jt] using hz
  let D := 1+n*(2*W+1)
  let work : Budget := ⟨41+20*n+30*D,max 257 (max n (max (dtop n v) (dtop n u))),D⟩
  have vb := vx.above; have ub := vy.above
  have middle : BPath T X DotProduct.code (dports s n v u) (putPair s 10 (f ⬝ᵥ g)) (41+20*n+30*D) := by
    refine ⟨⟨work,∅,?_⟩,⟨le_rfl,?_,hD⟩⟩
    · intro w m fit rep
      obtain ⟨cap,wide⟩ := fit
      change max 257 (max n (max (dtop n v) (dtop n u)))≤w.hi at cap
      have same (i : ℕ) (hi : i < 90 ∨ 94 < i) (z : ℤ) (hz : s i=some z) : m i=z :=
        rep i z (by simp (disch := omega) [dports,Put,Function.update_apply,ite_eq_right,hz])
      have get {k : K} {z : ℚ} (hk : a k=some z) : Rational.Pair m (l.addr k) z := by
        have up := l.above k; obtain ⟨p,q⟩ := l.known h hk
        exact ⟨same _ (by omega) _ p,same _ (by omega) _ q⟩
      have head : DotProduct.Header m v u := by
        constructor <;> apply rep <;> simp [dports,Put]
      obtain ⟨t,k,st,bd,fr,pr,_⟩ := DotProduct.run (B := W) v u f g (dfits n v vx.above (by omega))
        (dfits n u vy.above (by omega)) (rep _ _ (by simp [dports,Put])) head
        (fun i => vx.address i ▸ get (xf i)) (fun i => vy.address i ▸ get (yg i))
        wf wg (by omega) (by omega) wide
      have subs : DotProduct.writes ⊆ temps := by decide
      have ps : Represents s m := by
        intro i z hz
        by_cases hi : i < 90 ∨ 94 < i
        · exact same i hi z hz
        · have ht : i∈temps := by simp [temps,show ctl=256 from rfl]; omega
          change l.store h a i=some z at hz; rw [l.publicStore h a i ht] at hz; contradiction
      refine ⟨t,k,st,bd,by simpa using fr.mono subs,?_⟩
      intro i z hz
      by_cases hn : i=10 <;> by_cases hd : i=11 <;> simp_all [putPair,Put,pr.num,show t 11=(f ⬝ᵥ g).den from pr.den]
      exact (represents_frame (l.publicStore h a) ps (fr.mono subs)) i z hz
    · change max 257 (max n (max (dtop n v) (dtop n u))) ≤ T
      simp only [dtop,max_le_iff]; omega
  exact (setup.seq (middle.seq (writeB E dst _ wr))).mono (le_refl _)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
