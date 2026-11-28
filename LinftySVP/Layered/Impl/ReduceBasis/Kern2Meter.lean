import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLBill

/-! The LLL-layout width meter `LLL.widthCode` (used by `LLL.basisWidth`,
`LLL.changeWidth`, hence by the LLL start, every LLL pass and tidy) as a
bounded path. Only the four pointer ports of the read entry need an address
bound (`EntryOK`); the accumulator 50 and the scratch words 41, 42 are
arithmetic data bounded by their width. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Kern Preprocessing FasterSVP.GDD26
open private LLLBits.prepared from LinftySVP.Layered.Impl.ReduceBasis.LLLBitLength

/-! ### Local copies of the bit counter and accumulator loops
(as `Top.FillArray.bitStartB/bitsB/accB`, without their heavy imports). -/

theorem bitStartB {T X K} (l : Layout K) (h : Headers) (a : Grid K) (src : Port) (z : ℤ)
    (hz : h src=some z) (hT : 257≤T) (two : 2≤X) (wide : bits z≤X) :
    BPath T X (LLLBits.start src) (l.store h a) (LLLBits.prepared (l.store h a) z.natAbs) 8 := by
  let s := l.store h a
  have hi := src.high
  have ne : src.reg.val≠71 := by omega
  have ok (b : Bool) : Ready (LLLBits.setup src b) s := by
    cases b <;> simp [LLLBits.setup,Ready,after,access,access.bin,Access.ready,Put,word,Named.Op.lower,bank,ne,s,hz]
  have bounds (b : Bool) : BlockBd T X (LLLBits.setup src b) s := by
    have lim := src.reg.isLt
    cases b <;> simp [LLLBits.setup,BlockBd,after,access,access.bin,Put,word,ne,s,hz]
    all_goals (repeat' apply And.intro) <;> first | assumption | omega | (norm_num [FasterSVP.RAM.bits] <;> omega)
  by_cases pos : 0<z
  · have eq : outBlock (LLLBits.setup src true) s=LLLBits.prepared s z.natAbs := by
      simp [LLLBits.setup,outBlock,after,LLLBits.prepared,access,access.bin,Put,word,ne,s,hz,Int.natAbs_of_nonneg pos.le]
    have work : BPath T X (block (LLLBits.setup src true)) s (LLLBits.prepared s z.natAbs) 5 := by
      rw [← eq]; exact ⟨blockPath _ s (ok true),block_bd (by omega) _ _ (ok true) (bounds true)⟩
    obtain ⟨f,bd⟩ := work
    refine ⟨⟨(⟨1,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩,
      ((⟨le_rfl,hT,wide⟩ : Bd ⟨1,257,bits z⟩ 1 T X).join bd).mono (by omega)⟩
    intro w m fit rep
    obtain ⟨⟨top,wide⟩,room⟩ := Budget.fits_join.mp fit
    have key := rep _ _ ((l.port h a src).trans hz)
    obtain ⟨u,k,st,bd,fr,out⟩ := f.run w m room rep
    exact ⟨u,_,Steps.ifTrue (key ▸ pos) top (key ▸ wide) st,Nat.add_le_add_left bd _,fr,out⟩
  · have neg : z≤0 := by omega
    have eq : outBlock (LLLBits.setup src false) s=LLLBits.prepared s z.natAbs := by
      simp [LLLBits.setup,outBlock,after,LLLBits.prepared,access,access.bin,Put,word,ne,s,hz,
        Int.ofNat_natAbs_of_nonpos neg]
    have work : BPath T X (block (LLLBits.setup src false)) s (LLLBits.prepared s z.natAbs) 5 := by
      rw [← eq]; exact ⟨blockPath _ s (ok false),block_bd (by omega) _ _ (ok false) (bounds false)⟩
    obtain ⟨f,bd⟩ := work
    refine ⟨⟨(⟨3,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩,
      (⟨le_rfl,hT,wide⟩ : Bd ⟨3,257,bits z⟩ 3 T X).join bd⟩
    intro w m fit rep
    obtain ⟨⟨top,wide⟩,room⟩ := Budget.fits_join.mp fit
    have key := rep _ _ ((l.port h a src).trans hz)
    obtain ⟨u,k,st,bd,fr,out⟩ := f.run w m room rep
    refine ⟨_,_,Steps.ifFalse (key ▸ pos) top (key ▸ wide) st,by change _≤3+f.budget.steps; omega,
      fr.update (Finset.mem_union_left _ (by simp [temps])) 1,?_⟩
    intro i q hq
    by_cases e : i=ctl
    · subst i
      have clean : LLLBits.prepared s z.natAbs ctl=none := by
        change LLLBits.prepared s z.natAbs 256=none
        simp [LLLBits.prepared,Put,s,l.publicStore h a 256 (by decide)]
      rw [clean] at hq; contradiction
    · simpa [Finsupp.update_apply,e] using out i q hq

theorem bitsB {T X K} (l : Layout K) (h : Headers) (a : Grid K) (src dst : Port) (z : ℤ)
    (hz : h src=some z) (hT : 257≤T) (two : 2≤X) (wide : bits z≤X) :
    BPath T X (LLLBits.code src dst) (l.store h a) (l.store (Function.update h dst (some (bits z : ℤ))) a)
      (13+5*(bits z)) := by
  let s := l.store h a
  let n := z.natAbs
  have pub := l.publicStore h a
  let loop : Path LLLBits.bitCount (LLLBits.prepared s n) (Put s 72 (bits z)) := by
    refine ⟨⟨5*n.size+3,257,max 2 (max n.size n.size.size)⟩,∅,?_⟩
    intro w m fit rep
    obtain ⟨cap,wide⟩ := fit
    change max 2 (max n.size n.size.size)≤_ at wide
    obtain ⟨u,st,fr,_,val⟩ := LLLBits.bitCount_run (w := w) n 0 (rep _ _ (by simp [LLLBits.prepared,Put]))
      (rep _ _ (by simp [LLLBits.prepared,Put])) (rep _ _ (by simp [LLLBits.prepared,Put]))
      (rep _ _ (by simp [LLLBits.prepared,Put]))
      cap (by change 2≤_; omega) (by change n.size≤_; omega) (by change (0+n.size).size≤_; simp; omega)
    have ff := fr.mono (show LLLBits.bitWrites⊆temps by decide)
    have hs : Represents s m := by
      intro i x h
      by_cases hot : i∈temps
      · have clean : s i=none := pub i hot
        rw [clean] at h; contradiction
      · have notEq (j : ℕ) (jhot : j∈temps) : i≠j := fun e => hot (e ▸ jhot)
        exact rep _ _ (by simp [LLLBits.prepared,Put,notEq 70 (by decide),notEq 71 (by decide),notEq 72 (by decide),
          notEq 73 (by decide),notEq 74 (by decide),h])
    refine ⟨u,_,st,le_rfl,by simpa using ff,?_⟩
    intro i x h; by_cases eq : i=72
    · subst i; simp [Put] at h; rw [← h]; change u 72=(n.size : ℤ); simpa using val
    · exact (represents_frame pub hs ff) i x (by simpa [Put,eq] using h)
  have sub := Included.add (s := s) (i := 72) (bits z : ℤ) (pub 72 (by decide))
  have last := moveB l h a sub 72 dst (bits z) (by simp [Put]) (by decide) hT
    (show bits ((bits z:ℕ):ℤ)≤X from (Nat.size_le.mpr Nat.lt_two_pow_self).trans wide)
  have init := bitStartB l h a src z hz hT two wide
  have body : BPath T X LLLBits.bitCount (LLLBits.prepared s n) (Put s 72 (bits z)) (5*n.size+3) :=
    ⟨loop,⟨le_rfl,hT,by
      change max 2 (max n.size n.size.size)≤X
      have self : n.size.size≤n.size := Nat.size_le.mpr Nat.lt_two_pow_self
      change n.size≤X at wide; omega⟩⟩
  exact (init.seq (body.seq last)).mono (by change 8+(5*n.size+3+2)≤13+5*n.size; omega)

theorem accB {T X K} (c : Counter) (l : Layout K) (a : Grid K) (h : Headers) (p : Port) (n units : ℕ)
    (val : ℕ → ℤ) (code : Text) (len : h c.length=some (n : ℤ))
    (ix : p≠c.index) (lf : p≠c.left) (length : c.length≠p)
    (empty : Gram.Free c h) (init : h p=some (val 0))
    (hT : 257≤T) (nT : n≤T) (hX : T.size≤X)
    (step : ∀ i : Fin n, let cur := c.env (Function.update h p (some (val i.val))) n i.val
      BPath T X code (l.store cur a) (l.store (Function.update cur p (some (val (i.val+1)))) a) units) :
    BPath T X (c.code code) (l.store h a) (l.store (Function.update h p (some (val n))) a) (loopSteps n units) := by
  let atN (j : ℕ) := Function.update h p (some (val j))
  have zero : atN 0=h := by funext j; by_cases e : j=p <;> simp_all [atN]
  have f := counterHB c l atN (fun _ => a) n code units (by intro j _; simp [atN,length,len])
    (by simpa [atN,Ne.symm ix] using empty.1) (by simpa [atN,Ne.symm lf] using empty.2) hT nT hX
  rw [← zero]
  suffices tail : BPath T X (c.code code) (l.store (atN 0) a) (l.store (atN n) a) (loopSteps n units) from by
    simpa [atN,Function.update_idem] using tail
  apply f
  intro i
  have ineq := LLL.cursor_update c h p i.val n (val i.val) ix lf
  have outeq := LLL.cursor_update c h p i.val n (val (i.val+1)) ix lf
  simpa only [atN,ineq,outeq,Function.update_idem] using step i

theorem prefixNonneg {n} (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i) (k : ℕ) :
    0 ≤ LLL.prefSum f k := Finset.sum_nonneg (fun i _ => h i)

theorem prefixLe {n} (f : Fin n → ℤ) (h : ∀ i, 0 ≤ f i) (k : ℕ) :
    LLL.prefSum f k ≤ ∑ i, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h i)

/-- Address bounds for the four pointer ports of one entry only. -/
def EntryOK (T : ℕ) (h : Headers) (e : Entry) : Prop :=
  ∀ q z, (q=e.base ∨ q=e.stride ∨ q=e.row ∨ q=e.col) → h q=some z → ∃ n : ℕ, z=n ∧ n ≤ T

theorem EntryOK.update {T : ℕ} {h : Headers} {e : Entry} (ok : EntryOK T h e) (p : Port) (z : ℤ)
    (eb : e.base≠p) (es : e.stride≠p) (er : e.row≠p) (ec : e.col≠p) : EntryOK T (Function.update h p (some z)) e := by
  intro q y hq hy
  have ne : q≠p := by rintro rfl; rcases hq with h|h|h|h <;> simp_all
  exact ok q y hq (by simpa [Function.update_of_ne ne] using hy)

theorem entryVals {T : ℕ} {K} {l : Layout K} {h : Headers} {e : Entry} {k : K} (ok : EntryOK T h e)
    (v : AtCell l h e k) : ∃ b st r c : ℕ, h e.base=some (b : ℤ) ∧ h e.stride=some (st : ℤ) ∧
      h e.row=some (r : ℤ) ∧ h e.col=some (c : ℤ) ∧ b+(r*st+2*c)=l.addr k ∧ r ≤ T ∧ st ≤ T := by
  obtain ⟨zb,eb⟩ := Option.isSome_iff_exists.mp v.base
  obtain ⟨zs,es⟩ := Option.isSome_iff_exists.mp v.stride
  obtain ⟨zr,er⟩ := Option.isSome_iff_exists.mp v.row
  obtain ⟨zc,ec⟩ := Option.isSome_iff_exists.mp v.col
  obtain ⟨b,rfl,-⟩ := ok _ _ (Or.inl rfl) eb
  obtain ⟨st,rfl,hs⟩ := ok _ _ (Or.inr (Or.inl rfl)) es
  obtain ⟨r,rfl,hr⟩ := ok _ _ (Or.inr (Or.inr (Or.inl rfl))) er
  obtain ⟨c,rfl,-⟩ := ok _ _ (Or.inr (Or.inr (Or.inr rfl))) ec
  have idx := v.index
  simp only [eb,es,er,ec,Option.getD_some] at idx
  exact ⟨b,st,r,c,eb,es,er,ec,by exact_mod_cast idx,hr,hs⟩

theorem fetchE {T X : ℕ} {K} {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (lay : ∀ k, l.addr k+2 ≤ T) (hX : T.size ≤ X) (ok : EntryOK T h e)
    (v : AtCell l h e k) {q : ℚ} (hq : a k=some q) (wq : Rational.Width q X) :
    BPath T X (block (loadPair e 10 11)) (l.store h a) (putPair (l.store h a) 10 q) 8 := by
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := entryVals ok v
  have lk := lay k; have ak := l.above k
  obtain ⟨okr,out⟩ := e.load q (l.addr k) (v.header a) (v.pointer a) (l.above k) (l.known h hq) 10 11
    (by decide) (by decide)
  have hn := (l.known h hq).1; have hd := (l.known h hq).2
  have bd : BlockBd T X (loadPair e 10 11) (l.store h a) :=
    loadBd e b st r c 10 11 q.num q.den (by simp [eb]) (by simp [es]) (by simp [er]) (by simp [ec])
      (by decide) (by decide) (by omega) (by omega) hr hs hX (by rw [idx]; exact hn) (by rw [idx]; exact hd)
      wq.num wq.den
  refine ⟨(blockPath _ _ okr).weaken ?_,(block_bd (by omega) _ _ okr bd).mono (by simp [loadPair,Entry.pointer])⟩
  rw [out]
  exact ((prep_includes e (l.publicStore h a 130 (by decide)) (l.publicStore h a 131 (by decide))).put _ _).put _ _

theorem writeE {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (lay : ∀ k, l.addr k+2 ≤ T) (hX : T.size ≤ X) (ok : EntryOK T h e) (v : AtCell l h e k) (q : ℚ)
    (wq : Rational.Width q X) :
    BPath T X (block (savePair e 10 11)) (putPair (l.store h a) 10 q) (l.store h (Function.update a k (some q))) 8 := by
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := entryVals ok v
  have lk := lay k; have ak := l.above k
  let s := l.store h a
  have pub := l.publicStore h a
  have inc := public_pair pub 10 q (by decide) (by decide)
  obtain ⟨head',addr⟩ := header_lift (v.header a) inc
  obtain ⟨okr,out⟩ := e.save q (l.addr k) head' (addr.trans (v.pointer a)) (l.above k) (pair_known s 10 q)
  have port (p : Port) : putPair s 10 q p.reg.val=h p := by
    have := p.high
    simp [putPair,Put,s,show p.reg.val≠10 by omega,show p.reg.val≠10+1 by omega]
  have bd : BlockBd T X (savePair e 10 11) (putPair s 10 q) :=
    saveBd e b st r c 10 11 q.num q.den ((port _).trans eb) ((port _).trans es) ((port _).trans er)
      ((port _).trans ec) (by decide) (by decide) (by omega) (by omega) hr hs hX (by simp [putPair,Put])
      (by simp [putPair,Put]) wq.num wq.den
  refine ⟨(blockPath _ _ okr).weaken ?_,(block_bd (by omega) _ _ okr bd).mono (by simp [savePair,Entry.pointer])⟩
  rw [out,l.set]
  apply Included.pair
  apply inc.trans (prep_includes e ?_ ?_)
  · simp [putPair,Put,s,pub 130 (by decide)]
  · simp [putPair,Put,s,pub 131 (by decide)]

/-- A cell copy with address bounds only on the two entries used. -/
theorem copyE {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {x z : Entry} {i j : K}
    (lay : ∀ k, l.addr k+2 ≤ T) (hX : T.size ≤ X) (okx : EntryOK T h x) (okz : EntryOK T h z)
    (src : AtCell l h x i) (dst : AtCell l h z j) {q : ℚ} (val : a i=some q) (wq : Rational.Width q X) :
    BRow T X l h (copy x z) a (Function.update a j (some q)) 16 :=
  ((fetchE lay hX okx src val wq).seq (writeE lay hX okz dst q wq)).mono (by norm_num)

theorem readFieldE {T X : ℕ} {K} {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (lay : ∀ k, l.addr k+2 ≤ T) (hT : 257 ≤ T) (hX : T.size ≤ X) (ok : EntryOK T h e)
    (v : AtCell l h e k) (den : Bool) (dst : Port) (q : ℚ) (hq : a k=some q) (wq : Rational.Width q X) :
    let z := if den then (q.den:ℤ) else q.num
    BPath T X (readField e den dst) (l.store h a) (l.store (Function.update h dst (some z)) a) 10 := by
  intro z
  have sub := public_pair (l.publicStore h a) 10 q (by decide) (by decide)
  change BPath T X (.seq _ _) _ _ (8+2)
  apply (fetchE lay hX ok v hq wq).seq
  refine moveB l h a sub _ dst z ?_ ?_ hT ?_
  · cases den <;> simp [z,putPair,Put]
  · cases den <;> decide
  · cases den
    · exact wq.num
    · exact wq.den

theorem small_bits {X : ℕ} {z M : ℤ} (h0 : 0 ≤ z) (le : z ≤ M) (wM : bits M ≤ X) : bits z ≤ X := by
  change z.natAbs.size ≤ X
  change M.natAbs.size ≤ X at wM
  exact (Nat.size_le_size (by omega)).trans wM

theorem small_bits_nat {X n : ℕ} {M : ℤ} (le : (n : ℤ) ≤ M) (wM : bits M ≤ X) : addressBits n ≤ X :=
  small_bits (z := (n : ℤ)) (by positivity) le wM

/-- One meter cell: both words, both bit counts, and the length sum. -/
theorem chargeCellE {T X : ℕ} {K} {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (lay : ∀ k, l.addr k+2 ≤ T) (hT : 257 ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X)
    (src : AtCell l h e k) (safe : LLL.EntrySafe e) (ok : EntryOK T h e) (q : ℚ) (hq : a k=some q)
    (wq : Rational.Width q X) (x : ℤ) (acc : h 50=some x) (empty : h 41=none ∧ h 42=none)
    (x0 : 0 ≤ x) (wsum : bits (x+LLL.field q) ≤ X) :
    BPath T X (LLL.chargeCell e) (l.store h a) (l.store (Function.update h 50 (some (x+LLL.field q))) a)
      (10+((13+5*X)+(10+((13+5*X)+5)))) := by
  let h₁ := Function.update h (41 : Port) (some q.num)
  let h₂ := Function.update h₁ (41 : Port) (some (bits q.num : ℤ))
  let h₃ := Function.update h₂ (42 : Port) (some (q.den : ℤ))
  let h₄ := Function.update h₃ (42 : Port) (some (bits (q.den : ℤ) : ℤ))
  obtain ⟨a₁,a₂,a₃,a₄⟩ := safe
  have lo (p : Port) (hl : p.val<41) : p≠41 := fun ep => by subst p; change 41<41 at hl; omega
  have lo' (p : Port) (hl : p.val<41) : p≠42 := fun ep => by subst p; change 42<41 at hl; omega
  have first : BPath T X (readField e false 41) (l.store h a) (l.store h₁ a) 10 :=
    readFieldE lay hT hX ok src false 41 q hq wq
  have nx := (bitsB l h₁ a 41 41 q.num (by simp [h₁]) hT two wq.num).mono
    (show 13+5*bits q.num ≤ 13+5*X by have := wq.num; omega)
  have src₂ := LLL.cellUpdate (LLL.cellUpdate src 41 q.num (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄))
    41 (bits q.num : ℤ) (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄)
  have ok₂ : EntryOK T h₂ e := (ok.update 41 q.num (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄)).update 41 _
    (lo _ a₁) (lo _ a₂) (lo _ a₃) (lo _ a₄)
  have second : BPath T X (readField e true 42) (l.store h₂ a) (l.store h₃ a) 10 :=
    readFieldE lay hT hX ok₂ src₂ true 42 q hq wq
  have dx := (bitsB l h₃ a 42 42 (q.den : ℤ) (by simp [h₃]) hT two wq.den).mono
    (show 13+5*bits (q.den : ℤ) ≤ 13+5*X by have := wq.den; omega)
  have len : LLL.field q=2*((bits q.num : ℤ)+(bits (q.den : ℤ) : ℤ))+3 := by
    have e := Encoding.encRat_length q
    simp only [LLL.field,e]
    change ((2*(q.num.natAbs.size+q.den.size)+3 : ℕ) : ℤ)=2*((q.num.natAbs.size : ℤ)+(q.den.size : ℤ))+3
    push_cast; ring
  have nb0 : (0 : ℤ) ≤ (bits q.num : ℤ) := by positivity
  have db0 : (0 : ℤ) ≤ (bits (q.den : ℤ) : ℤ) := by positivity
  have ok4 : defined LLL.sumLengths h₄ := by
    simp [LLL.sumLengths,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,h₄,h₃,h₂,h₁,acc,Function.update_apply]
  have ad : ((addressBits q.den : ℕ) : ℤ)=((bits (q.den : ℤ) : ℕ) : ℤ) := rfl
  have bd4 : ArithBd X LLL.sumLengths h₄ := by
    simp [LLL.sumLengths,ArithBd,Arith.update,Arith.val,Arith.dst,h₄,h₃,h₂,h₁,acc,Function.update_apply]
    (repeat' apply And.intro) <;> first
      | exact small_bits (by positivity) (by rw [len] at wsum ⊢; omega) wsum
      | exact small_bits (by omega) (by rw [len] at wsum ⊢; omega) wsum
      | exact small_bits (by norm_num) (by rw [len] at wsum ⊢; omega) wsum
      | exact small_bits_nat (by rw [len] at wsum ⊢; push_cast; omega) wsum
      | omega
  have add := arithB l a hT LLL.sumLengths h₄ ok4 bd4
  refine ((first.seq (nx.seq (second.seq (dx.seq add)))).weaken ?_).mono (by simp [LLL.sumLengths])
  apply headers_inc
  have n : bits q.num=q.num.natAbs.size := rfl
  have d : bits (q.den : ℤ)=q.den.size := rfl
  intro i z hit
  by_cases p : i=50 <;> by_cases b : i=41 <;> by_cases c : i=42 <;>
    simp_all [LLL.sumLengths,result,Arith.update,Arith.val,Arith.dst,h₄,h₃,h₂,h₁,Function.update_apply,
      Encoding.encRat_length,Nat.cast_add,Nat.cast_mul,n,d,LLL.field] <;> omega

/-- The shape prefix of the meter: two bit counts and six header additions. -/
theorem shapeE {T X K} {m d : ℕ} (l : Layout K) (h : Headers) (a : Grid K) (rd : Port) (low : rd.val < 16)
    (height : h rd=some (m : ℤ)) (rank : h 1=some (d : ℤ)) (empty : h 41=none ∧ h 42=none)
    (hT : 257 ≤ T) (two : 2 ≤ X) (ws : bits (LLL.shape m d : ℤ) ≤ X) :
    TPath T X (LLL.shapeCode rd) (l.store h a) (l.store (Function.update h 50 (some (LLL.shape m d : ℤ))) a) := by
  let h₁ := Function.update h (41 : Port) (some (bits (m : ℤ) : ℤ))
  let h₂ := Function.update h₁ (42 : Port) (some (bits (d : ℤ) : ℤ))
  have sm : (m : ℤ) ≤ (LLL.shape m d : ℤ) := by unfold LLL.shape; push_cast; omega
  have sd : (d : ℤ) ≤ (LLL.shape m d : ℤ) := by unfold LLL.shape; push_cast; omega
  have x := bitsB l h a rd 41 (m : ℤ) height hT two (small_bits (by positivity) sm ws)
  have y := bitsB l h₁ a 1 42 (d : ℤ) (by simp [h₁,rank]) hT two (small_bits (by positivity) sd ws)
  have ne (i : Port) (e : 16 ≤ i.val) : rd≠i := by rintro rfl; omega
  have bm : bits (m : ℤ)=m.size := rfl
  have bd : bits (d : ℤ)=d.size := rfl
  have ok : defined (LLL.shapeOps rd) h₂ := by
    simp [LLL.shapeOps,defined,Arith.ready,Arith.val,Arith.dst,Arith.update,h₂,h₁,rank,height,
      ne 41 (by decide),ne 42 (by decide),ne 50 (by decide),Function.update_apply]
  have bdd : ArithBd X (LLL.shapeOps rd) h₂ := by
    simp [LLL.shapeOps,ArithBd,Arith.val,Arith.dst,Arith.update,h₂,h₁,rank,height,bm,bd,
      ne 41 (by decide),ne 42 (by decide),ne 50 (by decide),Function.update_apply]
    (repeat' apply And.intro) <;> first
      | exact small_bits (by positivity) (by unfold LLL.shape; push_cast; omega) ws
      | exact small_bits (by norm_num) (by unfold LLL.shape; push_cast; omega) ws
      | exact small_bits_nat (by unfold LLL.shape; push_cast; omega) ws
      | omega
  have finish := arithB l a hT (LLL.shapeOps rd) h₂ ok bdd
  refine (TPath.ofB (x.seq (y.seq finish))).weaken ?_
  apply headers_inc
  intro i z hv
  by_cases e : i=50 <;> by_cases f : i=41 <;> by_cases g : i=42 <;>
    simp_all [LLL.shape,LLL.shapeOps,result,Arith.update,Arith.dst,Arith.val,h₁,h₂,Function.update_apply,
      ne 41 (by decide),ne 42 (by decide),ne 50 (by decide),Nat.cast_add,Nat.cast_mul] <;> omega

/-- The whole meter `LLL.widthCode rows e` measuring `C5.width B`. -/
theorem widthE {T X K} {m d : ℕ} (l : Layout K) (h : Headers) (a : Grid K) (rows : Counter) (e : Entry)
    (B : Mat m d) (read : LLL.Readable l h a e B) (safe : LLL.EntrySafe e)
    (ri : rows.index=20) (rl : rows.left=21) (low : rows.length.val < 16)
    (md : h rows.length=some (m : ℤ)) (rank : h 1=some (d : ℤ))
    (fr : Gram.Free rows h) (fc : Gram.Free Gram.cols h) (empty : h 41=none ∧ h 42=none)
    (lay : ∀ k, l.addr k+2 ≤ T) (hT : 257 ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X) (mT : m ≤ T) (dT : d ≤ T)
    (entry : ∀ (g : Headers) (i : Fin m) (j : Fin d), LLL.Agrees h g → g 20=some (i.val : ℤ) →
      g 16=some (j.val : ℤ) → EntryOK T g e)
    (wB : ∀ i j, Rational.Width (B i j) X) (wtot : bits ((C5.width B : ℕ) : ℤ) ≤ X) :
    TPath T X (LLL.widthCode rows e) (l.store h a) (l.store (Function.update h 50 (some (C5.width B : ℤ))) a) := by
  let S := 10+((13+5*X)+(10+((13+5*X)+5)))
  let term (i : Fin m) (j : Fin d) : ℤ := LLL.field (B i j)
  let line (i : Fin m) := ∑ j, term i j
  let val (k : ℕ) : ℤ := LLL.shape m d+LLL.prefSum line k
  let init := Function.update h (50 : Port) (some (LLL.shape m d : ℤ))
  have ne : rows.length≠50 := by intro eq; rw [eq] at low; change 50 < 16 at low; omega
  have fr' : Gram.Free rows init := by simpa [Gram.Free,init,ri,rl] using fr
  have tnn (i : Fin m) (j : Fin d) : 0 ≤ term i j := by simp [term,LLL.field]
  have lnn (i : Fin m) : 0 ≤ line i := Finset.sum_nonneg (fun j _ => tnn i j)
  have bv : val m=(C5.width B : ℤ) := by
    simp [val,LLL.field,term,line,LLL.shape,C5.width,Encoding.size_eq_sum,encNat_length,← Nat.size_eq_bits_len]; ring
  have full := LLL.sum_full line
  have below (k : ℕ) : val k ≤ (C5.width B : ℤ) := by
    rw [← bv]; dsimp only [val]
    have := prefixLe line lnn k
    omega
  have above (k : ℕ) : 0 ≤ val k := by
    dsimp only [val]
    have := prefixNonneg line lnn k
    omega
  have each (i : Fin m) :
      let cur := rows.env (Function.update init 50 (some (val i.val))) m i.val
      BPath T X (Gram.cols.code (LLL.chargeCell e)) (l.store cur a)
        (l.store (Function.update cur 50 (some (val (i.val+1)))) a) (loopSteps d S) := by
    intro cur
    let sub (k : ℕ) := val i.val+LLL.prefSum (term i) k
    have dim : cur 1=some (d : ℤ) := by simp [cur,Counter.env,ri,rl,init,rank]
    have cf : Gram.Free Gram.cols cur := by
      simpa [Gram.Free,Gram.cols,cur,Counter.env,ri,rl,init] using fc
    have step := LLL.sum_step line i
    have enter (j : Fin d) :
        let hh := Gram.cols.env (Function.update cur 50 (some (sub j.val))) d j.val
        BPath T X (LLL.chargeCell e) (l.store hh a) (l.store (Function.update hh 50 (some (sub (j.val+1)))) a) S := by
      intro hh
      have fixed : LLL.Agrees h hh := by
        intro p hf
        have different (t : Port) (ht : ¬LLL.Fixed t) : p≠t := fun eq => ht (eq ▸ hf)
        simp [hh,cur,Counter.env,Gram.cols,ri,rl,init,different 50 (by simp [LLL.Fixed]),
          different 16 (by simp [LLL.Fixed]),different 17 (by simp [LLL.Fixed]),different 20 (by simp [LLL.Fixed]),
          different 21 (by simp [LLL.Fixed])]
      have r20 : hh 20=some (i.val : ℤ) := by simp [hh,cur,Counter.env,Gram.cols,ri,rl]
      have c16 : hh 16=some (j.val : ℤ) := by simp [hh,Counter.env,Gram.cols]
      obtain ⟨key,loc,stored⟩ := read hh i j fixed r20 c16
      have free : hh 41=none ∧ hh 42=none := by simpa [hh,cur,Counter.env,Gram.cols,ri,rl,init] using empty
      have inner := prefixLe (term i) (tnn i) (j.val+1)
      have inner0 := prefixNonneg (term i) (tnn i) j.val
      have stepj := LLL.sum_step (term i) j
      have x0 : 0 ≤ sub j.val := by have := above i.val; dsimp only [sub]; omega
      have wsum : bits (sub j.val+LLL.field (B i j)) ≤ X := by
        apply small_bits (by have := tnn i j; dsimp only [term] at this; omega) _ wtot
        have := below (i.val+1)
        dsimp only [sub,val,line,term] at this stepj inner step ⊢
        omega
      have charge := chargeCellE lay hT hX two loc safe (entry hh i j fixed r20 c16) (B i j) stored (wB i j)
        (sub j.val) (by simp [hh,Counter.env,Gram.cols]) free x0 wsum
      have e : sub j.val+LLL.field (B i j)=sub (j.val+1) := by
        simp only [sub,term,LLL.sum_step]; ring
      rw [e] at charge
      exact charge
    have loop := accB Gram.cols l a cur 50 d S sub (LLL.chargeCell e) dim (by decide) (by decide)
      (by decide) cf (by simp [cur,Counter.env,ri,rl,sub]) hT dT hX enter
    simpa [sub,val,LLL.sum_step,line,add_assoc] using loop
  have ws : bits (LLL.shape m d : ℤ) ≤ X := by
    apply small_bits (by positivity) _ wtot
    have := below 0
    simpa [val] using this
  have start := shapeE l h a rows.length low md rank empty hT two ws
  have whole := accB rows l a init 50 m (loopSteps d S) val (Gram.cols.code (LLL.chargeCell e))
    (by simp [init,ne,md]) (by rw [ri]; decide) (by rw [rl]; decide) ne fr' (by simp [init,val]) hT mT hX each
  have total := start.seq (TPath.ofB whole)
  have e2 : Function.update init 50 (some (val m))=Function.update h 50 (some (C5.width B : ℤ)) := by
    simp only [init,bv,Function.update_idem]
  rw [e2] at total
  exact total

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
