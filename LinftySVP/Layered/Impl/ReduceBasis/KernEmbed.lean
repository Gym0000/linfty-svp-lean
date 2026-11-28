import LinftySVP.Layered.Impl.ReduceBasis.KernApply
import LinftySVP.Layered.Impl.ReduceBasis.TopProgram
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal

/-! The column embedding `embedChange` (six frame loads and the transposed
`n × n` paint with `select`/`writeInteger`) in the public window, with an
explicit count. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Slice Known reg field)

/-! ### Public combinators -/

theorem skipP (w : Window) (D : Finset ℕ) (P : Memory → Prop) : Top.PFrag w .skip D P P 0 :=
  fun u h => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,h⟩

theorem blockP {w : Window} (ops : Ops) {D : Finset ℕ} {P Q : Memory → Prop}
    (safe : ∀ u, P u → safeBlock w ops u) (eff : ∀ u, P u → SameOutside D u (evalBlock ops u) ∧ Q (evalBlock ops u)) :
    Top.PFrag w (block ops) D P Q ops.length := by
  intro u h
  obtain ⟨fr,q⟩ := eff u h
  exact ⟨_,_,Steps.block _ (safe u h),le_rfl,fr,q⟩

theorem atomP {w : Window} (o : I) {D : Finset ℕ} {P Q : Memory → Prop} (det : ∀ r, o.lower bank 0≠.fairBit r)
    (safe : ∀ u, P u → safeOp w u (o.lower bank 0))
    (eff : ∀ u, P u → SameOutside D u ((o.lower bank 0).eval u false) ∧ Q ((o.lower bank 0).eval u false)) :
    Top.PFrag w (op o) D P Q 1 := by
  intro u h
  obtain ⟨fr,q⟩ := eff u h
  exact ⟨_,1,Steps.atom o det (safe u h),le_rfl,fr,q⟩

theorem yesP {w : Window} {r : Fin 256} {a b : Text} {D : Finset ℕ} {P Q : Memory → Prop} {f : ℕ} {x : ℤ}
    (pos : 0<x) (source : ∀ m, P m → m r.val=x) (reg : ctl<w.hi) (word : bits x ≤ (w.env 0).width)
    (g : Top.PFrag w a D P Q f) : Top.PFrag w (.ifPos r a b) D P Q (1+f) := by
  intro m h
  obtain ⟨v,k,st,bd,fr,hv⟩ := g m h
  have eq := source m h
  exact ⟨v,_,Steps.ifTrue (eq ▸ pos) reg (eq ▸ word) st,by omega,fr,hv⟩

theorem noP {w : Window} {r : Fin 256} {a b : Text} {D : Finset ℕ} {P Q : Memory → Prop} {f : ℕ} {x : ℤ}
    (off : ¬0<x) (source : ∀ m, P m → m r.val=x) (reg : ctl<w.hi) (word : bits x ≤ (w.env 0).width)
    (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (g : Top.PFrag w b D P Q f) : Top.PFrag w (.ifPos r a b) D P Q (3+f) := by
  intro m h
  obtain ⟨v,k,st,bd,fr,hv⟩ := g m h
  have eq := source m h
  exact ⟨_,_,Steps.ifFalse (eq ▸ off) reg (eq ▸ word) st,by omega,fr.update hc 1,stable v hv⟩

theorem bits_twice {w : Window} {z : ℤ} (h : z.natAbs ≤ 2*w.hi) : bits z ≤ (w.env 0).width := by
  change z.natAbs.size ≤ w.width+(max w.hi 0).size+2
  rw [Nat.max_zero]
  have : z.natAbs.size ≤ w.hi.size+1 := by
    rw [Nat.size_le]
    have := Nat.lt_size_self w.hi
    rw [pow_succ]; omega
  omega

theorem subP {w : Window} {D : Finset ℕ} {P : Memory → Prop} (a b : R) (x y : ℤ)
    (va : ∀ u, P u → u a.val=x) (vb : ∀ u, P u → u b.val=y) (temp : 144∈D)
    (stable : ∀ m value, P m → P (m.update 144 value)) (high : 256<w.hi)
    (wx : x.natAbs ≤ 2*w.hi) (wy : y.natAbs ≤ 2*w.hi) :
    Top.PFrag w (op (.sub 144 a b)) D P (fun m => P m ∧ m 144=x-y) 1 := by
  apply atomP (.sub 144 a b) (by simp [Named.Op.lower])
  · intro u hu
    have := a.isLt; have := b.isLt
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,va u hu,vb u hu]
    refine ⟨⟨by omega,by omega,by omega⟩,bits_twice wx,bits_twice wy⟩
  · intro m hm
    have f := (SameOutside.refl D m).update temp (x-y)
    simpa [Named.Op.lower,bank,Op.eval,Finsupp.update_apply,va m hm,vb m hm] using
      And.intro f (And.intro (stable m (x-y) hm) (show (m.update 144 (x-y)) 144=x-y by simp))

theorem testP {w : Window} {D : Finset ℕ} {P Q : Memory → Prop} {yes no : Text} {S : ℕ} (x y : ℤ)
    (hc : ctl∈D) (reset : ∀ m, Q m → Q (m.update ctl 1)) (high : 256<w.hi) (wz : (x-y).natAbs ≤ 2*w.hi)
    (left : y<x → Top.PFrag w yes D P Q S) (right : ¬y<x → Top.PFrag w no D P Q S) :
    Top.PFrag w (.ifPos 144 yes no) D (fun m => P m ∧ m 144=x-y) Q (3+S) := by
  have reg : ctl<w.hi := by change 256<w.hi; exact high
  by_cases lt : y<x
  · exact (yesP (x := x-y) (by omega) (fun _ h => h.2) reg (bits_twice wz)
      (fun u h => left lt u h.1)).fee (by omega)
  · exact noP (x := x-y) (by omega) (fun _ h => h.2) reg (bits_twice wz) hc reset (fun u h => right lt u h.1)

/-- A two-register test `op (.sub 144 a b)` followed by `ifPos 144`. -/
theorem branchP {w : Window} {D : Finset ℕ} {P Q : Memory → Prop} {yes no : Text} {S : ℕ} (a b : R) (x y : ℤ)
    (va : ∀ u, P u → u a.val=x) (vb : ∀ u, P u → u b.val=y)
    (temp : 144∈D) (hc : ctl∈D) (stable : ∀ m value, P m → P (m.update 144 value))
    (reset : ∀ m, Q m → Q (m.update ctl 1)) (high : 256<w.hi)
    (wx : x.natAbs ≤ 2*w.hi) (wy : y.natAbs ≤ 2*w.hi) (wz : (x-y).natAbs ≤ 2*w.hi)
    (left : y<x → Top.PFrag w yes D P Q S) (right : ¬y<x → Top.PFrag w no D P Q S) :
    Top.PFrag w (.seq (op (.sub 144 a b)) (.ifPos 144 yes no)) D P Q (1+(3+S)) :=
  (subP a b x y va vb temp stable high wx wy).seq (testP x y hc reset high wz left right)

theorem branchSkipP {w : Window} {D : Finset ℕ} {P Q : Memory → Prop} {yes no : Text} {S : ℕ} (a b : R) (x y : ℤ)
    (va : ∀ u, P u → u a.val=x) (vb : ∀ u, P u → u b.val=y)
    (temp : 144∈D) (hc : ctl∈D) (stable : ∀ m value, P m → P (m.update 144 value))
    (reset : ∀ m, Q m → Q (m.update ctl 1)) (high : 256<w.hi)
    (wx : x.natAbs ≤ 2*w.hi) (wy : y.natAbs ≤ 2*w.hi) (wz : (x-y).natAbs ≤ 2*w.hi)
    (left : y<x → Top.PFrag w yes D P Q S) (right : ¬y<x → Top.PFrag w no D P Q S) :
    Top.PFrag w (.seq (op (.sub 144 a b)) (.seq (.ifPos 144 yes no) .skip)) D P Q (1+((3+S)+0)) :=
  (subP a b x y va vb temp stable high wx wy).seq ((testP x y hc reset high wz left right).seq (skipP w D Q))

theorem literalP {w : Window} (D : Finset ℕ) (r : R) (z : ℤ) (inside : r.val∈D) (P : Memory → Prop)
    (high : 256<w.hi) (wz : z.natAbs ≤ 2*w.hi) :
    Top.PFrag w (op (.const r z)) D P (fun m => m r.val=z) 1 := by
  apply atomP (.const r z) (by simp [Named.Op.lower])
  · intro u _
    have := r.isLt
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
    exact ⟨by omega,bits_twice wz⟩
  · intro u _
    simpa [Named.Op.lower,bank,Op.eval,Finsupp.update_apply] using
      And.intro ((SameOutside.refl D u).update inside z) (show (u.update r.val z) r.val=z by simp)

theorem bits_nonneg {w : Window} {z : ℤ} (h0 : 0 ≤ z) (h : z ≤ 2*(w.hi : ℤ)) : bits z ≤ (w.env 0).width := by
  apply bits_twice
  have := Int.natAbs_of_nonneg h0
  omega


theorem diagonalP (w : Window) {d : ℕ} (i j : Fin d) (P : Memory → Prop)
    (row : ∀ u, P u → u 180=(i.val : ℤ)) (col : ∀ u, P u → u 178=(j.val : ℤ))
    (stable : ∀ u a, P u → P (u.update 144 a)) (high : 256<w.hi) (dT : d ≤ w.hi) :
    Top.PFrag w SlideMatrices.outside SlideEmbed.scratch P (SlideEmbed.Val (if i=j then 1 else 0)) 9 := by
  refine (branchSkipP (S := 5) 180 178 (i.val : ℤ) (j.val : ℤ) row col (by decide) (by simp [SlideEmbed.scratch])
    stable (SlideEmbed.reset _) high (by simp; omega) (by simp; omega) (by omega) ?_ ?_).fee (by norm_num)
  · intro gt
    have neq : i≠j := by rintro rfl; omega
    rw [if_neg neq]; exact (literalP _ 142 0 (by decide) _ high (by simp)).fee (by norm_num)
  · intro le
    refine (branchP (S := 1) (D := SlideEmbed.scratch) 178 180 (j.val : ℤ) (i.val : ℤ) col row (by decide)
      (by simp [SlideEmbed.scratch]) stable (SlideEmbed.reset _) high (by simp; omega) (by simp; omega) (by omega)
      ?_ ?_).fee (by norm_num)
    · intro gt
      rw [if_neg (by (rintro rfl; omega))]; exact literalP _ 142 0 (by decide) _ high (by simp)
    · intro ge
      rw [if_pos (Fin.ext (by omega))]; exact literalP _ 142 1 (by decide) _ high (by simp; omega)

theorem insideP (w : Window) {n d : ℕ} (start : ℕ) (V : Change n) (p dst : ℕ) (i j : Fin d)
    (iv : start ≤ i.val ∧ i.val-start < n) (jv : start ≤ j.val ∧ j.val-start < n)
    (room : p+2*(n*n) < w.hi) (wV : ∀ a b, bits (V a b) ≤ (w.env 0).width) :
    Top.PFrag w SlideMatrices.inside SlideEmbed.scratch (SlideEmbed.shifted start V p dst i j)
      (SlideEmbed.Val (V ⟨_,iv.2⟩ ⟨_,jv.2⟩)) 5 := by
  let a := i.val-start
  let b := j.val-start
  let addr := p+2*(b*n+a)
  have ia : (i.val : ℤ)-start=(a : ℤ) := by dsimp [a]; omega
  have ja : (j.val : ℤ)-start=(b : ℤ) := by dsimp [b]; omega
  have loc : ((p : ℤ)+(((b : ℤ)*n+a)+((b : ℤ)*n+a))).toNat=addr := by dsimp [addr]; omega
  have read (u) (h : SlideEmbed.shifted start V p dst i j u) : u addr=V ⟨a,iv.2⟩ ⟨b,jv.2⟩ :=
    h.1.1.coeff ⟨a,iv.2⟩ ⟨b,jv.2⟩
  have bn : b*n+a < n*n := by
    have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt jv.2); rw [Nat.succ_mul] at this; dsimp [a,b] at *; omega
  have link : ((b*n : ℕ) : ℤ)=(b : ℤ)*(n : ℤ) := Nat.cast_mul b n
  have nT : n ≤ w.hi := by
    rcases Nat.eq_zero_or_pos n with h|h
    · omega
    · have := Nat.le_mul_self n; omega
  apply blockP
  · intro u h
    have ne : addr≠140 := by dsimp [addr]; have := h.1.1.above; omega
    simp [safeBlock,safeOp,SlideMatrices.inside,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,h.1.1.length,h.1.1.src,h.2.1,h.2.2,ia,ja,loc,ne,read u h]
    have pa := h.1.1.above
    have n1 : 1 ≤ n := by omega
    have nsq := Nat.le_mul_self n
    refine ⟨⟨⟨by omega,by omega,by omega⟩,Top.abBelow (by omega),Top.abBelow (by omega)⟩,
      ⟨⟨by omega,by omega⟩,bits_nonneg (by positivity) (by omega),Top.abBelow (by omega)⟩,
      ⟨by omega,bits_nonneg (by omega) (by omega)⟩,
      ⟨⟨by omega,by omega,by omega⟩,Top.abBelow (by omega),bits_nonneg (by omega) (by omega)⟩,
      ⟨by omega,by omega,by dsimp [addr]; omega⟩,bits_nonneg (by omega) (by omega),wV _ _⟩
  · intro u h
    have ne : addr≠140 := by dsimp [addr]; have := h.1.1.above; omega
    refine ⟨evalBlock_frame (by simp [SlideMatrices.inside,SlideEmbed.scratch,SlidePlane.locals,writesIn,Named.Op.lower,
      bank,Op.writeAddress]),?_⟩
    simp [SlideEmbed.Val,SlideMatrices.inside,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      h.1.1.length,h.1.1.src,h.2.1,h.2.2,ia,ja,loc,ne,read u h]
    rfl

theorem natAbs_sub_le (a b N : ℕ) (ha : a ≤ N) (hb : b ≤ N) : ((a : ℤ)-b).natAbs ≤ N := by
  rcases le_total a b with h|h
  · have e : (a : ℤ)-b=-((b-a : ℕ) : ℤ) := by push_cast [h]; ring
    rw [e,Int.natAbs_neg]; simp; omega
  · have e : (a : ℤ)-b=((a-b : ℕ) : ℤ) := by push_cast [h]; ring
    rw [e]; simp; omega

theorem natAbs_sub_sub_le (a b c N : ℕ) (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) :
    ((a : ℤ)-((b : ℤ)-c)).natAbs ≤ 2*N := by
  have := natAbs_sub_le b c N hb hc
  omega

theorem selectP (w : Window) {n d : ℕ} (start : ℕ) (V : Change n) (p dst : ℕ) (i j : Fin d)
    (room : p+2*(n*n) < w.hi) (nT : n < w.hi) (sT : start < w.hi) (dT : d ≤ w.hi) (high : 256<w.hi)
    (wV : ∀ a b, bits (V a b) ≤ (w.env 0).width) :
    Top.PFrag w SlideMatrices.select SlideEmbed.scratch (SlideEmbed.state start V p dst i j)
      (SlideEmbed.Val (embed start V i j)) 27 := by
  let E := SlideEmbed.shifted start V p dst i j
  let A := embed start V i j
  let x := (i.val : ℤ)-start
  let y := (j.val : ℤ)-start
  let os : Ops := [.sub 146 180 167,.sub 147 178 167,.sub 144 167 180]
  have init : Top.PFrag w (block os) SlideEmbed.scratch (SlideEmbed.state start V p dst i j)
      (fun u => E u ∧ u 144= -x) 3 := by
    apply blockP
    · intro u h
      simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,memoryAddresses,
        operands,h.1.origin,h.2.1,h.2.2]
      exact ⟨⟨⟨by omega,by omega,by omega⟩,Top.abBelow (by omega),Top.abBelow (by omega)⟩,
        ⟨⟨by omega,by omega,by omega⟩,Top.abBelow (by omega),Top.abBelow (by omega)⟩,
        ⟨by omega,by omega,by omega⟩,Top.abBelow (by omega),Top.abBelow (by omega)⟩
    · intro u h
      have f : SameOutside ({144,146,147} : Finset ℕ) u (evalBlock os u) := by
        apply evalBlock_frame; simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]
      have fr := f.mono (show ({144,146,147} : Finset ℕ)⊆SlideEmbed.scratch by decide)
      refine ⟨fr,⟨⟨h.1.keep (fr.mono (SlideEmbed.scratch_in ..)),(f 180 (by decide)).trans h.2.1,
        (f 178 (by decide)).trans h.2.2⟩,?_,?_⟩,?_⟩
      all_goals simp [os,x,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.origin,h.2.1,h.2.2]
  have stable (u : Memory) (z : ℤ) (h : E u) : E (u.update 144 z) :=
    ⟨⟨h.1.1.keep (((SameOutside.refl SlideEmbed.scratch u).update (by decide) z).mono (SlideEmbed.scratch_in ..)),
      by simpa [Finsupp.update_apply] using h.1.2.1,by simpa [Finsupp.update_apply] using h.1.2.2⟩,
      by simpa [Finsupp.update_apply] using h.2.1,by simpa [Finsupp.update_apply] using h.2.2⟩
  let valid := start ≤ i.val ∧ i.val-start < n ∧ start ≤ j.val ∧ j.val-start < n
  have reject (bad : ¬valid) : Top.PFrag w SlideMatrices.outside SlideEmbed.scratch E (SlideEmbed.Val A) 9 := by
    have eq : A=(if i=j then 1 else 0) := by
      simp [A,embed,show ¬(start ≤ i.val ∧ i.val-start < n ∧ start ≤ j.val ∧ j.val-start < n) from bad]
    rw [eq]; exact diagonalP w i j E (fun _ h => h.1.2.1) (fun _ h => h.1.2.2) stable high dT
  have ix : ∀ u, E u → u 146=x := fun _ h => h.2.1
  have jx : ∀ u, E u → u 147=y := fun _ h => h.2.2
  have sz : ∀ u, E u → u 168=(n : ℤ) := fun _ h => h.1.1.length
  have other (left : ¬0< -x) : Top.PFrag w (.seq (op (.sub 144 167 178)) (.ifPos 144 SlideMatrices.outside
      (.seq (op (.sub 144 168 146)) (.ifPos 144 (.seq (op (.sub 144 168 147))
        (.ifPos 144 SlideMatrices.inside SlideMatrices.outside)) SlideMatrices.outside))))
      SlideEmbed.scratch E (SlideEmbed.Val A) 21 := by
    refine (branchP (S := 17) 167 178 (start : ℤ) (j.val : ℤ) (fun _ h => h.1.1.origin) (fun _ h => h.1.2.2)
      (by decide) (by simp [SlideEmbed.scratch]) stable (SlideEmbed.reset A) high (by simp; omega) (by simp; omega)
      (by have := natAbs_sub_le start j.val w.hi (by omega) (by omega); omega) ?_ ?_).fee (by norm_num)
    · intro bad; exact (reject (by dsimp [valid,x,y] at *; omega)).fee (by norm_num)
    · intro jl
      refine branchP (S := 13) 168 146 (n : ℤ) x sz ix (by decide) (by simp [SlideEmbed.scratch]) stable
        (SlideEmbed.reset A) high (by simp; omega) (by omega)
        (natAbs_sub_sub_le n i.val start w.hi (by omega) (by omega) (by omega)) ?_ ?_
      · intro ih'
        refine branchP (S := 9) 168 147 (n : ℤ) y sz jx (by decide) (by simp [SlideEmbed.scratch]) stable
          (SlideEmbed.reset A) high (by simp; omega) (by omega)
          (natAbs_sub_sub_le n j.val start w.hi (by omega) (by omega) (by omega)) ?_ ?_
        · intro jh'
          have good : valid := by dsimp [valid,x,y] at *; omega
          have eq : A=V ⟨_,good.2.1⟩ ⟨_,good.2.2.2⟩ := dif_pos good
          rw [eq]; exact (insideP w start V p dst i j ⟨good.1,good.2.1⟩ ⟨good.2.2.1,good.2.2.2⟩ room wV).fee (by norm_num)
        · intro bad; exact reject (by dsimp [valid,x,y] at *; omega)
      · intro bad; exact (reject (by dsimp [valid,x,y] at *; omega)).fee (by norm_num)
  refine Top.PFrag.fee (f := 3+((3+21)+0)) ?_ (by norm_num)
  refine init.seq (Top.PFrag.seq ?_ (skipP w _ _))
  have reg : ctl<w.hi := by change 256<w.hi; exact high
  have wnx : bits (-x) ≤ (w.env 0).width := bits_twice (by rw [Int.natAbs_neg]; omega)
  by_cases off : 0< -x
  · exact (yesP off (fun _ h => h.2) reg wnx (fun u h => reject (by dsimp [valid,x] at *; omega) u h.1)).fee
      (by norm_num)
  · exact noP off (fun _ h => h.2) reg wnx (by simp [SlideEmbed.scratch]) (SlideEmbed.reset A)
      (fun u h => other off u h.1)

theorem writeP (w : Window) {d : ℕ} (dst : ℕ) (i j : Fin d) (z : ℤ) (hd : 257<dst) (room : dst+2*(d*d) < w.hi)
    (wz : bits z ≤ (w.env 0).width) :
    Top.PFrag w (SlideMatrices.writeInteger true) (SlidePlane.writes (SlideEmbed.address dst true i j))
      (fun u => u 161=(d : ℤ) ∧ u 166=(dst : ℤ) ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ) ∧ u 142=z)
      (fun v => Rational.Pair v (SlideEmbed.address dst true i j) (z : ℚ)) 8 := by
  let wd := SlideEmbed.address dst true i j
  have ih := i.isLt; have jh := j.isLt
  have jd : j.val*d+i.val < d*d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt jh); rw [Nat.succ_mul] at this; omega
  have a : ((dst : ℤ)+(((j.val : ℤ)*d+i.val)+((j.val : ℤ)*d+i.val))).toNat=wd := by
    dsimp [wd,SlideEmbed.address,SlideTransfer.linear]; omega
  have b : ((dst : ℤ)+(((j.val : ℤ)*d+i.val)+((j.val : ℤ)*d+i.val))+1).toNat=wd+1 := by
    dsimp [wd,SlideEmbed.address,SlideTransfer.linear]; omega
  have high : 257<wd := by dsimp [wd,SlideEmbed.address]; omega
  have top : wd+1<w.hi := by dsimp [wd,SlideEmbed.address,SlideTransfer.linear]; omega
  have ne (k : ℕ) (low : k≤149) : k≠wd := by omega
  have inv (k : ℕ) (low : k≤149) : wd≠k := by omega
  have link : ((j.val*d : ℕ) : ℤ)=(j.val : ℤ)*(d : ℤ) := Nat.cast_mul _ _
  have nn0 : (0 : ℤ) ≤ (j.val : ℤ)*(d : ℤ) := by positivity
  have dsq := Nat.le_mul_self d
  apply blockP
  · intro u h
    simp [safeBlock,safeOp,SlideMatrices.writeInteger,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,a,b,ne]
    (repeat' apply And.intro) <;> first
      | omega
      | exact Top.abBelow (by omega)
      | exact wz
      | exact bits_nonneg (by positivity) (by omega)
      | exact bits_nonneg (by omega) (by omega)
  · intro u h
    refine ⟨evalBlock_frame ?_,?_⟩
    · change writesIn (SlidePlane.writes wd) _ u
      simp (disch := decide) [SlideMatrices.writeInteger,SlidePlane.writes,SlidePlane.locals,writesIn,Op.writeAddress,
        Op.eval,Named.Op.lower,bank,Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2.1,a,b,ne]
    · change Rational.Pair _ wd _
      constructor <;> simp (disch := decide) [SlideMatrices.writeInteger,evalBlock,Op.eval,Named.Op.lower,bank,
        Finsupp.update_apply,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,a,b,ne,inv]

/-! ### Counted loops in the window (as `Top.countP`, which lives in `TopPublicCopy`) -/

theorem donePF {w : Window} {r : Fin 256} {body : Text} {D : Finset ℕ} {P Q : Memory → Prop} (x : ℤ)
    (off : ¬0<x) (source : ∀ m, P m → m r.val=x) (reg : ctl<w.hi) (word : bits x ≤ (w.env 0).width)
    (hc : ctl∈D) (stable : ∀ m, P m → Q (m.update ctl 1)) : Top.PFrag w (.whilePos r body) D P Q 3 := by
  intro u h
  have e := source u h
  exact ⟨_,3,Steps.whileDone (e ▸ off) reg (e ▸ word),le_rfl,(SameOutside.refl D u).update hc 1,stable u h⟩

theorem morePF {w : Window} {r : Fin 256} {body : Text} {D : Finset ℕ} {P Q S : Memory → Prop} {f g : ℕ}
    (x : ℤ) (pos : 0<x) (source : ∀ m, P m → m r.val=x) (reg : ctl<w.hi) (word : bits x ≤ (w.env 0).width)
    (hc : ctl∈D) (stable : ∀ m, Q m → Q (m.update ctl 1))
    (first : Top.PFrag w body D P Q f) (rest : Top.PFrag w (.whilePos r body) D Q S g) :
    Top.PFrag w (.whilePos r body) D P S (1+f+2+g) := by
  intro u h
  have e := source u h
  obtain ⟨v,i,st,bi,fr,hv⟩ := first u h
  obtain ⟨z,j,tt,bj,fz,hz⟩ := rest _ (stable v hv)
  exact ⟨z,1+i+2+j,Steps.whileMore (e ▸ pos) reg (e ▸ word) st tt,by omega,(fr.update hc 1).trans fz,hz⟩

theorem countPF (w : Window) (c : Counter) (n : ℕ) (D : Finset ℕ) (t : Text) (P : ℕ → Memory → Prop) (fee : ℕ)
    (sub : SlideCount.scratch c ⊆ D) (high : 256<w.hi) (nb : n<w.hi)
    (dim : ∀ i u, P i u → u c.length.reg.val=(n : ℤ))
    (stable : ∀ i {u v}, SameOutside (SlideCount.scratch c) u v → P i u → P i v)
    (step : ∀ i : Fin n, Top.PFrag w t D (fun m => P i.val m ∧ SlideCount.head c n i.val m)
      (fun m => P (i.val+1) m ∧ m c.index.reg.val=(i.val : ℤ)) fee) :
    Top.PFrag w (c.code t) D (P 0) (P n) (2+(n*(fee+6)+3)) := by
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
  have init : Top.PFrag w (block c.start) D (P 0) (I 0) 2 := by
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
  have tick (j : Fin n) : Top.PFrag w (block c.tick) D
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
  have go (rem j : ℕ) (eq : j+rem=n) : Top.PFrag w loop D (I j) (P n) (rem*(fee+6)+3) := by
    induction rem generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      apply Top.PFrag.fee (donePF (x := 0) (by decide) (fun m h => by simpa using h.2.2) (by change 256<w.hi; omega)
        (by change (0:ℤ).natAbs.size ≤ _; simp) hc (fun u h => (clear _ u h).1)) (by omega)
    | succ rem ih =>
      have jn : j<n := by omega
      have word : bits (((n-j : ℕ) : ℤ)) ≤ (w.env 0).width := Top.bitsBelow (by omega)
      apply Top.PFrag.fee (morePF (x := ((n-j : ℕ) : ℤ)) (by omega) (fun _ h => h.2.2) (by change 256<w.hi; omega)
        word hc (clear _) ((step ⟨j,jn⟩).seq (tick ⟨j,jn⟩)) (ih (j+1) (by omega)))
      rw [Nat.succ_mul]; omega
  exact Top.PFrag.fee (init.seq (go n 0 (by simp))) (by omega)

theorem retainP {w : Window} {t : Text} {D : Finset ℕ} {P Q : Memory → Prop} {f : ℕ} (x : Top.PFrag w t D P Q f)
    {E : Finset ℕ} {S : Memory → Prop} (inc : D⊆E) (post : ∀ m v, P m → SameOutside D m v → Q v → S v) :
    Top.PFrag w t E P S f := by
  intro m hm
  obtain ⟨v,k,st,bd,fr,hv⟩ := x m hm
  exact ⟨v,k,st,bd,fr.mono inc,post m v hm fr hv⟩

/-- `SlidePlane.paint` in the public window: `m·d` cells, explicit count. -/
theorem paintP (w : Window) {m d p : ℕ} (l : SlidePlane.Map m d p) (f : Mat m d) (P : Memory → Prop) (body : Text)
    (S : ℕ) (keep : ∀ {a b}, SameOutside (SlidePlane.region p m d) a b → P a → P b)
    (dim : ∀ a, P a → a 160=(m : ℤ) ∧ a 161=(d : ℤ)) (high : 256<w.hi) (mT : m<w.hi) (dT : d<w.hi)
    (each : ∀ i j, Top.PFrag w body (SlidePlane.writes (l.word i j))
      (fun a => P a ∧ a 180=(i.val : ℤ) ∧ a 178=(j.val : ℤ)) (fun a => Rational.Pair a (l.word i j) (f i j)) S) :
    Top.PFrag w (SlideMatrices.row.code (SlideMatrices.col.code body)) (SlidePlane.region p m d) P
      (fun a => P a ∧ ∀ i j, Rational.Pair a (l.word i j) (f i j)) (2+(m*((2+(d*(S+6)+3))+6)+3)) := by
  let D := SlidePlane.region p m d
  let R (k : ℕ) (a : Memory) := P a ∧ ∀ i j, i.val<k → Rational.Pair a (l.word i j) (f i j)
  have rows : SlideCount.scratch SlideMatrices.row ⊆ D :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have cols : SlideCount.scratch SlideMatrices.col ⊆ D :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have small (c : Counter) (i j) (h : c=SlideMatrices.row ∨ c=SlideMatrices.col) :
      l.word i j∉SlideCount.scratch c ∧ l.word i j+1∉SlideCount.scratch c := by
    have hi := l.above; have lo := l.lo i j
    rcases h with rfl|rfl <;> simp [SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,Port.reg,
      show ctl=256 from rfl] <;> omega
  have rkeep {c : Counter} (hc : c=SlideMatrices.row ∨ c=SlideMatrices.col) (k : ℕ) {a b}
      (fr : SameOutside (SlideCount.scratch c) a b) (hr : R k a) : R k b := by
    have s : SlideCount.scratch c⊆D := hc.elim (fun eq => eq ▸ rows) (fun eq => eq ▸ cols)
    exact ⟨keep (fr.mono s) hr.1,fun i j h => MV.keepPair fr (small c i j hc).1 (small c i j hc).2 (hr.2 i j h)⟩
  have go := countPF w SlideMatrices.row m D (SlideMatrices.col.code body) R (2+(d*(S+6)+3)) rows high mT
    (fun _ a h => (dim a h.1).1) (rkeep (Or.inl rfl)) (by
    intro i
    let I (k : ℕ) (a : Memory) := R i.val a ∧ a 180=(i.val : ℤ) ∧
      ∀ j, j.val<k → Rational.Pair a (l.word i j) (f i j)
    have loop := countPF w SlideMatrices.col d D body I S cols high dT (fun _ a h => (dim a h.1.1).2) (by
      intro k a b fr h
      exact ⟨rkeep (Or.inr rfl) i.val fr h.1,(fr 180 (by decide)).trans h.2.1,fun j hj =>
        MV.keepPair fr (small SlideMatrices.col i j (Or.inr rfl)).1 (small SlideMatrices.col i j (Or.inr rfl)).2
          (h.2.2 j hj)⟩) (by
      intro j
      let Sw := SlidePlane.writes (l.word i j)
      have high' := l.above; have lo := l.lo i j; have hi := l.hi i j
      have sub : Sw⊆D := by
        intro t h
        simp only [Sw,SlidePlane.writes,Finset.mem_insert] at h
        rcases h with rfl|rfl|rfl|h
        · exact Finset.mem_union_right _ (by simp [SlidePlane.table]; omega)
        · exact Finset.mem_union_right _ (by simp [SlidePlane.table]; omega)
        · exact rows (by simp [SlideCount.scratch])
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      have saved (r c) (ne : r≠i ∨ c≠j) : l.word r c∉Sw ∧ l.word r c+1∉Sw := by
        have sep := l.apart r c i j ne
        have low := l.lo r c
        simp [Sw,SlidePlane.writes,SlidePlane.locals,show ctl=256 from rfl]; omega
      let pre (a : Memory) := I j.val a ∧ SlideCount.head SlideMatrices.col d j.val a
      have cell := (each i j).weaken (P' := pre) (Q' := fun a => Rational.Pair a (l.word i j) (f i j))
        (fun _ h => ⟨h.1.1.1,h.1.2.1,h.2.1⟩) (fun _ _ _ _ h => h) (fun _ h => h) le_rfl
      have n180 : 180∉Sw := by simp [Sw,SlidePlane.writes,SlidePlane.locals,show ctl=256 from rfl]; omega
      have n178 : 178∉Sw := by simp [Sw,SlidePlane.writes,SlidePlane.locals,show ctl=256 from rfl]; omega
      apply retainP cell sub
      intro a b h fr out
      refine ⟨⟨⟨keep (fr.mono sub) h.1.1.1,?_⟩,(fr 180 n180).trans h.1.2.1,?_⟩,(fr 178 n178).trans h.2.1⟩
      · intro r c lt
        have sep := saved r c (Or.inl (by rintro rfl; omega))
        exact MV.keepPair fr sep.1 sep.2 (h.1.1.2 r c lt)
      · intro c le; by_cases eq : c=j
        · subst c; exact out
        · have ne : c.val≠j.val := fun e => eq (Fin.ext e)
          have sep := saved i c (Or.inr eq)
          exact MV.keepPair fr sep.1 sep.2 (h.1.2.2 c (by omega)))
    refine loop.weaken (fun a h => ⟨h.1,h.2.1,by simp⟩) ?_ (fun _ h => h) le_rfl
    intro _ a _ _ h
    refine ⟨⟨h.1.1,?_⟩,h.2.1⟩
    intro r c lt
    by_cases eq : r=i
    · subst r; exact h.2.2 c c.isLt
    · have ne : r.val≠i.val := fun e => eq (Fin.ext e)
      exact h.1.2 r c (by omega))
  exact go.weaken (fun _ h => ⟨h,by simp⟩) (fun _ a _ _ h => ⟨h.1,fun i j => h.2 i j i.isLt⟩) (fun _ h => h) le_rfl

theorem cellP (w : Window) {n d : ℕ} (start : ℕ) (V : Change n) (src dst : ℕ) (i j : Fin d) (hd : 257<dst)
    (room : src+2*(n*n) < w.hi) (nT : n < w.hi) (sT : start < w.hi) (dT : d ≤ w.hi) (high : 256<w.hi)
    (droom : dst+2*(d*d) < w.hi) (wV : ∀ a b, bits (V a b) ≤ (w.env 0).width)
    (wE : ∀ a b, bits (embed (d := d) start V a b) ≤ (w.env 0).width) :
    Top.PFrag w (.seq SlideMatrices.select (SlideMatrices.writeInteger true))
      (SlidePlane.writes ((SlideTransfer.colMap dst d d hd).word i j))
      (fun a => SlideEmbed.Input d start V src dst a ∧ a 180=(i.val : ℤ) ∧ a 178=(j.val : ℤ))
      (fun v => Rational.Pair v ((SlideTransfer.colMap dst d d hd).word i j) ((embed (d := d) start V i j : ℤ) : ℚ))
      35 := by
  let A := embed (d := d) start V
  let out (u : Memory) := u 161=(d : ℤ) ∧ u 166=(dst : ℤ) ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ) ∧ u 142=A i j
  have first : Top.PFrag w SlideMatrices.select (SlidePlane.writes ((SlideTransfer.colMap dst d d hd).word i j))
      (SlideEmbed.state start V src dst i j) out 27 := by
    apply retainP (selectP w start V src dst i j room nT sT dT high wV)
      (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    intro u v h fr val
    exact ⟨(fr _ (by decide)).trans h.1.rank,(fr _ (by decide)).trans h.1.output,
      (fr _ (by decide)).trans h.2.1,(fr _ (by decide)).trans h.2.2,val⟩
  exact (first.seq (writeP w dst i j (A i j) hd droom (wE i j))).fee (by norm_num)

theorem loadStep {w : Window} {fp s n : ℕ} (r : MV.R) {u : Memory} (hf : 257<fp) (slot : fp+s<w.hi)
    (val : n<w.hi) (h3 : u 3=(fp : ℤ)) (hs : u (fp+s)=(n : ℤ)) :
    ∃ v k, Steps w (SlideWorkspace.get s r) u v k ∧ k ≤ 3 ∧ SameOutside {155,r.val} u v ∧ v r.val=(n : ℤ) := by
  obtain ⟨v,k,st,bk,fr,out⟩ := Top.loadP w fp s n r hf slot val u (by
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
    exact ⟨h3,hs⟩)
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at out
  exact ⟨v,k,st,bk,fr,out⟩

/-- The `n × n` paint of the embedding: `n²` cells of 35 instructions. -/
def embedLoopSteps (n : ℕ) := 2+(n*((2+(n*(35+6)+3))+6)+3)
/-- Six frame loads and the paint. -/
def embedSteps (n : ℕ) := 3+(3+(3+(3+(3+(3+(embedLoopSteps n+0))))))

/-- `embedRule` (the `embed` transaction) in the public window, explicit count. -/
theorem embedP (w : Window) {n r : ℕ} (U : Change r) (fp src dst start : ℕ) (hf : 257<fp) (hs : 257<src)
    (hd : 257<dst) (apart : src+2*(r*r) ≤ dst ∨ dst+2*(n*n) ≤ src)
    (frameRoom : fp+29 < w.hi) (sroom : src+2*(r*r) < w.hi) (droom : dst+2*(n*n) < w.hi) (nT : n < w.hi)
    (rT : r < w.hi) (sT : start < w.hi)
    (wU : ∀ a b, bits (U a b) ≤ (w.env 0).width) (wE : ∀ a b, bits (embed (d := n) start U a b) ≤ (w.env 0).width) :
    Top.PRule w Top.embedChange (SlideDescriptors.bank ∪ Finset.Ico dst (dst+2*(n*n)))
      [reg 3 fp,field fp 0 n,field fp 1 n,field fp 29 src,field fp 6 start,field fp 18 r,field fp 22 dst,
        SlideMemory.change src U]
      [SlideMemory.change dst (C5.embed (d := n) start U)] (embedSteps n) := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds] at h
  obtain ⟨h3,h0,h1,h29,h6,h18,h22,words⟩ := h
  have cells := SlideWire.toPairs (SlideWire.changeGrid U) src u words
  have high : 256<w.hi := by omega
  have far (v : Memory) (x : ℕ) (hx : 257 < x) (rr : ℕ) (rl : rr < 256) (f : SameOutside {155,rr} u v) : v x=u x :=
    f x (by simp; omega)
  -- six loads
  obtain ⟨v1,k1,s1,b1,f1,o1⟩ := loadStep (w := w) 160 hf (by omega) (show n<w.hi by omega) h3 h0
  have g3 : v1 3=(fp : ℤ) := (f1 3 (by simp)).trans h3
  obtain ⟨v2,k2,s2,b2,f2,o2⟩ := loadStep (w := w) 161 hf (by omega) (show n<w.hi by omega) g3
    ((f1 _ (by simp; omega)).trans h1)
  have g3' : v2 3=(fp : ℤ) := (f2 3 (by simp)).trans g3
  obtain ⟨v3,k3,s3,b3,f3,o3⟩ := loadStep (w := w) 164 hf (by omega) (show src<w.hi by omega) g3'
    (((f2 _ (by simp; omega)).trans (f1 _ (by simp; omega))).trans h29)
  have g3'' : v3 3=(fp : ℤ) := (f3 3 (by simp)).trans g3'
  obtain ⟨v4,k4,s4,b4,f4,o4⟩ := loadStep (w := w) 167 hf (by omega) sT g3''
    ((((f3 _ (by simp; omega)).trans (f2 _ (by simp; omega))).trans (f1 _ (by simp; omega))).trans h6)
  have g4 : v4 3=(fp : ℤ) := (f4 3 (by simp)).trans g3''
  obtain ⟨v5,k5,s5,b5,f5,o5⟩ := loadStep (w := w) 168 hf (by omega) rT g4
    (((((f4 _ (by simp; omega)).trans (f3 _ (by simp; omega))).trans (f2 _ (by simp; omega))).trans
      (f1 _ (by simp; omega))).trans h18)
  have g5 : v5 3=(fp : ℤ) := (f5 3 (by simp)).trans g4
  obtain ⟨v6,k6,s6,b6,f6,o6⟩ := loadStep (w := w) 166 hf (by omega) (show dst<w.hi by omega) g5
    ((((((f5 _ (by simp; omega)).trans (f4 _ (by simp; omega))).trans (f3 _ (by simp; omega))).trans
      (f2 _ (by simp; omega))).trans (f1 _ (by simp; omega))).trans h22)
  have regs : SameOutside {155,160,161,164,167,168,166} u v6 := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    rw [f6 x (by simp; omega),f5 x (by simp; omega),f4 x (by simp; omega),f3 x (by simp; omega),
      f2 x (by simp; omega),f1 x (by simp; omega)]
  have input : SlideEmbed.Input n start U src dst v6 := by
    refine ⟨(f6 160 (by simp)).trans ((f5 160 (by simp)).trans ((f4 160 (by simp)).trans ((f3 160 (by simp)).trans
        ((f2 160 (by simp)).trans o1)))),
      (f6 161 (by simp)).trans ((f5 161 (by simp)).trans ((f4 161 (by simp)).trans ((f3 161 (by simp)).trans o2))),
      (f6 164 (by simp)).trans ((f5 164 (by simp)).trans ((f4 164 (by simp)).trans o3)),
      o6,(f6 167 (by simp)).trans ((f5 167 (by simp)).trans o4),(f6 168 (by simp)).trans o5,hs,hd,apart,?_⟩
    intro i j
    have := Nat.mul_le_mul_right r (Nat.succ_le_of_lt j.isLt); rw [Nat.succ_mul] at this
    have il := i.isLt
    rw [regs _ (by simp; omega)]
    exact (cells j i).num.trans (Rat.num_intCast _)
  let l := SlideTransfer.colMap dst n n hd
  have paint := paintP w l (fun i j => ((embed (d := n) start U i j : ℤ) : ℚ)) (SlideEmbed.Input n start U src dst)
    (.seq SlideMatrices.select (SlideMatrices.writeInteger true)) 35 (fun fr h => h.keep fr)
    (fun _ h => ⟨h.rows,h.rank⟩) high nT nT
    (fun i j => cellP w start U src dst i j hd sroom rT sT (by omega) high droom wU wE)
  obtain ⟨v7,k7,s7,b7,f7,o7⟩ := paint v6 input
  refine ⟨v7,k1+(k2+(k3+(k4+(k5+(k6+(k7+0)))))),
    s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (Steps.skip w v7))))))),?_,?_,?_⟩
  · unfold embedSteps embedLoopSteps; omega
  · have bankS (x : ℕ) (rl : 10 ≤ x ∧ x < 257) : x∈SlideDescriptors.bank ∪ Finset.Ico dst (dst+2*(n*n)) := by
      simp [SlideDescriptors.bank]; omega
    have regInc : ({155,160,161,164,167,168,166} : Finset ℕ) ⊆ SlideDescriptors.bank ∪ Finset.Ico dst (dst+2*(n*n)) := by
      intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact bankS _ (by omega)
    have regionInc : SlidePlane.region dst n n ⊆ SlideDescriptors.bank ∪ Finset.Ico dst (dst+2*(n*n)) := by
      intro x hx
      simp [SlidePlane.region,SlidePlane.locals,SlidePlane.table,SlideCount.scratch,SlideMatrices.row,
        SlideMatrices.col,Port.reg,show ctl=256 from rfl,SlideDescriptors.bank] at hx ⊢; omega
    exact (regs.mono regInc).trans (f7.mono regionInc)
  · simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,SlideMemory.basis_holds]
    exact SlideWire.fromPairs (SlideWire.changeGrid (embed (d := n) start U)) dst v7 (fun i j => o7.2 j i)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
