import LinftySVP.Layered.Impl.ReduceBasis.ShortPageFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideFrame (At Bin)
open private SlideFrame.calculated SlideFrame.selectNat
  from LinftySVP.Layered.Impl.ReduceBasis.SlideFrameArith

theorem Access.equiv {T X a b P} (h : Access T X a P) (eq : Grid.Link.Equiv a b) :
    Access T X b P := by
  intro w top wide u hu
  obtain ⟨v,k,path⟩ := h w top wide u hu
  exact ⟨v,k,Grid.Link.steps eq path⟩

private theorem atomOfBlock {T X o P} (h : Access T X (Layered.block [o]) P) :
    Access T X (op o) P :=
  h.equiv (by intro pc; simp [Layered.block,MV.op,Grid.Link.fragment_seq])

theorem calculate {T X fp : ℕ} {h : Store} (k : Bin) (x y : ℕ)
    (top : 257 ≤ T) (addr : T.size ≤ X) (hx : x ≤ T) (hy : y ≤ T)
    (product : k = .twiceMul → x*y ≤ T) :
    Access T X k.code (fun u => At fp h u ∧ u 152=(x : ℤ) ∧ u 153=(y : ℤ)) := by
  have proof (os : Ops)
      (bound : ∀ u, (At fp h u ∧ u 152=(x : ℤ) ∧ u 153=(y : ℤ)) →
        (blockBudget os u).top ≤ T ∧ (blockBudget os u).width ≤ X)
      (det : ∀ o ∈ os, ∀ r, o.lower bank 0 ≠ .fairBit r) := Access.block os _ det bound
  cases k with
  | twiceMul =>
    apply proof [.mul 152 152 153,.add 152 152 152] _ (by simp [Named.Op.lower])
    intro u hu
    have wp : bits ((x : ℤ)*y) ≤ X := by
      rw [←Nat.cast_mul]
      exact Kern.bits_nat ((Nat.size_le_size (product rfl)).trans addr)
    simp [blockBudget,atomBudget,Budget.join,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,hu.2.1,hu.2.2]
    repeat' apply And.intro
    all_goals first | omega | exact Kern.ab_le (by omega) addr
  | add | mul | sub =>
    apply atomOfBlock
    apply proof _ _ (by simp [Named.Op.lower])
    intro u hu
    simp [blockBudget,atomBudget,Budget.join,Named.Op.lower,bank,Op.instruction,
      memoryAddresses,operands,hu.2.1,hu.2.2]
    repeat' apply And.intro
    all_goals first | omega | exact Kern.ab_le (by omega) addr

theorem nonnegative {T X fp : ℕ} {h : Store} (x y : ℕ)
    (top : 257 ≤ T) (addr : T.size ≤ X) (hx : x ≤ T) (hy : y ≤ T) :
    Access T X (.ifPos 152 .skip (op (.const 152 0)))
      (fun u => At fp h u ∧ u 152=(x : ℤ)-y) := by
  intro w ht hw u hu
  have reg : ctl < w.hi := by change 256 < w.hi; omega
  have wide : bits (u 152) ≤ (w.env 0).width := by
    rw [hu.2]
    exact (Kern.bits_neg_le (abs_le.mpr ⟨by omega,by omega⟩ : |(x : ℤ)-y| ≤ T) addr).trans hw
  by_cases on : 0 < u 152
  · exact ⟨u,1,Steps.ifTrue on reg wide (Steps.skip w u)⟩
  · obtain ⟨v,j,path⟩ := literal (T := T) (X := X) 152 0 (fun _ => True) (by omega)
      (by change 0 ≤ X; omega) w ht hw u trivial
    exact ⟨_,1+j+2,Steps.ifFalse on reg wide path⟩

theorem binary {T X fp : ℕ} {h : Store} (k : Bin) (dst a b x y : ℕ)
    (high : 257 < fp) (room : fp+96 ≤ T) (di : dst < 96) (ai : a < 96) (bi : b < 96)
    (ra : h a=some (x : ℤ)) (rb : h b=some (y : ℤ))
    (hx : x ≤ T) (hy : y ≤ T) (hz : k.natValue x y ≤ T) (addr : T.size ≤ X) :
    Access T X ((SlideFrame.Action.binary k dst a b).text) (At fp h) := by
  have first := (get (i := a) 152 high (by omega) addr (Kern.bits_le (by omega) (by exact_mod_cast hx) addr)).weaken
    (P' := At fp h) (fun _ hu => ⟨hu.pointer,hu.values _ _ ra⟩)
  have oldFirst := SlideFrame.get (h := h) 152 (by decide) (by decide) high ra
  have second := (get (i := b) 153 high (by omega) addr (Kern.bits_le (by omega) (by exact_mod_cast hy) addr)).weaken
    (P' := fun u => At fp h u ∧ u 152=(x : ℤ)) (fun _ hu => ⟨hu.1.pointer,hu.1.values _ _ rb⟩)
  have oldSecond := SlideFrame.loadKeep (h := h) 153 (by decide) (by decide) high rb
    (fun u => u 152=(x : ℤ)) (fun fr rd => (fr 152 (by decide)).trans rd)
  have mid := calculate (h := h) (fp := fp) k x y (by omega) addr hx hy (by
    intro eq; subst k; change 2*(x*y) ≤ T at hz; omega)
  have oldMid := SlideFrame.calculated (h := h) (fp := fp) k (x : ℤ) (y : ℤ)
  have last (n : ℕ) (hn : n ≤ T) : Access T X (SlideWorkspace.put dst 152)
      (fun u => At fp h u ∧ u 152=(n : ℤ)) :=
    (put (i := dst) 152 (by decide) high (by omega) addr
      (Kern.bits_le (by omega) (by exact_mod_cast hn) addr)).weaken (fun _ hu => ⟨hu.1.pointer,hu.2⟩)
  cases k with
  | sub =>
    have cl := nonnegative (h := h) (fp := fp) x y (by omega) addr hx hy
    have tail := (last (x-y) hz).seq (SlideFrame.put (h := h) (i := dst) (z := ((x-y : ℕ) : ℤ))
      152 (by decide) di) (Access.skip T X _)
    exact first.seq oldFirst (second.seq oldSecond (mid.seq oldMid (cl.seq (SlideFrame.selectNat (h := h) (fp := fp) x y) tail)))
  | add | mul | twiceMul =>
    have tail := (last _ hz).seq (SlideFrame.put (h := h) (i := dst) 152 (by decide) di) (Access.skip T X _)
    apply first.seq oldFirst
    apply second.seq oldSecond
    apply mid.seq oldMid
    simpa [Bin.value,Bin.natValue,Nat.cast_add,Nat.cast_mul,two_mul] using tail

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
