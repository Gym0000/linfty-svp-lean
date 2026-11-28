import LinftySVP.Layered.Enumeration.Impl.Dispatch.SeedScan

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Merge
open Amplify (addr_word)

set_option linter.unusedSimpArgs false

theorem room_pos (p : Prices) (a : Input) :
    0 < p.coordinate.atInput a ∧ 0 < p.slotPoly.atInput a ∧ 0 < p.slots a := by
  have h : ∀ P : Polynomial, 0 < P.atInput a := by
    intro P
    unfold Polynomial.atInput
    exact Nat.mul_pos (by omega) (Nat.pow_pos a.positive)
  exact ⟨h _,h _,Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right ..)⟩

theorem layout_bounds (p : Prices) (a : Input) :
    a.X ≤ (p.window a).hi ∧ 256 < (p.window a).hi ∧
      p.coordinate.atInput a ≤ p.outputRoom a ∧ p.outputRoom a ≤ (p.window a).hi ∧
      p.slotPoly.atInput a ≤ p.slots a ∧ 3^a.n ≤ p.slots a := by
  have aWin := (Image.windowBounds p a).1
  change cap a.n a.S ≤ _ at aWin
  have cap' : a.X ≤ cap a.n a.S := by
    have ns : a.n ≤ a.S := Preprocessing.Encoding.basis_dim_le_size a.B
    have num : 2*a.n ≤ bootstrapWords a.n a.S := by unfold bootstrapWords; omega
    unfold cap
    change a.n+a.S+1 ≤ _
    omega
  have capTop : 256 < cap a.n a.S := by unfold cap; omega
  have pos := room_pos p a
  have out : p.coordinate.atInput a ≤ p.outputRoom a := by
    unfold Prices.outputRoom
    have mid : p.coordinate.atInput a ≤ (a.n+2)*(2*p.coordinate.atInput a+64) :=
      (by omega : p.coordinate.atInput a ≤ 2*p.coordinate.atInput a+64).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    exact mid.trans ((Nat.le_mul_of_pos_right _ (by decide)).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have top : p.outputRoom a ≤ (p.window a).hi :=
    (Nat.le_add_left _ _ : p.outputRoom a ≤ p.logBase a).trans (p.handle_addresses_lt a).1.le
  have slots := room_pos p a
  refine ⟨cap'.trans aWin,capTop.trans_le aWin,out,top,?_,?_⟩
  · unfold Prices.slots
    exact (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).trans (Nat.le_add_left _ _)
  · unfold Prices.slots
    exact (Nat.le_mul_of_pos_right _ slots.2.1).trans (Nat.le_add_left _ _)

private theorem degree_le {a : Input} (P : Polynomial) : P.degree ≤ P.atInput a := by
  have x : 2 ≤ a.X := by have := a.valid.1; change 2 ≤ a.n+a.S+1; omega
  exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left x _)).trans
    (Nat.le_mul_of_pos_left _ (by simp))

structure PowerArgs (p : Prices) (a : Input) (m : Memory) : Prop where
  scan : ScanResult a m
  x : m 46 = a.X
  cd : m 47 = p.coordinate.degree
  cc : m 48 = (p.coordinate.coefficient+1 : ℕ)
  sd : m 50 = p.slotPoly.degree
  sc : m 51 = (p.slotPoly.coefficient+1 : ℕ)

theorem powers_setup (p : Prices) (a : Input) {m : Memory} (scan : ScanResult a m) :
    let u := evalBlock (setupPowers p.layout) m
    Steps (p.window a) (block (setupPowers p.layout)) m u 6 ∧
      SameOutside layoutScratch m u ∧ PowerArgs p a u := by
  let W := p.window a
  have bound := layout_bounds p a
  have bank : 256 < W.hi := bound.2.1
  obtain ⟨zero,one,two,three,dim,size⟩ := scan
  obtain ⟨c1,d1,c2,d2⟩ := p.layout_literal_bits a
  have wn : bits (a.n : ℤ) ≤ (W.env 0).width := p.handle_bits_zero a (by simp [Prices.handle])
  have wS : bits (a.S : ℤ) ≤ (W.env 0).width := p.handle_bits_zero a (by simp [Prices.handle])
  have wsum : bits ((a.n : ℤ)+(a.S : ℤ)) ≤ (W.env 0).width := by
    rw [← Nat.cast_add]
    apply addr_word
    have h := bound.1
    change a.n+a.S+1 ≤ W.hi at h
    omega
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := addr_word (by omega : 1 ≤ W.hi)
  let ls : List Signed.Line :=
    [.add 46 40 80 a.n a.S, .add 46 46 13 ((a.n : ℤ)+a.S) 1,
      .lit 47 p.coordinate.degree, .lit 48 (p.coordinate.coefficient+1 : ℕ),
      .lit 50 p.slotPoly.degree, .lit 51 (p.slotPoly.coefficient+1 : ℕ)]
  have c1' : bits ((p.coordinate.coefficient : ℤ)+1) ≤ (W.env 0).width := by exact_mod_cast c1
  have c2' : bits ((p.slotPoly.coefficient : ℤ)+1) ≤ (W.env 0).width := by exact_mod_cast c2
  have d1' : addressBits p.coordinate.degree ≤ (W.env 0).width := d1
  have d2' : addressBits p.slotPoly.degree ≤ (W.env 0).width := d2
  have good : Signed.valid W layoutScratch ls m := by
    simp only [ls,Signed.valid,Signed.Line.allowed,Signed.Line.dest,Signed.Line.put,Signed.Line.value,
      Layered.Refines.Arithmetic.eval,Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      layoutScratch,Finset.mem_Ico,dim,size,one,wn,wS,wsum,w1,c1,d1,c2,d2,c1',c2',d1',d2']
    simp
    exact ⟨d1',c1',d2',c2'⟩
  obtain ⟨safe,frame,eval⟩ := Signed.trace bank good
  change evalBlock (setupPowers p.layout) m = _ at eval
  refine ⟨Steps.block _ safe,evalBlock_frame frame,?_⟩
  rw [eval]
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp [ls,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Finsupp.update_apply,Layered.Refines.Arithmetic.eval,zero,one,two,three,dim,size,Input.X]

structure PowerResult (p : Prices) (a : Input) (m : Memory) : Prop where
  args : PowerArgs p a m
  coord : m 49 = (a.X^p.coordinate.degree : ℕ)
  slots : m 52 = (a.X^p.slotPoly.degree : ℕ)
  exponential : m 53 = (3^a.n : ℕ)

theorem powers_path (p : Prices) (a : Input) {m : Memory} (h : PowerArgs p a m) :
    ∃ u, Steps (p.window a)
      (.seq (Machine.power 49 46 47) (.seq (Machine.power 52 46 50) (Machine.power 53 15 40)))
      m u (5*p.coordinate.degree+5+(5*p.slotPoly.degree+5+(5*a.n+5))) ∧
      SameOutside layoutScratch m u ∧ PowerResult p a u := by
  let W := p.window a
  let H := p.coordinate.atInput a
  let P := p.slotPoly.atInput a
  have bd := layout_bounds p a
  have bank : 256 < W.hi := bd.2.1
  have adrH : H ≤ W.hi := bd.2.2.1.trans bd.2.2.2.1
  have adrP : P ≤ W.hi := bd.2.2.2.2.1.trans (p.handle_addresses_lt a).2.2.2.2.le
  have powBound (P' : Polynomial) (hu : P'.atInput a ≤ W.hi) :
      ∀ i ≤ P'.degree, (a.X^i).size ≤ (W.env 0).width := by
    intro i hi
    have le : a.X^P'.degree ≤ P'.atInput a := Nat.le_mul_of_pos_left _ (by simp)
    exact addr_word (((Nat.pow_le_pow_right a.positive hi).trans le).trans hu)
  have xw : a.X.size ≤ (W.env 0).width := addr_word bd.1
  have nle : a.n ≤ W.hi := (show a.n ≤ a.X by change a.n ≤ a.n+a.S+1; omega).trans bd.1
  have pow3 (i : ℕ) (hi : i ≤ a.n) : (3^i).size ≤ (W.env 0).width :=
    addr_word (((Nat.pow_le_pow_right (by decide) hi).trans bd.2.2.2.2.2).trans
        (p.handle_addresses_lt a).2.2.2.2.le)
  obtain ⟨t,tRun,ft,t49⟩ := Powers.dynamic (w := W) 49 46 47 a.X p.coordinate.degree
    (by decide) (by decide) h.x h.cd h.scan.zero h.scan.one bd.2.1
    ((degree_le p.coordinate).trans adrH) (powBound _ adrH) xw
  obtain ⟨v,vRun,fv,v52⟩ := Powers.dynamic (w := W) 52 46 50 a.X p.slotPoly.degree
    (by decide) (by decide) ((ft 46 (by decide)).trans h.x)
    ((ft 50 (by decide)).trans h.sd) ((ft 12 (by decide)).trans h.scan.zero)
    ((ft 13 (by decide)).trans h.scan.one) bd.2.1 ((degree_le p.slotPoly).trans adrP)
    (powBound _ adrP) xw
  have keep (i : ℕ) (f : i ∉ ({49,212,ctl} : Finset ℕ))
      (g : i ∉ ({52,212,ctl} : Finset ℕ)) : v i = m i := (fv i g).trans (ft i f)
  obtain ⟨u,uRun,fu,u53⟩ := Powers.dynamic (w := W) 53 15 40 3 a.n (by decide) (by decide)
    ((keep 15 (by decide) (by decide)).trans h.scan.three)
    ((keep 40 (by decide) (by decide)).trans h.scan.dimension)
    ((keep 12 (by decide) (by decide)).trans h.scan.zero)
    ((keep 13 (by decide) (by decide)).trans h.scan.one)
    bd.2.1 nle pow3 (addr_word (by omega : 3 ≤ W.hi))
  have same (i : ℕ) (f : i ∉ ({49,212,ctl} : Finset ℕ))
      (g : i ∉ ({52,212,ctl} : Finset ℕ)) (h : i ∉ ({53,212,ctl} : Finset ℕ)) : u i = m i :=
    (fu i h).trans (keep i f g)
  refine ⟨u,tRun.seq (vRun.seq uRun), (ft.mono (by decide)).trans
    ((fv.mono (by decide)).trans (fu.mono (by decide))),?_⟩
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_,u53⟩
  · exact (same 12 (by decide) (by decide) (by decide)).trans h.scan.zero
  · exact (same 13 (by decide) (by decide) (by decide)).trans h.scan.one
  · exact (same 14 (by decide) (by decide) (by decide)).trans h.scan.two
  · exact (same 15 (by decide) (by decide) (by decide)).trans h.scan.three
  · exact (same 40 (by decide) (by decide) (by decide)).trans h.scan.dimension
  · exact (same 80 (by decide) (by decide) (by decide)).trans h.scan.size
  · exact (same 46 (by decide) (by decide) (by decide)).trans h.x
  · exact (same 47 (by decide) (by decide) (by decide)).trans h.cd
  · exact (same 48 (by decide) (by decide) (by decide)).trans h.cc
  · exact (same 50 (by decide) (by decide) (by decide)).trans h.sd
  · exact (same 51 (by decide) (by decide) (by decide)).trans h.sc
  · exact (fu 49 (by decide)).trans ((fv 49 (by decide)).trans t49)
  · exact (fu 52 (by decide)).trans v52

end LinftySVP.Layered.Enumeration.Impl.Dispatch
