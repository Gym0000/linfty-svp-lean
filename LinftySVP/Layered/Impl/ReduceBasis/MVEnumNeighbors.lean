import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def neighborsPrefix {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d) (lo : ℚ)
    (A : Table d) (ops pk k : ℕ) :=
  (V.take k).foldl (fun r v => r >>= fun a => C5.relax B t z lo a v) (⟨A,ops,[],pk⟩ : Run (Table d))
theorem neighbors_next {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d) (lo : ℚ)
    (A : Table d) (ops pk : ℕ) (i : Fin V.length) :
    neighborsPrefix B t V z lo A ops pk (i.val+1) =
      (neighborsPrefix B t V z lo A ops pk i.val >>= fun a => C5.relax B t z lo a V[i]) := by
  unfold neighborsPrefix; rw [List.take_succ_eq_append_getElem i.isLt,List.foldl_append]; rfl

theorem relax_size {m d} (B : Mat m d) (t : Point m) (x : Coeff d) (lo : ℚ) (A : Table d) (y : Coeff d) :
    (C5.relax B t x lo A y).out.size=A.size := by
  rw [Relax.model_eq]; dsimp only [C5.arithmetic]; unfold Relax.resultTable; split <;> simp

theorem Frame.neighbor_reg {m d B t V p s tp vp zp dp tb n a b} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (f : SameOutside (neighborWrites d n dp tb) a b) (r : R) (free : r.val∉neighborRegs) : b r.val=a r.val := by
  have hi := h.layout.above; have dis := h.layout.residual; have tbHi := h.ordered
  apply f; have := r.isLt
  simp [neighborWrites,auxWords,tableWords,words,free]; omega

/-- The address block and relaxation share an entry ledger and produce the
next packed table and ledger for the same occurrence. -/
theorem neighbor_visit {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (z : Coeff d) (q : ℚ) (vec : CoeffAt a zp z) (zpReg : a Relax.u.val=(zp : ℤ))
    (price : Rational.Pair a 182 q) (ops pk : ℕ) :
    let S := neighborsPrefix B t V z q A ops pk
    let W := neighborWrites d n dp tb
    ∀ (i : Fin V.length) (b : Memory)
      (v : SameOutside W a b ∧ Slots.At (S i.val).out tb b ∧ (S i.val).out.size=n ∧
        Ledger b (S i.val).localOps (S i.val).peak),
      b 200=(i.val : ℤ) →
      ∃ c e, Physical (block [.mul Relax.v 200 rank,.add Relax.v facets Relax.v]) b c ∧
        Physical Relax.body c e ∧
        (Relax.Input B t z V[i] q (S i.val).out p s tp zp (vp+i.val*d) dp tb c ∧
          Ledger c (S i.val).localOps (S i.val).peak) ∧ SameOutside (probeWrites d n dp tb) b e ∧
        SameOutside W a e ∧ Slots.At (S (i.val+1)).out tb e ∧ (S (i.val+1)).out.size=n ∧
        Ledger e (S (i.val+1)).localOps (S (i.val+1)).peak := by
  intro S W i b v ix
  let os : Ops := [.mul Relax.v 200 rank,.add Relax.v facets Relax.v]
  let c := evalBlock os b
  have set := Physical.blockRun os b (by simp [os,Named.Op.lower])
  have bc := evalBlock_frame (d := ({184} : Finset ℕ)) (m := b) (ops := os) (by
    simp [os,Relax.v,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have toProbe : ({184} : Finset ℕ)⊆probeWrites d n dp tb :=
    (show ({184} : Finset ℕ)⊆probeRegs by decide).trans Finset.subset_union_left
  have ac := v.1.trans (bc.mono (toProbe.trans (probe_sub ..)))
  have hc := h.keep (ac.mono (neighbor_sub ..))
  have hb := h.keep (v.1.mono (neighbor_sub ..))
  have b161 : b 161=(d : ℤ) := hb.input.matrix.columns
  have b166 : b 166=(vp : ℤ) := hb.input.listPtr
  have y : c Relax.v.val=((vp+i.val*d : ℕ) : ℤ) := by
    simp [c,os,Relax.v,facets,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,b161,b166,ix]
  have hi := h.layout.above
  have zd := h.layout.residual
  have td := h.ordered
  have zC := vec.untouched ac (by
    intro j; have low : zp+j.val∉neighborRegs := fun hit => by
      have bank := (show neighborRegs⊆Face.bankArea by decide) hit; simp [Face.bankArea] at bank; omega
    change zp+j.val∉neighborRegs ∪ auxWords d n dp tb
    simp [low,auxWords,tableWords,words]; have := j.isLt; omega)
  have src : Relax.Input B t z V[i] q (S i.val).out p s tp zp (vp+i.val*d) dp tb c :=
    ⟨hc.prices,hc.relaxLayout i,(h.neighbor_reg ac Relax.u (by decide)).trans zpReg,y,hc.trialPtr,hc.tablePtr,
      v.2.2.1 ▸ hc.cap,zC,hc.input.vecs i,⟨(h.neighbor_reg ac 182 (by decide)).trans price.num,
        (h.neighbor_reg ac 183 (by decide)).trans price.den⟩,v.2.1.keep bc (by decide)⟩
  have cashC := v.2.2.2.keep bc (by decide) (by decide)
  obtain ⟨e,relax,ce,newA,meter⟩ := Relax.body_path src _ _ cashC
  have bound := relax_sub B t q (S i.val).out (z+V[i]) dp tb
  rw [v.2.2.1] at bound
  have be := (bc.mono toProbe).trans (ce.mono bound)
  refine ⟨c,e,set,relax,⟨src,cashC⟩,be,v.1.trans (be.mono (probe_sub ..)),?_,?_,?_⟩
  · simpa only [S,neighbors_next,Bind.bind] using newA
  · simpa only [S,neighbors_next,Bind.bind,relax_size] using v.2.2.1
  · simpa only [S,neighbors_next,Bind.bind] using meter

theorem neighbors_path {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (cap : A.size=n) (stored : Slots.At A tb a) (z : Coeff d) (q : ℚ) (vec : CoeffAt a zp z)
    (zpReg : a Relax.u.val=(zp : ℤ)) (price : Rational.Pair a 182 q) (ops pk : ℕ) (cash : Ledger a ops pk) :
    let r := V.foldlM (C5.relax B t z q) A
    ∃ b, Physical neighbors a b ∧ SameOutside (neighborWrites d n dp tb) a b ∧ Slots.At r.out tb b ∧
      r.out.size=n ∧ Ledger b (ops+r.localOps) (max pk r.peak) := by
  intro r
  let S := neighborsPrefix B t V z q A ops pk
  let W := neighborWrites d n dp tb
  let Inv (i : ℕ) (b : Memory) := SameOutside W a b ∧ Slots.At (S i).out tb b ∧ (S i).out.size=n ∧ Ledger b (S i).localOps (S i).peak
  have ctr : cursors 200 201⊆W := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (k : ℕ) {b c : Memory} (fr : SameOutside (cursors 200 201) b c) (v : Inv k b) : Inv k c :=
    ⟨v.1.trans (fr.mono ctr),v.2.1.keep fr (by decide),v.2.2.1,v.2.2.2.keep fr (by decide) (by decide)⟩
  let os : Ops := [.mul Relax.v 200 rank,.add Relax.v facets Relax.v]
  let stepText := seqs [block os,Relax.body]
  have step (i : Fin V.length) (b : Memory) (v : Inv i.val b) (ix : b 200=(i.val : ℤ))
      (_ : b 201=((V.length-i.val : ℕ) : ℤ)) (_ : b 45=1) :
      ∃ c, Physical stepText b c ∧ SameOutside (probeWrites d n dp tb) b c ∧ Inv (i.val+1) c := by
    obtain ⟨_,e,set,relax,_,be,frame,cells,size,paid⟩ := neighbor_visit h A z q vec zpReg price ops pk i b v ix
    exact ⟨e,set.seq (relax.seq (Physical.skip _)),be,frame,cells,size,paid⟩
  have init : Inv 0 a := ⟨SameOutside.refl _ _,stored,cap,cash⟩
  have free (j : ℕ) (eq : j=200 ∨ j=201 ∨ j=45) : j∉probeWrites d n dp tb := by
    have hi := h.layout.above; have zd := h.layout.residual; have td := h.ordered
    rcases eq with rfl|rfl|rfl <;> simp [probeWrites,probeRegs,Relax.registers,locals,auxWords,words,tableWords,show ctl=256 from rfl] <;> omega
  obtain ⟨b,loop,_,out⟩ := times_path 200 201 count stepText V.length Inv (probeWrites d n dp tb)
    (by decide) (by decide) (by decide) (by decide) (free 200 (by simp)) (free 201 (by simp)) (free 45 (by simp))
    stable step a init h.input.listLen h.input.literals.1 h.input.literals.2.1
  have last : S V.length = ⟨r.out,ops+r.localOps,r.calls,max pk r.peak⟩ := by
    dsimp only [S,neighborsPrefix]; rw [List.take_length,Face.fold_run]; rfl
  exact ⟨_,loop,out.1,by simpa only [last] using out.2.1,by simpa only [last] using out.2.2.1,
    by simpa only [last] using out.2.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
