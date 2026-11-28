import LinftySVP.Layered.Impl.ReduceBasis.MVHeightSetup
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightSum
import LinftySVP.Layered.Impl.ReduceBasis.MVSequence

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def savedRegs : Finset ℕ := {89,222,223,224,225,226,227}
structure Saved (old now : Memory) : Prop where
  b : now 222=old basis.val
  s : now 223=old stride.val
  v : now 224=old facets.val
  n : now 225=old count.val
  a : now 226=old arena.val
  t : now 227=old target.val

theorem Saved.keep {a b c D} (s : Saved a b) (f : SameOutside D b c)
    (safe : ∀ i∈Finset.Icc 222 227,i∉D) : Saved a c :=
  ⟨(f _ (safe _ (by decide))).trans s.b,(f _ (safe _ (by decide))).trans s.s,(f _ (safe _ (by decide))).trans s.v,
    (f _ (safe _ (by decide))).trans s.n,(f _ (safe _ (by decide))).trans s.a,(f _ (safe _ (by decide))).trans s.t⟩

def gramParts : List Text := [save,copyBasis,headers,Gram.code,constants]
def frontRegs := savedRegs ∪ copyRegs ∪ headerWrites ∪ gramRegs ∪ {44,45,46}
def work (p m d : ℕ) := Finset.Ico p (Gram.limit p m d)

theorem save_path (v : Memory) (lit : Literals v) :
    ∃ b, Physical save v b ∧ SameOutside savedRegs v b ∧ Saved v b ∧ b 89=v arena.val := by
  let os : Ops := [mov 222 basis,mov 223 stride,mov 224 facets,mov 225 count,mov 226 arena,mov 227 target,mov 89 arena]
  obtain ⟨st, fr⟩ := Physical.blockFrame os v savedRegs
  refine ⟨_,st,fr,?_,?_⟩
  all_goals try constructor
  all_goals simp [os,mov,zero,basis,stride,facets,count,arena,target,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lit.1]

theorem copy_sub (p m d : ℕ) : words p (2*(m*d))⊆work p m d := by
  intro i hi; simp [words] at hi
  simp [work,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega

theorem gram_setup {m d} (B : Mat m d) (p s cp : ℕ) (v : Memory) (mat : BasisAt B p s v)
    (ptr : v arena.val=(cp : ℤ)) (high : 257<cp) (sep : ∀ (i : Fin m) (j : Fin d), p+i.val*s+2*j.val+1<cp)
    (lit : Literals v) :
    ∃ f, Physical (seqs gramParts) v f ∧ SameOutside (frontRegs∪work cp m d) v f ∧ Saved v f ∧ Literals f ∧
      f rows.val=(m : ℤ) ∧ f rank.val=(d : ℤ) ∧ f 166=(Gram.baseS cp m d : ℤ) ∧
      ∀ j : Fin d, Rational.Pair f (Gram.baseS cp m d+2*j.val) (gsSq B j) := by
  obtain ⟨a,first,va,saved,next⟩ := save_path v lit
  have ma := mat.keepBank va (by decide) (by decide)
  have la := local_literals (va.mono (by decide : savedRegs⊆locals 228)) lit
  obtain ⟨b,copy,ab,stored⟩ := copy_matrix_path B p s cp a ma high sep (next.trans ptr) la
  have reg (r : R) (safe : r.val∉copyRegs) := ab r.val (by have := r.isLt; simp [words,safe]; omega)
  have lb : Literals b := ⟨(reg 44 (by decide)).trans la.1,(reg 45 (by decide)).trans la.2.1,(reg 46 (by decide)).trans la.2.2⟩
  obtain ⟨c,set,bc,stat⟩ := headers_path cp m d b ((reg arena (by decide)).trans ((va _ (by decide)).trans ptr))
    ((reg rows (by decide)).trans ma.height) ((reg rank (by decide)).trans ma.columns) lb
  have read (i : Fin m) (j : Fin d) := keepPair bc
    (by simp [headerWrites]; omega : cp+2*(i.val*d+j.val)∉headerWrites)
    (by simp [headerWrites]; omega : cp+2*(i.val*d+j.val)+1∉headerWrites) (stored i j)
  obtain ⟨e,run,ce,vals⟩ := gram_path B cp high c stat read
  let os : Ops := [.const zero 0,.const one 1,.const two 2]
  let f := evalBlock os e
  obtain ⟨reset, ef⟩ := Physical.blockFrame os e {44,45,46}
  let later := copyRegs ∪ headerWrites ∪ gramRegs ∪ ({44,45,46} : Finset ℕ)
  let D := later∪work cp m d
  have inc {W : Finset ℕ} (sub : W⊆later) : W⊆D := sub.trans Finset.subset_union_left
  have af : SameOutside D a f := (((ab.mono (Finset.union_subset_union (by decide : copyRegs⊆later) (copy_sub cp m d))).trans
    (bc.mono (inc (by decide)))).trans (ce.mono (Finset.union_subset_union (by decide : gramRegs⊆later) (by rfl)))).trans (ef.mono (inc (by decide)))
  have preserve : ∀ i∈Finset.Icc 222 227,i∉D := by
    intro i hi; exact Finset.notMem_union.mpr ⟨(by decide : ∀ i∈Finset.Icc 222 227,i∉later) i hi,
      fun mem => by have q := (Finset.mem_Ico.mp mem).1; simp at hi; omega⟩
  have regC (i : R) (free : i.val∉gramRegs) := ce i.val (by have := i.isLt; simp [gramArea,free]; omega)
  have hc0 : c 160=(m : ℤ) := Option.some.inj stat.n
  have hc1 : c 161=(d : ℤ) := Option.some.inj stat.rank
  have endF (i : R) (free : i.val∉gramRegs) (nof : i.val∉({44,45,46} : Finset ℕ)) := (ef i.val nof).trans (regC i free)
  have vf := (va.mono ((show savedRegs⊆frontRegs by decide).trans Finset.subset_union_left)).trans
    (af.mono (Finset.union_subset_union (by decide : later⊆frontRegs) (by rfl)))
  refine ⟨f,first.seq (copy.seq (set.seq (run.seq (reset.seq (Physical.skip _))))),vf,saved.keep af preserve,?_,
    (endF rows (by decide) (by decide)).trans hc0,(endF rank (by decide) (by decide)).trans hc1,
    (endF 166 (by decide) (by decide)).trans (Option.some.inj stat.square),?_⟩
  · simp [f,os,Literals,zero,one,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  · intro j
    have q : cp≤Gram.baseS cp m d := by simp [Gram.baseS,Gram.baseG]; omega
    exact keepPair ef (by simp; omega) (by simp; omega) (vals j)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
