import LinftySVP.Layered.Impl.ReduceBasis.ArrayInstructions

/-! Addresses of one rectangular rational array. The base, word stride in the
row direction, and both indices are in caller registers 160--255. The column
direction uses two consecutive words per coefficient. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

abbrev Port := Fin 96
def Port.reg (i : Port) : Reg := ⟨160+i.val,by have := i.isLt; omega⟩

structure Entry where
  base : Port
  stride : Port
  row : Port
  col : Port
deriving DecidableEq

def Entry.address (e : Entry) (s : Store) : ℤ :=
  word s e.base.reg + (word s e.row.reg * word s e.stride.reg + 2*word s e.col.reg)

def Entry.header (e : Entry) (s : Store) :=
  (s e.base.reg).isSome ∧ (s e.stride.reg).isSome ∧ (s e.row.reg).isSome ∧ (s e.col.reg).isSome

def Entry.pointer (e : Entry) : Ops :=
  [.mul 130 e.row.reg e.stride.reg,.add 131 e.col.reg e.col.reg,
    .add 130 130 131,.add 130 e.base.reg 130,.const 131 1,.add 131 130 131]

def loadPair (e : Entry) (n d : Reg) : Ops := e.pointer ++ [.load n 130,.load d 131]
def savePair (e : Entry) (n d : Reg) : Ops := e.pointer ++ [.store 130 n,.store 131 d]

def Known (s : Store) (p : ℕ) (q : ℚ) := s p=some q.num ∧ s (p+1)=some (q.den : ℤ)
def putPair (s : Store) (p : ℕ) (q : ℚ) := Put (Put s p q.num) (p+1) q.den

theorem Port.high (i : Port) : 160 ≤ i.reg.val := Nat.le_add_right 160 i.val
theorem Port.public (i : Port) : Public i.reg.val := by
  have upper := i.reg.isLt
  have lower := i.high
  simp [Public,temps,show ctl=256 from rfl]; omega

private theorem matches_put {s : Store} {m : Memory} {p : ℕ} {x : ℤ}
    (old : Represents s m) (atP : m p=x) : Represents (Put s p x) m := by
  intro j z h
  by_cases e : j=p
  · subst j; simpa [Put,atP] using h
  · exact old j z (by simpa [Put,e] using h)

/-- Normalized arithmetic on the two register pairs. Values outside scalar
scratch are retained, and the output pair is available for a store. -/
noncomputable def rational {s : Store} (op : Rational.Kind) (x y : ℚ)
    (hx : Known s 10 x) (hy : Known s 12 y) :
    Path (Rational.code op) s (putPair (finish s) 10 (op.value x y)) := by
  let B := max (max (bits x.num) (bits (x.den : ℤ))) (max (bits y.num) (bits (y.den : ℤ)))
  refine ⟨⟨68+60*B,257,2*B+1⟩,∅,?_⟩
  intro w m fit rep
  obtain ⟨cap,wide⟩ := fit
  have room : 256<w.hi := cap
  obtain ⟨v,k,st,b,f,out,_⟩ := Rational.run op x y B
    ⟨rep _ _ hx.1,rep _ _ hx.2⟩ ⟨rep _ _ hy.1,rep _ _ hy.2⟩
    ⟨by dsimp [B]; omega,by dsimp [B]; omega⟩ ⟨by dsimp [B]; omega,by dsimp [B]; omega⟩ room wide
  have sub : Normalize.writes ⊆ temps := by decide
  have h : Represents (finish s) m := by
    intro i z hi; by_cases e : i∈temps <;> simp_all [finish]
    exact rep i z hi
  have h' := represents_frame (finish_public s) h (f.mono sub)
  exact ⟨v,k,st,b,by simpa using f.mono sub,matches_put (matches_put h' out.num) out.den⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
