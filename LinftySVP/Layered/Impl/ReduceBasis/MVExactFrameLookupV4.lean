import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrameTableV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
open Algorithm Structured Kit ArrayKernel

/-- A binary lookup for kernel reduction of instruction-table checks. -/
inductive Lookup where
  | leaf (s : Facts)
  | fork (lo hi : Lookup)
  deriving Lean.ToExpr, Inhabited

def Lookup.get : Lookup → ℕ → Facts
  | .leaf s, _ => s
  | .fork lo hi, i => if i%2=0 then lo.get (i/2) else hi.get (i/2)

def Lookup.fromTable (a : Table) : ℕ → ℕ → ℕ → Lookup
  | 0, p, _ => .leaf (atPC a p)
  | k+1,p,stride => .fork (fromTable a k p (2*stride)) (fromTable a k (p+stride) (2*stride))

def lookupFor (P : Program) (initial : Facts) :=
  let a := inferTable P initial
  Lookup.fromTable a a.size.size 0 1

def Lookup.table (t : Lookup) (n : ℕ) : Table := Array.ofFn fun i : Fin n => t.get i.val
def Lookup.read (t : Lookup) (n i : ℕ) : Facts := if i<n then t.get i else {}

theorem Lookup.at_table (t : Lookup) (n i : ℕ) : atPC (t.table n) i=t.read n i := by
  by_cases hi : i<n <;> simp [atPC,table,read,hi]

def lookupInstr (t : Lookup) (n mask pc : ℕ) (o : Instr) : Bool :=
  let here := t.read n pc
  let next := t.read n (pc+1)
  match o with
  | .jmpPos r dst => decide (r≤256) && (here.onPositive r).supplies (t.read n dst) &&
      (here.read r .positive || here.supplies next)
  | .store r _ => here.read r .address && here.supplies next
  | .halt => true
  | _ => (target here o).any fun (d,v) => writeOK here next mask d v

def lookupCheck (t : Lookup) (n mask pc : ℕ) : Program → Bool
  | [] => true
  | x::xs => lookupInstr t n mask pc x && lookupCheck t n mask (pc+1) xs

theorem lookup_correct (t : Lookup) (n mask pc : ℕ) (P : Program) :
    checkFrom (t.table n) mask pc P=lookupCheck t n mask pc P := by
  induction P generalizing pc with
  | nil => rfl
  | cons x xs ih =>
    simp only [checkFrom,lookupCheck,ih]
    congr 1
    cases x <;> simp only [acceptInstr,lookupInstr,Lookup.at_table]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
