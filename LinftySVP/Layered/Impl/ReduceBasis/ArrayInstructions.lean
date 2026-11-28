import LinftySVP.Layered.Impl.ReduceBasis.ArrayKernel

/-! Symbolic execution of the short addressing blocks. An input word must
have been supplied or written before it can contribute to an instruction.
The resource summary records just the addresses and operands actually used. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

abbrev Reg := Fin 256
def word (s : Store) (i : ℕ) := (s i).getD 0

structure Access where
  reads : List ℕ
  addresses : List ℕ
  operands : List ℤ
  dst : ℕ
  value : ℤ

def access (s : Store) : Named.Op Reg → Access
  | .const d z => ⟨[],[d],[z],d,z⟩
  | .add d a b => bin d a b (·+·)
  | .sub d a b => bin d a b (·-·)
  | .mul d a b => bin d a b (·*·)
  | .ediv d a b => bin d a b (·/·)
  | .emod d a b => bin d a b (·%·)
  | .load d p =>
    let i := (word s p).toNat
    ⟨[p,i],[d,p,i],[word s p,word s i],d,word s i⟩
  | .store p a =>
    let i := (word s p).toNat
    ⟨[p,a],[p,a,i],[word s p,word s a],i,word s a⟩
  | .fairBit d => ⟨[],[d],[],d,0⟩
where bin (d a b : Reg) (f : ℤ → ℤ → ℤ) : Access :=
        ⟨[a,b],[d,a,b],[word s a,word s b],d,f (word s a) (word s b)⟩

def Access.ready (a : Access) (s : Store) := ∀ i ∈ a.reads, s i = some (word s i)

def Access.budget (a : Access) : Budget :=
  ⟨1,1+a.addresses.foldr max 0,(a.operands.map bits).foldr max 0⟩

private theorem mem_fold {i : ℕ} {xs : List ℕ} (h : i ∈ xs) : i ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hi
    · exact le_max_left .. 
    · exact (ih hi).trans (le_max_right ..)

private theorem access_correct {s : Store} {m : Memory} (op : Named.Op Reg)
    (rep : Represents s m) (ok : (access s op).ready s) :
    let a := access s op
    memoryAddresses m (op.lower bank 0).instruction = a.addresses ∧
      operands m (op.lower bank 0).instruction = a.operands ∧
      (op.lower bank 0).eval m false = m.update a.dst a.value := by
  have read (i : ℕ) (hi : i∈(access s op).reads) := rep i _ (ok i hi)
  cases op <;> try rfl
  all_goals simp only [access,access.bin,List.mem_cons,List.not_mem_nil,or_false] at read
  all_goals first | solve | simp [Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,access] | simp [Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,access,access.bin,
      read _ (Or.inl rfl),read _ (Or.inr rfl)]

def after (s : Store) (op : Named.Op Reg) := Put s (access s op).dst (access s op).value

def atom (s : Store) (op : Named.Op Reg) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (ok : (access s op).ready s) : Path (.atom op) s (after s op) where
  budget := (access s op).budget
  changes := {(access s op).dst}
  run w m hw h := by
    let a := access s op
    obtain ⟨addr,ops,upd⟩ := access_correct op h ok
    have safe : safeOp w m (op.lower bank 0) := by
      obtain ⟨cap,wide⟩ := hw
      refine ⟨?_,?_⟩
      · intro i hi; rw [addr] at hi
        exact (Nat.lt_of_lt_of_le (by have := mem_fold hi; change i < 1+_; omega) cap)
      · intro z hz; rw [ops] at hz
        exact (mem_fold (List.mem_map.mpr ⟨z,hz,rfl⟩)).trans wide
    refine ⟨_,1,Steps.atom op det safe,le_rfl,?_,?_⟩
    · rw [upd]; exact (SameOutside.update_singleton m (access s op).dst (access s op).value).mono Finset.subset_union_right
    · rw [upd]; exact put_rep h

def finish (s : Store) : Store := fun i => if i ∈ temps then none else s i

theorem finish_public (s : Store) : PublicStore (finish s) := by
  intro i hi; simp [finish,hi]

def outBlock : Ops → Store → Store
  | [], s => s
  | o::os, s => outBlock os (after s o)

def Ready : Ops → Store → Prop
  | [], _ => True
  | o::os, s => (∀ d, o.lower bank 0 ≠ .fairBit d) ∧ (access s o).ready s ∧ Ready os (after s o)

def blockPath : (ops : Ops) → (s : Store) → Ready ops s → Path (block ops) s (outBlock ops s)
  | [], s, _ => Path.skip s
  | o::os, s, h => (atom s o h.1 h.2.1).seq (blockPath os _ h.2.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
