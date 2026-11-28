import LinftySVP.Layered.Impl.ReduceBasis.TopHistory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis change)

def childValues {m d} (cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) : ℕ → ℤ
  | 0 => m | 18 => d | 26 => SlidePort.basisBase cp | 27 => SlidePort.changeBase cp m d
  | 28 => SlidePort.coeffBase cp m d | 29 => SlidePort.outputBase cp m d | 30 => SlidePort.descBase cp m d
  | 31 => SlidePort.dataBase cp a e | 32 => SlidePort.scratchBase cp a e | 34 => a.k | _ => 0

private def defaults {m d} (a : SlidePort.Args m d) : Prop :=
  a.start=0 ∧ a.len=0 ∧ a.dual=false ∧ a.fuel=0

private theorem matching {m d} (cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (args : defaults a) :
    Marshal.Matches cp a e (childValues cp a e) := by
  intro f hf; rcases args with ⟨start,len,dual,fuel⟩
  simp only [frameFields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [SlidePort.fields,SlidePort.header,SlidePort.cursors,childValues,start,len,dual,fuel,
      SlideCalls.rows,suffixRank,childBasis,childChange,childCoeff,blockLen,SlideCalls.zeroSlot,
      childOut,childScratch,childDesc,childData]

def childInputs {m d} (fp cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) :=
  [reg 3 fp,reg 1 257,reg 257 fp,field fp 11 cp,field fp 0 m,field fp 18 d,
   field fp 34 a.k,field fp 40 0] ++ layoutOutputs fp (portAddrs cp a e) a.basis

private theorem asCaller {m d} (fp cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (u : Memory)
    (h : SlideMemory.Known (childInputs fp cp a e) u)
    (z : e=.install → ∀ i,u (SlidePort.coeffBase cp m d+i.val)=a.coeff i) :
    Marshal.Caller fp cp a e (childValues cp a e) u := by
  simp only [childInputs,layoutOutputs,portAddrs,List.cons_append,List.nil_append,SlideMemory.known_cons,
    SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds,SlideMemory.basis_holds] at h
  obtain ⟨ptr,one,root,cursor,rows,rank,k,zero,bp,up,zp,op,dp,dt,cp',plane⟩ := h
  refine ⟨⟨ptr,cursor,?_⟩,⟨SlideWire.toPairs _ _ _ plane,z⟩,one,root⟩
  intro f hf
  simp only [frameFields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact rows | exact rank | exact bp | exact up | exact zp | exact k | exact zero
    | exact op | exact cp' | exact dp | exact dt

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
