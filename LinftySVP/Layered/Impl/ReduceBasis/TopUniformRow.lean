import LinftySVP.Layered.Impl.ReduceBasis.TopRoundRun
import LinftySVP.Layered.Impl.ReduceBasis.TopConcrete

noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Compose Assembly
open SlideMemory (reg field basis)

private theorem columnReady {w : Window} {n} {A : RationalBasis n} {u : Memory} (j : Fin n)
    (h : RoundState w A j.val u) :
    SlideMemory.Known (columnInputs (columnLayout w n (n-j.val) (Nat.sub_le ..)) j.val (C5.rounds A j.val).out) u := by
  simp only [columnInputs,columnLayout,SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,
    SlideMemory.scalar_holds,SlideMemory.basis_holds]
  have stored (i v : ℕ) (mem : (i,v)∈rootFields w n j.val) : u (frameBase w n+i)=(v : ℤ) := h.fields (i,v) mem
  refine ⟨h.frame,h.header.brkReg,h.header.brk,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,SlideWire.fromPairs _ _ _ h.basis⟩
  all_goals apply stored <;> simp [rootFields,SlideCalls.rows,SlideCalls.rank,SlideCalls.B,SlideCalls.origin,SlideCalls.cursor,
    SlideCalls.zeroSlot,SlideCalls.oneSlot,projection,queryRecord,coeff,embedded,product]

private theorem columnPost {w : Window} {n} {A : RationalBasis n} {u v : Memory} (j : Fin n)
    (h : RoundState w A j.val u) (hi : ℕ)
    (fr : SameOutside (columnArea (columnLayout w n (n-j.val) (Nat.sub_le ..)) hi) u v)
    (out : SlideMemory.Known (columnOutputs (columnLayout w n (n-j.val) (Nat.sub_le ..)) j (C5.rounds A j.val).out) v) :
    RoundState w A (j.val+1) v := by
  let fp := frameBase w n
  have cap : w.ptr+2+2*(n*n)=fp := packetEnd w n
  have high := w.above
  have before (i : ℕ) (lo : i<3 ∨ 256 < i) (small : i<w.ptr+2) : v i=u i := by
    apply fr
    simp only [columnArea,columnLayout,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,
      projectBase,SlideCalls.frameWords]
    change w.ptr+2+2*(n*n)=frameBase w n at cap
    omega
  have parked (s : ℕ) (live : s∈([0,1,2,11,19,20,22,23,24,40,41] : List ℕ)) : v (fp+s)=u (fp+s) := by
    apply fr
    simp only [columnArea,columnLayout,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,
      projectBase,SlideCalls.frameWords]
    change w.ptr+2+2*(n*n)=frameBase w n at cap
    dsimp only [fp]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  simp only [columnOutputs,columnLayout,SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,
    SlideMemory.scalar_holds,SlideMemory.basis_holds] at out
  obtain ⟨ptr,advance,guard,ret⟩ := out
  refine ⟨⟨(before _ (by decide) (by omega)).trans h.header.base,(before _ (by decide) (by omega)).trans h.header.brkReg,
    (before _ (by decide) (by omega)).trans h.header.top,(before _ (by decide) (by omega)).trans h.header.brk,
    h.header.room,(before _ (by omega) (by omega)).trans h.header.head,(before _ (by omega) (by omega)).trans h.header.dim⟩,
    ?_,ptr,?_,guard⟩
  · rw [(rounds_next A j).1]
    exact SlideWire.toPairs _ _ _ ret
  · have fixed (s x : ℕ) (live : s∈([0,1,2,11,19,20,22,23,24,40,41] : List ℕ)) (mem : (s,x)∈rootFields w n j.val) :
        v (fp+s)=(x : ℤ) := (parked s live).trans (h.fields (s,x) mem)
    intro f mem
    simp only [rootFields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | exact advance
      | (apply fixed <;> first | decide | simp [rootFields])
    all_goals simp [SlideCalls.rows,SlideCalls.rank,SlideCalls.B,SlideCalls.cursor]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
