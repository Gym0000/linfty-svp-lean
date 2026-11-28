import LinftySVP.Layered.Enumeration.Impl.Dispatch.LargeHead
import LinftySVP.Layered.Enumeration.Impl.Amplify.CopyChild
import LinftySVP.Layered.Enumeration.Impl.Amplify.PrepareRound

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf
open Main.Impl.Calls (owned_keep)

private theorem joined {m : Memory} {b : ℕ} {xs ys : List ℤ}
    (l : Copy.Stored m b xs) (r : Copy.Stored m (b+xs.length) ys) :
    Copy.Stored m b (xs++ys) := by
  intro i hi
  by_cases h : i < xs.length
  · simpa [List.getElem_append_left h] using l i h
  · have hr : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    have e : b+xs.length+(i-xs.length) = b+i := by omega
    rw [List.getElem_append_right (by omega),← e]
    exact r _ hr

theorem prepare_large (p : Prices) (a : Input) {F : HProp} {m : Memory}
    (h : SeededState p a (rootWindow a) F m) :
    let w := rootWindow a
    let c := seedChild a
    let J := journalRep p a (.seed a)
    let xs := seeded a ++ p.handle a
    ∃ u, Steps (p.window a) prepareLarge m u (8*xs.length+21) ∧
      holds (staged w c ((localPre c a (treeDepth a.n+26) xs ∗ J) ∗
        Image.callFrame w c (seeded a) (p.handle a)) ∗ F) u := by
  let w := rootWindow a
  let c := seedChild a
  let W := p.window a
  let xs := seeded a ++ p.handle a
  let g := w.ptr+(seeded a).length+1
  have split : c.ptr = g+6+1 := rfl
  have backEq : c.ptr-1 = g+6 := by omega
  have cb : c.ptr = w.ptr+(seeded a).length+8 := by
    change c.ptr = _
    dsimp only [g] at split
    omega
  have wb : (rootWindow a).ptr = w.ptr := rfl
  have xc : xs.length = (seeded a).length+6 := by simp [xs,Amplify.handle_length]
  have high : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have wLow := w.above
  have size := root_large_room p a
  have fit : c.ptr+xs.length+1 ≤ c.hi := size.1.trans' (Nat.le_add_right ..)
  have fit' : c.ptr+xs.length+1 ≤ w.hi := fit
  have pkh : holds (packet w (seeded a)) m :=
    holds_mono (fun _ (h : ready a w _) => h.2) (holds_left (holds_left h.1))
  let pk := packetData pkh
  obtain ⟨safe,fh,args,cur,link⟩ := large_head (p := p) pk
  let t := evalBlock prepareLargeHead m
  have gBefore (i : ℕ) (hi : 257 < i) (hb : i < c.ptr-1) :
      t i = m i :=
    fh i (by change i ∉ Amplify.callerWrites (c.ptr-1) c.ptr; simp only [Amplify.callerWrites,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega)
  have parent : Copy.Stored t w.ptr (((seeded a).length : ℤ)::seeded a) := by
    apply Amplify.stored_keep fh (Amplify.stored_cons pk.head pk.word)
    intro i hi
    simp only [Amplify.callerWrites,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,List.length_cons] at *
    have d : (seedChild a).ptr = g+6+1 := split
    omega
  have spill : Copy.Stored t g (p.handle a) := by
    intro i hi
    have bound : i < 6 := by simpa only [Amplify.handle_length] using hi
    exact (gBefore _ (by dsimp [g]; omega) (by omega)).trans (h.2 i hi)
  have data : Copy.Stored t (w.ptr+1) xs := joined (Amplify.stored_tail parent)
    (by simpa only [g,Nat.add_assoc,Nat.add_comm 1 (seeded a).length] using spill)
  have apart : w.ptr+1+xs.length ≤ c.ptr+1 := by omega
  obtain ⟨u,path,fc,b,cp,z,ch,behind⟩ := Amplify.copy_child (w := w) (c := c) (xs := xs)
    high rfl (by omega) fit (by omega) (by omega) apart cur args data (Amplify.packet_width p a)
  have initial := h.1
  rw [sep_assoc] at initial
  have frame : Amplify.callerWrites (c.ptr-1) c.ptr ⊆ footprint w :=
    Amplify.parked_writes (by omega : w.ptr ≤ c.ptr-1) (by omega : c.ptr ≤ w.hi)
  have ho := owned_keep (Amplify.owns_local initial) ((fh.mono frame).trans fc)
  rw [← sep_assoc] at ho
  have back : u (c.ptr-1) = w.ptr := (behind (c.ptr-1) (by omega) (by omega)).trans link
  have par : Copy.Stored u w.ptr (((seeded a).length : ℤ)::seeded a) := by
    intro i hi
    have len : i < (seeded a).length+1 := hi
    exact (behind (w.ptr+i) (by omega) (by omega)).trans (parent i hi)
  have rest : Copy.Stored u g (p.handle a) := by
    intro i hi
    have il : i < 6 := hi
    exact (behind (g+i) (by dsimp [g]; omega) (by omega)).trans (spill i hi)
  refine ⟨u,?_,Amplify.stage_owned ho b cp z par rest back ch size⟩
  rw [show 8*xs.length+21 = 13+(8*xs.length+8) by omega]
  exact (Steps.block _ safe).seq path

end LinftySVP.Layered.Enumeration.Impl.Dispatch
