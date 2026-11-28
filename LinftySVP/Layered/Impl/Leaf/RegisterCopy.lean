import LinftySVP.Layered.Impl.Leaf.Control

/-! Copies between disjoint register lists for the sampler's live values. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.RegisterCopy

open Algorithm Structured Kit

abbrev Move := Fin 256 × Fin 256
abbrev zero : Fin 256 := 191

def copies : List Move → Ops
  | [] => []
  | (d,s) :: xs => .add d s zero :: copies xs

def code (moves : List Move) : Text :=
  .seq (.atom (.const zero 0)) (block (copies moves))

def destinations (moves : List Move) : Finset ℕ :=
  (moves.map fun p => p.1.val).toFinset
def writes (moves : List Move) : Finset ℕ := insert zero.val (destinations moves)

structure Valid (moves : List Move) : Prop where
  separate : ∀ p ∈ moves, p.2.val ∉ writes moves
  targets : (moves.map Prod.fst).Nodup
  keepZero : zero.val ∉ destinations moves

private abbrev addr (r : Fin 256) := r.val
private theorem bankAddr (r : Fin 256) : bank.address 0 r = addr r := Nat.zero_add _

private theorem copy_path {w : Window} {m : Memory}
    (moves : List Move) (ok : Valid moves) (room : ctl < w.hi) (z : m zero.val = 0)
    (width : ∀ p ∈ moves, bits (m p.2.val) ≤ (w.env 0).width) :
    ∃ u, Steps w (block (copies moves)) m u moves.length ∧ SameOutside (destinations moves) m u ∧
      ∀ p ∈ moves, u p.1.val = m p.2.val := by
  induction moves generalizing m with
  | nil => exact ⟨m,Steps.skip _ _,SameOutside.refl _ _,by simp⟩
  | cons p xs ih =>
    obtain ⟨d,s⟩ := p
    let v := m.update d.val (m s.val)
    have smaller : destinations xs ⊆ destinations ((d,s)::xs) := by
      intro i hi
      simp only [destinations,List.map_cons,List.toFinset_cons,Finset.mem_insert] at *
      exact Or.inr hi
    have shrunk : writes xs ⊆ writes ((d,s)::xs) := Finset.insert_subset_insert _ smaller
    have this : d.val ∈ destinations ((d,s)::xs) := by simp [destinations]
    have dz : zero.val ≠ d.val := fun h => ok.keepZero (h.symm ▸ this)
    have tail : Valid xs := ⟨fun p hp e => ok.separate p (by simp [hp]) (shrunk e),
      (List.nodup_cons.mp ok.targets).2,fun h => ok.keepZero (smaller h)⟩
    change 191 ≠ d.val at dz
    change m 191 = 0 at z
    have frame : SameOutside (destinations ((d,s)::xs)) m v :=
      (SameOutside.refl _ _).update this _
    have stable (p : Move) (hp : p ∈ (d,s)::xs) : v p.2.val = m p.2.val :=
      frame _ (fun h => ok.separate p hp (Finset.mem_insert_of_mem h))
    have wx := width (d,s) (by simp)
    change bits (m s.val) ≤ _ at wx
    have safe : safeOp w m ((Named.Op.add d s zero).lower bank 0) := by
      have p : d.val < w.hi := d.isLt.trans room
      have q : s.val < w.hi := s.isLt.trans room
      have t : 191 < w.hi := zero.isLt.trans room
      simp [safeOp,Named.Op.lower,bankAddr,Op.instruction,operands,memoryAddresses,z,p,q,t,wx,
        show bits (0:ℤ) = 0 from rfl]
    have head : Steps w (.atom (.add d s zero)) m v 1 := by
      simpa [v,Named.Op.lower,bankAddr,Op.eval,z] using Steps.atom (.add d s zero) (by
        intro d e; cases e) safe
    obtain ⟨u,rest,keep,out⟩ := ih tail (by
      simpa [v,Finsupp.update_apply,dz] using z) (fun p hp => stable p (by simp [hp]) ▸ width p (by simp [hp]))
    have no : d.val ∉ destinations xs := by
      intro h
      obtain ⟨p,hp,ep⟩ := (List.mem_map.mp (List.mem_toFinset.mp h))
      exact (List.nodup_cons.mp ok.targets).1 (List.mem_map.mpr ⟨p,hp,(Fin.ext ep)⟩)
    refine ⟨u,?_,frame.trans (keep.mono smaller),?_⟩
    · simpa only [copies,block,List.length_cons,Nat.succ_eq_add_one,Nat.add_comm] using head.seq rest
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (keep _ no).trans (by simp [v])
      · exact (out p hp).trans (stable _ (by simp [hp]))

theorem path {w : Window} {m : Memory} (ms : List Move) (ok : Valid ms) (room : ctl < w.hi)
    (wide : ∀ p ∈ ms, bits (m p.2.val) ≤ (w.env 0).width) :
    ∃ u, Steps w (code ms) m u (1+ms.length) ∧ SameOutside (writes ms) m u ∧
      ∀ p ∈ ms, u p.1.val = m p.2.val := by
  let v := m.update zero.val 0
  have low : 191 < w.hi := zero.isLt.trans room
  have init : Steps w (.atom (.const zero 0)) m v 1 := by
    simpa [v,Named.Op.lower,bankAddr,Op.eval] using
      (Steps.atom (w := w) (m := m) (.const zero 0) (by intro d h; cases h)
        (by simp [safeOp,Named.Op.lower,bankAddr,Op.instruction,operands,memoryAddresses,low,
          show bits (0:ℤ) = 0 from rfl]))
  have frame : SameOutside (writes ms) m v := (SameOutside.refl _ _).update (by simp [writes]) 0
  obtain ⟨u,step,seen,all⟩ := copy_path ms ok room (by simp [v]) (fun p hp =>
    (frame _ (ok.separate p hp)) ▸ wide p hp)
  exact ⟨u,init.seq step,frame.trans (seen.mono (Finset.subset_insert ..)),fun p hp =>
    (all p hp).trans (frame _ (ok.separate p hp))⟩

end LinftySVP.Layered.Main.Impl.Leaf.RegisterCopy
