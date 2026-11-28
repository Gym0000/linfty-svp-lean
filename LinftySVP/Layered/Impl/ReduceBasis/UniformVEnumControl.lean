import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumScalar
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumArithmetic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel MV SlideSteps

def Regs : List (ℕ × ℤ) → Memory → Prop
  | [],_ => True
  | (r,z)::xs,m => m r=z ∧ Regs xs m

theorem scalarPath {ι : Type*} (t : Text) (xs : List (ℕ × ℤ)) (a : ι → Memory)
    (ok : (Scalar.check t (xs.map Prod.fst).toFinset).isSome=true)
    (data : ∀ j, Regs xs (a j)) : ∃ b, Path t a b := by
  have same (ys : List (ℕ × ℤ)) (h : ∀ j, Regs ys (a j)) : Scalar.common (ys.map Prod.fst).toFinset a := by
    induction ys with
    | nil => simp [Scalar.common]
    | cons v vs ih =>
      obtain ⟨r,z⟩ := v
      intro p hp j l
      simp only [List.map_cons,List.toFinset_cons,Finset.mem_insert] at hp
      rcases hp with rfl|hp
      · exact (h j).1.trans (h l).1.symm
      · exact ih (fun i => (h i).2) p hp j l
  obtain ⟨T,e⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨b,path,_⟩ := Scalar.run t e a (same xs data)
  exact ⟨b,path⟩

theorem Path.yes {ι : Type*} {r : R} {t s : Text} {a b : ι → Memory} {z : ℤ}
    (eq : ∀ j, a j r.val=z) (pos : 0<z) (f : Path t a b) : Path (.ifPos r t s) a b := by
  obtain ⟨B,run⟩ := f
  refine ⟨(Physical.control 1 z).join B,fun w fit j => ?_⟩
  obtain ⟨h,hb⟩ := Budget.fits_join.mp fit
  obtain ⟨k,st,hk⟩ := run w hb j
  exact ⟨_,Steps.ifTrue (eq j ▸ pos) h.1 (eq j ▸ h.2) st,Nat.add_le_add_left hk 1⟩

theorem Path.no {ι : Type*} {r : R} {t s : Text} {a b : ι → Memory} {z : ℤ}
    (eq : ∀ j, a j r.val=z) (off : ¬0<z) (f : Path s a b) : Path (.ifPos r t s) a (fun j => (b j).update ctl 1) := by
  obtain ⟨B,run⟩ := f
  refine ⟨(Physical.control 3 z).join B,fun w fit j => ?_⟩
  obtain ⟨h,hb⟩ := Budget.fits_join.mp fit
  obtain ⟨k,st,hk⟩ := run w hb j
  exact ⟨_,Steps.ifFalse (eq j ▸ off) h.1 (eq j ▸ h.2) st,by change 1+k+2≤3+B.steps; omega⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
