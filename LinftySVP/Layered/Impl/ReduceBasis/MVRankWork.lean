import LinftySVP.Layered.Impl.ReduceBasis.MVRankLoop
import LinftySVP.Layered.Impl.ReduceBasis.MVPickFold
import LinftySVP.Layered.Impl.ReduceBasis.MVSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words facts)
set_option maxRecDepth 10000

def endRegs := startRegs∪stepRegs∪{198,199}
def bodyWrites (p m d : ℕ) := endRegs∪inWindow p m d

theorem no_calls {m d} (B : Mat m d) : (C5.rankFacets d B).calls=[] := by
  induction d with
  | zero => rfl
  | succ r ih =>
    simp [C5.rankFacets,Bind.bind,ih,Layer.reps_model,Filter.filter_model]

theorem seeded {m d} (p : ℕ) (hp : 257<p) (B : Mat m d) {v : Memory} (src : Represents (facts (seed p B)) v) :
    BasisAt B p (2*d) v ∧ v arena.val=(savedAt p m d : ℤ) := by
  let s := putAt (putAt ∅ 160 [m,d,2*d]) 164 [p,0,0,0,savedAt p m d]
  have reg {i z} (lo : i<257) (known : s[i]?=some z) : v i=z := src i z ((Plane.put_before _ _ _ (by omega : i<p)).trans known)
  have word (i : Fin m) (j : Fin d) (b : Fin 2) (z : ℤ) (known : (qs (B i j))[b.val]?=some z) :
      v (p+i.val*(2*d)+2*j.val+b.val)=z := by
    let a := i.val*(d*2)+(j.val*2+b.val)
    obtain ⟨inside,equal⟩ := List.getElem?_eq_some_iff.mp ((Plane.basis_word B i j b).trans known)
    rw [show p+i.val*(2*d)+2*j.val+b.val=p+a from by dsimp [a]; ring]
    exact src _ _ (by
      change (putAt s p (basisData B))[p+a]?=some z
      simpa only [equal] using Plane.put_inside s p (basisData B) inside)
  exact ⟨⟨reg (by decide) (by rfl),reg (by decide) (by rfl),reg (by decide) (by rfl),reg (by decide) (by rfl),hp,
    fun i j => ⟨word i j 0 _ rfl,word i j 1 _ rfl⟩⟩,reg (by decide) (by rfl)⟩

theorem body_path (filter : Filter.BodyCorrect) {m d p v} (B : Mat m d) (mat : BasisAt B p (2*d) v) (lit : Literals v)
    (area : v arena.val=(savedAt p m d : ℤ)) (ops pk : ℕ) (cash : Ledger v ops pk) :
    let R := C5.rankFacets d B
    ∃ u, Physical body v u ∧ SameOutside (bodyWrites p m d) v u ∧
      u Enum.output.val=(savedAt p m d : ℤ) ∧ u Enum.length.val=(R.out.length : ℤ) ∧ Packed u (savedAt p m d) R.out ∧
      Ledger u (ops+R.localOps) (max pk R.peak) ∧ BasisAt B p (2*d) u ∧ Literals u ∧
      u facets.val=(savedAt p m d : ℤ) ∧ u count.val=(R.out.length : ℤ) := by
  intro result
  obtain ⟨a,setup,va,frame,paid⟩ := initial_path B v mat lit area ops pk cash
  obtain ⟨b,loop,ab,last,bill⟩ := loop_path filter 0 (Nat.zero_le _) a frame ops pk paid
  let os : Ops := [mov Enum.output facets,mov Enum.length count]
  let u := evalBlock os b
  let T : Finset ℕ := {198,199}
  obtain ⟨out, bu⟩ := Physical.blockFrame os b T
  have fr : SameOutside (bodyWrites p m d) v u :=
    ((va.mono ((show startRegs⊆endRegs by decide).trans Finset.subset_union_left)).trans
      (ab.mono (Finset.union_subset_union (by decide : stepRegs⊆endRegs) (by rfl)))).trans (bu.mono ((show T⊆endRegs by decide).trans Finset.subset_union_left))
  have basisB : BasisAt B p (2*d) b := ⟨last.rows,last.rank,last.basis,last.stride,last.raw.high,last.raw.cells⟩
  have base : b 166=(savedAt p m d : ℤ) := last.facets
  have len : b 167=(result.out.length : ℤ) := last.count
  have zeroB : b 44=0 := last.lit.1
  have values : u Enum.output.val=(savedAt p m d : ℤ) ∧ u Enum.length.val=(result.out.length : ℤ) := by
    simp [u,os,mov,zero,Enum.output,Enum.length,facets,count,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,len,zeroB]
  have full := Physical.append (xs := startParts) (ys := [.whilePos remaining next,block os]) setup (loop.seq (out.seq (Physical.skip _)))
  refine ⟨u,full,fr,values.1,values.2,last.packed.keep bu ?_,bill.keep bu (by decide) (by decide),basisB.keepBank bu (by decide) (by decide),
    local_literals (bu.mono (by decide : T⊆locals 200)) last.lit,(bu _ (by decide)).trans base,(bu _ (by decide)).trans len⟩
  intro i hit; have lo := (Finset.mem_Ico.mp hit).1; dsimp [savedAt] at lo; have := mat.above; simp [T]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
