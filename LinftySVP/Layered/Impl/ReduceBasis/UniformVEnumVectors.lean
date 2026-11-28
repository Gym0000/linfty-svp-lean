import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumPrefix
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorUpdate

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore

private theorem readPrefix {d} (out src : R) (dp sp : ℕ) (z : Coeff d) (i : Fin d) (P : Memory → Prop)
    (hi : 257<dp) (sh : 120 ≤ src.val) (safe : ReadableDuring sp dp d)
    (ptr : ∀ a, P a → a src.val=(sp : ℤ)) (vec : ∀ a, P a → CoeffAt a sp z) :
    Fragment (getZ out src 116) (insert out.val (locals 50))
      (fun a => PrefixFrame P (vecTemps ∪ words dp i.val) a ∧ a 116=(i.val : ℤ)) (fun a => a out.val=z i) := by
  let K (a : Memory) := PrefixFrame P (vecTemps ∪ words dp i.val) a ∧ a 116=(i.val : ℤ)
  by_cases ex : ∃ a, P a
  swap; · apply vacuous; rintro a ⟨⟨u,h,_⟩,_⟩; exact ex ⟨u,h⟩
  obtain ⟨u,h⟩ := ex
  have zp := (vec u h).imp id And.left
  refine getZU out src 116 K sp i.val (z i) ?_ (fun _ h => h.2) ?_
  · rintro a ⟨⟨v,h,f⟩,_⟩
    exact (outside_cursor hi f src sh).trans (ptr v h)
  · rcases zp with ⟨rfl,rfl⟩|high
    · exact Or.inl ⟨rfl,rfl⟩
    · refine Or.inr ⟨high,?_⟩
      rintro a ⟨⟨v,h,f⟩,_⟩
      simpa only [ite_eq_right (show sp≠0 by omega)] using source_digit (vec v h) f i (safe i)

inductive Blend | add | subtract
def Blend.code (mode : Blend) (scale : R) : Text := match mode with
  | .add => op (.add 118 118 119)
  | .subtract => block [.mul 119 119 scale,.sub 118 118 119]
def Blend.value (mode : Blend) (x y s : ℤ) : ℤ := match mode with | .add => x+y | .subtract => x-y*s

private theorem blendU (mode : Blend) (scale : R) (x y s : ℤ) :
    Fragment (mode.code scale) {118,119} (fun a => a 118=x ∧ a 119=y ∧ a scale.val=s)
      (fun v => v 118=mode.value x y s) := by
  cases mode with
  | add =>
    apply SlideSwitch.atom (det := by simp [Named.Op.lower])
    · intro a b h g; simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,g.1,h.2.1,g.2.1]
    · intro a h
      simp [Blend.value,Named.Op.lower,bank,Op.eval,h.1,h.2.1]
      exact (SameOutside.refl _ _).update (by simp) _
  | subtract =>
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intro a b h g
      simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,
        h.1,g.1,h.2.1,g.2.1,h.2.2,g.2.2]
    · intro a h
      refine ⟨evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
      simp [Blend.value,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2]

structure VecInput {d} (dst x y scale : R) (dp xp yp : ℕ) (v z : Coeff d) (s : ℤ) (a : Memory) : Prop where
  dest : a dst.val=(dp : ℤ)
  left : a x.val=(xp : ℤ)
  right : a y.val=(yp : ℤ)
  factor : a scale.val=s
  dim : a rank.val=(d : ℤ)
  literals : Literals a
  aVec : CoeffAt a xp v
  bVec : CoeffAt a yp z

private def vectorRow (mode : Blend) (dst x y scale : R) :=
  seqs [getZ 118 x 116,getZ 119 y 116,mode.code scale,setZ dst 116 118]

private theorem blendRow {d} (mode : Blend) (dst x y sc : R) (dp xp yp : ℕ) (v z : Coeff d) (s : ℤ) (i : Fin d)
    (hi : 257<dp) (dh : 120≤dst.val) (xh : 120≤x.val) (yh : 120≤y.val) (sh : 120 ≤ sc.val)
    (sx : ReadableDuring xp dp d) (sy : ReadableDuring yp dp d) :
    let P := VecInput dst x y sc dp xp yp v z s
    Fragment (vectorRow mode dst x y sc) (insert (dp+i.val) vecBodyTemps)
      (fun a => PrefixFrame P (vecTemps ∪ words dp i.val) a ∧ a 116=(i.val : ℤ)) (fun _ => True) := by
  intro P
  apply Path.certify
  intro a h
  have advance {a b : Memory} (init : PrefixFrame P (vecTemps ∪ words dp i.val) a)
      {E : Finset ℕ} (low : E⊆vecTemps) (fr : SameOutside E a b) : PrefixFrame P (vecTemps ∪ words dp i.val) b := by
    obtain ⟨u,p,old⟩ := init
    exact ⟨u,p,old.trans (fr.mono (low.trans Finset.subset_union_left))⟩
  obtain ⟨b,rx,ab,av⟩ := Path.run (readPrefix 118 x dp xp v i P hi xh sx (fun _ h => h.left) (fun _ h => h.aVec)) a h
  have hb j := advance (h j).1 (by decide) (ab j)
  obtain ⟨c,ry,bc,bv⟩ := Path.run (readPrefix 119 y dp yp z i P hi yh sy (fun _ h => h.right) (fun _ h => h.bVec)) b
    (fun j => ⟨hb j,(ab j 116 (by decide)).trans (h j).2⟩)
  have hc j := advance (hb j) (by decide) (bc j)
  have fac j : c j sc.val=s := by
    obtain ⟨u,h,f⟩ := hc j
    exact (outside_cursor hi f sc sh).trans h.factor
  obtain ⟨e,op',ce,val⟩ := Path.run (blendU mode sc (v i) (z i) s) c
    (fun j => ⟨(bc j 118 (by decide)).trans (av j),bv j,fac j⟩)
  have he j := advance (hc j) (by decide) (ce j)
  let E := insert (dp+i.val) vecBodyTemps
  have addr j : e j dst.val=(dp : ℤ) := by
    obtain ⟨u,h,f⟩ := he j
    exact (outside_cursor hi f dst dh).trans h.dest
  have ae j : SameOutside vecBodyTemps (a j) (e j) :=
    (((ab j).mono (by decide : _⊆vecBodyTemps)).trans ((bc j).mono (by decide))).trans ((ce j).mono (by decide))
  let K (a : Memory) := a dst.val=(dp : ℤ) ∧ a 116=(i.val : ℤ) ∧ a 118=mode.value (v i) (z i) s
  obtain ⟨u,write,eu,_⟩ := Path.run (UniformPreparedVector.setZU dst 116 118 K dp i.val _ hi
    (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2) (by decide)) e
    (fun j => ⟨addr j,(ae j 116 (by decide)).trans (h j).2,val j⟩)
  have sub : ({48,dp+i.val} : Finset ℕ) ⊆ E := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact Finset.mem_insert_of_mem (by decide : 48∈vecBodyTemps)
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hk))
  exact ⟨_,rx.seq (ry.seq (op'.seq (write.seq (Path.skip _)))),
    fun j => ((ae j).mono (Finset.subset_insert ..)).trans ((eu j).mono sub),fun _ => trivial⟩

theorem addZU {d} (dst x y : R) (dp xp yp : ℕ) (v z : Coeff d) (hi : 257<dp)
    (dh : 120≤dst.val) (xh : 120≤x.val) (yh : 120≤y.val) (sx : ReadableDuring xp dp d) (sy : ReadableDuring yp dp d) :
    Fragment (addZ dst x y) (vecTemps ∪ words dp d) (VecInput dst x y rank dp xp yp v z (d : ℤ))
      (fun a => CoeffAt a dp (v+z)) :=
  vectorWriter dp hi (vectorRow .add dst x y rank) _ _ (fun _ h => ⟨h.dim,h.literals⟩)
    (fun j => blendRow .add dst x y rank dp xp yp v z d j hi dh xh yh (by decide) sx sy)
    (fun a h => addZ_path dst x y dp xp yp v z a hi dh xh yh h.dest h.left h.right h.dim h.literals h.aVec h.bVec sx sy)

theorem subScaledU {d} (dst y sc : R) (dp yp : ℕ) (v z : Coeff d) (s : ℤ) (hi : 257<dp)
    (dh : 120≤dst.val) (yh : 120≤y.val) (sh : 120 ≤ sc.val) (sy : ReadableDuring yp dp d) :
    Fragment (subScaled dst y sc) (vecTemps ∪ words dp d) (VecInput dst dst y sc dp dp yp v z s)
      (fun a => CoeffAt a dp (v-s•z)) :=
  vectorWriter dp hi (vectorRow .subtract dst dst y sc) _ _ (fun _ h => ⟨h.dim,h.literals⟩)
    (fun j => blendRow .subtract dst dst y sc dp dp yp v z s j hi dh dh yh sh (ReadableDuring.self dp d) sy)
    (fun a h => subScaled_path dst y sc dp yp v z s a hi dh yh sh h.dest h.right h.factor h.dim h.literals h.aVec h.bVec sy)

theorem fillZeroU (dst : R) (p d : ℕ) (hi : 257<p) (dh : 120≤dst.val) :
    Fragment (fillZero dst) (vecTemps ∪ words p d) (fun a => a dst.val=(p : ℤ) ∧ a rank.val=(d : ℤ) ∧ Literals a)
      (fun v => CoeffAt v p (0 : Coeff d)) := by
  let P (a : Memory) := a dst.val=(p : ℤ) ∧ a rank.val=(d : ℤ) ∧ Literals a
  apply vectorWriter p hi _ P _ (fun _ h => h.2) ?_ (fun a h => fillZero_path dst p a hi dh h.1 h.2.1 h.2.2)
  intro j
  let Z (a : Memory) := PrefixFrame P (vecTemps ∪ words p j.val) a ∧ a 116=(j.val : ℤ)
  have write := UniformPreparedVector.setZU dst 116 zero Z p j.val 0 hi
    (by rintro a ⟨⟨b,h,fr⟩,_⟩; exact (outside_cursor hi fr dst dh).trans h.1) (fun _ h => h.2)
    (by rintro a ⟨⟨b,h,fr⟩,_⟩; exact (vector_literals hi fr h.2.2).1) (by decide)
  apply SlideCount.retain write ?_ (fun _ _ _ _ _ => trivial)
  intro i h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Finset.mem_insert_of_mem (by decide : 48∈vecBodyTemps)
  · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
