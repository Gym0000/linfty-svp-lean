import LinftySVP.Layered.Impl.Build.PushStart
import LinftySVP.Layered.Impl.Build.ActivePage

/-! The arithmetic workspace is in the returned child window. Among the three
offset arrays in the parent page, the kernel may only write the right offset. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Merge.Words
open private stored_parts from LinftySVP.Layered.Impl.Build.StartFrame

def rightWrites (x : Ctx) (i : ℕ) :=
  Finset.Ico 3 149 ∪ Finset.Ico 185 203 ∪ {256} ∪ Finset.Ico (x.rightOffset i) (x.marker i) ∪
    Finset.Ico x.child.ptr x.w.hi

/-- The remaining arithmetic contract, local to C9. Its inputs are the actual
immutable packet, parent offset, and sampled offset after the copy. -/
def RightKernel (x : Ctx) : Prop := ∀ (σ : Node x.a.n) (v : Vec x.a.n) (m : Memory),
  σ.Good x → σ.top = .fresh → Except.ok v ∈ (shift x.a.S x.d).value.support →
  Reloaded x σ.ctx.length σ.level m → m 0 = x.w.ptr → Stored m (x.w.ptr+1) x.payload →
  Stored m (x.current σ.ctx.length) (wordsV σ.c) → Stored m (x.leftOffset σ.ctx.length) (wordsV v) →
  ∃ z j, Steps x.w Controller.rightVector m z j ∧ j ≤ 2*unit x ∧
    SameOutside (rightWrites x σ.ctx.length) m z ∧
    Stored z (x.rightOffset σ.ctx.length) (wordsV (reduceCoset x.basis (v-σ.c)))

theorem right_reg {x : Ctx} {i m z} (fr : SameOutside (rightWrites x i) m z) {r : ℕ}
    (lo : 149 ≤ r) (hi : r < 185) : z r = m r := by
  obtain ⟨b,cu,l,rr,ma,wi,ta,ls,room⟩ := page_order x i
  have base := x.base_low
  have a := x.w.above
  have child := x.child.above
  apply fr
  simp only [rightWrites,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]; omega

private theorem heap_keep {m z : Memory} {l r c hi j : ℕ}
    (fr : SameOutside (Finset.Ico 3 149 ∪ Finset.Ico 185 203 ∪ {256} ∪ Finset.Ico l r ∪ Finset.Ico c hi) m z)
    (high : 257 ≤ j) (gap : j < c) (apart : j < l ∨ r ≤ j) : z j = m j :=
  fr j (by simp only [Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]; omega)

theorem right_heap {x : Ctx} {i m z j} (fr : SameOutside (rightWrites x i) m z) (hi : 257 ≤ j)
    (gap : j < x.child.ptr) (apart : j < x.rightOffset i ∨ x.marker i ≤ j) : z j = m j :=
  heap_keep fr hi gap apart

def kernelWrites (x : Ctx) (i : ℕ) :=
  tempBank ∪ Finset.Ico (x.leftOffset i) (x.marker i) ∪ Finset.Ico x.child.ptr x.w.hi

private theorem changed_subset (x : Ctx) (i : ℕ) :
    sampleWrites x i ⊆ kernelWrites x i ∧ rightWrites x i ⊆ kernelWrites x i := by
  obtain ⟨b,cu,l,rr,ma,wi,ta,ls,room⟩ := page_order x i
  constructor <;> intro j hj
  all_goals simp only [sampleWrites,rightWrites,kernelWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,tempBank,
    Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton] at hj ⊢
  all_goals omega

theorem kernel_kept {x : Ctx} {i m z j} (fr : SameOutside (kernelWrites x i) m z)
    (low : x.w.ptr ≤ j) (gap : j < x.child.ptr) (apart : j < x.leftOffset i ∨ x.marker i ≤ j) : z j = m j := by
  have above := x.w.above
  apply fr
  simp only [kernelWrites,tempBank,Finset.mem_union,Finset.mem_Ico]; omega

theorem directory_kernel {x : Ctx} {i m z} (d : Directory x m)
    (fr : SameOutside (kernelWrites x i) m z) (live : i ≤ x.k.val) : Directory x z := by
  obtain ⟨b,cu,l,rr,ma,wi,ta,ls,room⟩ := page_order x i
  have above := x.w.above
  have base := x.base_low
  have gap := x.vector_room live
  have cap := x.child.above
  have reg (r : ℕ) (small : r < 3) := fr r (by
    simp only [kernelWrites,tempBank,Finset.mem_union,Finset.mem_Ico]; omega)
  have hold (j : ℕ) (lo : x.w.ptr ≤ j) (hi : j < x.leftOffset i) := kernel_kept fr lo (by omega) (Or.inl hi)
  have input := d.payload.keep (fun j lo hi => hold j (by omega) (by unfold Ctx.base at b; omega))
  exact ⟨(reg 0 (by decide)).trans d.base,(reg 1 (by decide)).trans d.br,(reg 2 (by decide)).trans d.high,
    (hold _ (by omega) (by omega)).trans d.head,input,(hold _ (by omega) (by omega)).trans d.stride,
    (hold _ (by omega) (by omega)).trans d.child,(hold _ (by omega) (by omega)).trans d.len,
    (hold _ (by omega) (by omega)).trans d.depth,(hold _ (by omega) (by omega)).trans d.dim,
    (kernel_kept fr (by omega) (by omega) (Or.inr (by omega))).trans d.link⟩

structure SplitPage (x : Ctx) (σ : Node x.a.n) (v : Vec x.a.n) (u : Memory) : Prop where
  dir : Directory x u
  parent : Ancestor x σ.ctx.length σ.level ⟨σ.c,v,none⟩ u
  earlier : ∀ j (hj : j < σ.ctx.length), Ancestor x (σ.ctx.length-1-j) (σ.level+1+j) σ.ctx[j] u

theorem split_page {x : Ctx} {σ : Node x.a.n} {m z} (v : Vec x.a.n) (active : ActiveFrame x σ m)
    (fresh : σ.top = .fresh) (fr : SameOutside (kernelWrites x σ.ctx.length) m z)
    (sample : Stored z (x.leftOffset σ.ctx.length) (wordsV v))
    (right : Stored z (x.rightOffset σ.ctx.length) (wordsV (reduceCoset x.basis (v-σ.c)))) :
    SplitPage x σ v z := by
  have dep := active.valid.depth
  have live : σ.ctx.length ≤ x.k.val := by omega
  obtain ⟨b,cu,l,rr,ma,wi,ta,ls,room⟩ := page_order x σ.ctx.length
  have cap := x.vector_room live
  have lo := x.base_low
  have common : Stored m (x.wire σ.ctx.length) x.common := by
    have h := active.request.data
    simp only [siteSource,siteWords,fresh,shiftReq,Request.payload,List.append_assoc] at h
    exact (stored_parts h).2
  have keep (j : ℕ) (l : x.w.ptr ≤ j) (g : j < x.child.ptr) (p : j < x.leftOffset σ.ctx.length ∨ x.marker σ.ctx.length ≤ j) :=
    kernel_kept fr l g p
  refine ⟨directory_kernel active.toFrame.directory fr live,
    ⟨(keep _ (by omega) (by omega) (Or.inl (by omega))).trans active.level,
      (keep _ (by omega) (by omega) (Or.inl (by omega))).trans (active.freshPhase fresh),
      ⟨active.input.low,active.input.before,active.input.data.keep ?_⟩,
      ⟨by omega,by omega,common.keep ?_⟩,⟨by omega,by rw [vector_length]; omega,sample⟩,
      ⟨by omega,by rw [vector_length]; omega,right⟩,by intro xs h; cases h⟩,?_⟩
  · intro j low hi
    change x.current σ.ctx.length ≤ j at low
    change j < x.current σ.ctx.length+(wordsV σ.c).length at hi
    rw [vector_length] at hi
    exact keep j (by omega) (by omega) (Or.inl (by omega))
  · intro j low hi; exact keep j (by omega) (by omega) (Or.inr (by omega))
  · intro j hj
    let a := σ.ctx.length-1-j
    have lt : a+1 ≤ σ.ctx.length := by dsimp [a]; omega
    have old := active.ancestors j hj
    obtain ⟨_,_,_,_,bound⟩ := active.valid.frames j hj
    have next := x.slot_mono lt
    apply old.keepPage (fun xs he => build_length _ _ _ _ _ (bound xs he))
    intro p lp hp
    have sl := x.slot_low a
    change x.slot a+8 ≤ p at lp
    change p < x.slot (a+1) at hp
    exact keep p (by omega) (by omega) (Or.inl (by omega))

end LinftySVP.Layered.Main.Impl.Build
