import LinftySVP.Layered.Impl.Terminal.HeavyScatterRun

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Kit
variable {w : Window} {N C st : ℕ} {xs : List (Fin N)} {a : Stable.Arena w N C st xs.length} {p : Page a}

def leafRegs := leafHeadRegs ∪ insert 143 Stable.Fill.regs
def leafWrites (p C : ℕ) := leafRegs ∪ Finset.Ico p (p+3*C)

structure Leaves (p : Page a) (key : Fin N → Fin C) (m : Memory) : Prop where
  buckets : Buckets p key m
  links : m 157=p.links
  first : ∀ i < C, m (p.links+3*i) = (a.ids : ℤ)+m (a.offsets+i)

theorem leaf_links {m : Memory} (key : Fin N → Fin C) (size : xs.length≤N) (h : Buckets p key m) :
    ∃ u k, Steps w leafPointers m u k ∧ k ≤ 9*C+9 ∧ SameOutside (leafWrites p.links C) m u ∧ Leaves p key u := by
  have s := p.low; have localRoom := p.before; have records := a.recordEnd; have masks := p.afterMasks
  have limits := p.room; have offset := a.offsetEnd; have ids := p.idSpace; have linkEnd := p.linkEnd
  have d := Nat.le_mul_of_pos_left C (Nat.succ_pos p.depth)
  change C≤(p.depth+1)*C at d
  have enough : p.links+3*C ≤ w.hi := by omega
  obtain ⟨head,f,links,ptr,off,remaining⟩ := leaf_header h.fields h.size h.offsetsPtr
  let v := evalBlock leafHeader m
  let digits := fun x => (key x).val
  let offsetAt := Stable.start digits xs
  have low {i : ℕ} (hi : 256 < i) : i ∉ leafHeadRegs := fun m => by
    have := Finset.mem_range.mp ((by decide : leafHeadRegs ⊆ Finset.range 257) m); omega
  have raw (i : ℕ) (hi : i<C) : v (a.offsets+i)=(offsetAt i : ℤ) :=
    (f _ (low (by omega))).trans (h.contents ⟨i,hi⟩).1
  have set : Stable.Fill.Kind.links.inputs a.offsets a.ids p.links 0 v := by
    refine ⟨by simpa using off,by simpa using ptr,(f 156 (by decide)).trans h.idsPtr,(f 243 (by decide)).trans h.fields.constants.three⟩
  obtain ⟨u,k,loop,bound,g,done⟩ := Stable.Fill.path (w := w) .links a.offsets a.ids p.links C offsetAt
    (by omega) enough set ((f 241 (by decide)).trans h.fields.constants.one) remaining (fun _ => ⟨by omega,by omega,fun i hi =>
      ⟨raw i hi,by have := Stable.end_le digits xs i; dsimp only [offsetAt]; omega⟩⟩)
  change k ≤ 9*C+3 at bound
  have final : SameOutside (leafWrites p.links C) m u := (f.union_trans g).mono (by
    intro i hy; simpa only [Stable.Fill.writes,Stable.Fill.Kind.stepSize,leafWrites,leafRegs,Finset.mem_union,or_assoc] using hy)
  have old (i : ℕ) (hi : 256 < i) (lt : i<p.links) := final i (by
    have ne : i ∉ leafRegs := fun h => by have := Finset.mem_range.mp ((by decide : leafRegs ⊆ Finset.range 257) h); omega
    simp [leafWrites,ne,Finset.mem_Ico]; omega)
  have reg (i : ℕ) (hi : i≤256) (ne : i ∉ leafRegs) := final i (by simp [leafWrites,ne,Finset.mem_Ico]; omega)
  have fields := keep_fields h.fields final (by omega) (by decide) (by decide)
  have buckets : Buckets p key u := by
    refine ⟨fields,(reg 140 (by decide) (by decide)).trans h.size,(reg 141 (by decide) (by decide)).trans h.countsPtr,
      (reg 151 (by decide) (by decide)).trans h.offsetsPtr,(reg 156 (by decide) (by decide)).trans h.idsPtr,?_,?_⟩
    · intro c
      exact (old _ (by omega) (by have := c.isLt; omega)).trans (h.counts c)
    · intro c
      have bin := h.contents c
      refine ⟨(old _ (by omega) (by have := c.isLt; omega)).trans bin.1,?_⟩
      intro j
      have hfin := Stable.end_le digits xs c.val
      have ix : j.val < (Stable.bucket digits xs c.val).length := j.isLt
      exact (old (a.ids+(Stable.start digits xs c.val+j.val)) (by omega) (by omega)).trans (bin.2 j)
  have linkreg : u 157=p.links := (g 157 (by simp [Stable.Fill.writes,Stable.Fill.regs,Finset.mem_Ico,show ctl=256 by rfl]; omega)).trans links
  refine ⟨u,_,head.seq (loop.seq (Steps.skip w u)),by omega,final,⟨buckets,linkreg,?_⟩⟩
  intro i hi
  have val : u (p.links+3*i)=((a.ids+offsetAt i : ℕ):ℤ) := done i hi
  have read : u (a.offsets+i)=(offsetAt i : ℤ) := (buckets.contents ⟨i,hi⟩).1
  rw [val,read,Nat.cast_add]

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
