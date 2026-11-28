import LinftySVP.Layered.Impl.Terminal.HeavyCounting
import LinftySVP.Layered.Impl.Terminal.HeavyStageHeads

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Kit Termination
set_option maxRecDepth 6500
variable {w : Window} {N C st : ℕ} {xs : List (Fin N)} {a : Stable.Arena w N C st xs.length} {p : Page a}

def scatterBank : Finset ℕ := endRegs ∪ Stable.Ends.bank ∪ scatterHeadRegs ∪ insert 143 (insert ctl Stable.scatterRegs)
def scatterArea (off ids n C : ℕ) := scatterBank ∪ (Finset.Ico off (off+C) ∪ Finset.Ico ids (ids+n))

structure Buckets (p : Page a) (key : Fin N → Fin C) (m : Memory) : Prop where
  fields : Fields p m
  size : m 140=C
  countsPtr : m 141=p.counts
  offsetsPtr : m 151=a.offsets
  idsPtr : m 156=a.ids
  counts : ∀ c : Fin C, m (p.counts+c.val)=((Stable.bucket (fun i => (key i).val) xs c.val).length : ℤ)
  contents : ∀ c : Fin C, let digits := fun i => (key i).val
    let k := Stable.start digits xs c.val
    let b := Stable.bucket digits xs c.val
    m (a.offsets+c.val)=(k : ℤ) ∧ ∀ j : Fin b.length, m (a.ids+(k+j.val))=(b[j.val].val : ℤ)

theorem scatter_run {m : Memory} (key : Fin N → Fin C) (h : Counts p key m) :
    ∃ u k, Steps w scatter m u k ∧ k ≤ 9*C+18*xs.length+24 ∧
      SameOutside (scatterArea a.offsets a.ids xs.length C) m u ∧ Buckets p key u := by
  have low := p.low; have gap := p.before; have mask := p.afterMasks
  have recs := a.recordEnd
  have size := p.room; have off := a.offsetEnd; have end_ := a.idsEnd
  have high (D : Finset ℕ) (hd : D ⊆ Finset.range 257) (i : ℕ) (hi : 256 < i) : i ∉ D :=
    fun e => by have := Finset.mem_range.mp (hd e); omega
  obtain ⟨head,f,addr,cur⟩ := end_header h.fields h.pitch h.base
  let x := evalBlock endHeader m
  let digits := fun i => (key i).val
  have counts (i : ℕ) (hi : i<C) : x (p.counts+i)=((Stable.bucket digits xs i).length : ℤ) :=
    (f _ (high _ (by decide) _ (by omega))).trans (h.bins ⟨i,hi⟩)
  obtain ⟨v,k₁,ends,b₁,g,endsAt⟩ := Stable.Ends.path digits xs (by omega : 257 < p.counts) size.2.1 size.2.2.1
    (by omega) cur counts
  have initial := f.union_trans g
  have fr₀ : SameOutside ((endRegs ∪ Stable.Ends.bank) ∪ Finset.Ico a.offsets (a.offsets+C)) m v :=
    initial.mono (by intro i hi; simpa only [Stable.Ends.writes,Finset.mem_union,or_assoc] using hi)
  have fields := keep_fields h.fields fr₀ (by omega) (by decide) (by decide)
  obtain ⟨second,f₂,idx,remaining,left,id⟩ := scatter_header fields
    ((fr₀ 145 (by simp only [Finset.mem_union,not_or]; exact ⟨⟨by decide,by decide⟩,by simp [Finset.mem_Ico]; omega⟩)).trans h.stop)
  let y := evalBlock scatterHeader v
  have pre := fr₀.union_trans f₂
  have before (i : ℕ) (hi : 257 < i) (small : i < a.offsets) : y i=m i := pre i
    (by simp only [Finset.mem_union,Finset.mem_Ico,not_or]; exact ⟨⟨⟨high _ (by decide) _ (by omega),high _ (by decide) _ (by omega)⟩,by omega⟩,high _ (by decide) _ (by omega)⟩)
  have bank (i : ℕ) (hi : i≤256) (ne : i ∉ endRegs ∪ Stable.Ends.bank ∪ scatterHeadRegs) : y i=m i := pre i
    (by simp only [Finset.mem_union,not_or] at ne ⊢; exact ⟨⟨ne.1,by simp [Finset.mem_Ico]; omega⟩,ne.2⟩)
  have os : y 151=a.offsets := ((g.union_trans f₂) 151 (by simp [Stable.Ends.writes,Stable.Ends.bank,scatterHeadRegs,show ctl=256 by rfl]; omega)).trans addr
  have ready : Stable.Registers a y := ⟨(bank 146 (by decide) (by decide)).trans h.source,
    (bank 147 (by decide) (by decide)).trans h.masks,os,left,id,(bank 241 (by decide) (by decide)).trans h.fields.constants.one,
    (bank 242 (by decide) (by decide)).trans h.fields.constants.two⟩
  have rows := rows_keep (p := p) h.input (fun i hi le => before i hi (by omega))
  obtain ⟨u,k₂,scatterPath,b₂,g₂,out⟩ := Stable.scatter_path xs a key ready rows remaining idx (fun c =>
    (f₂ _ (high _ (by decide) _ (by omega))).trans (endsAt c.val c.isLt))
  have frame := pre.union_trans g₂
  have final : SameOutside (scatterArea a.offsets a.ids xs.length C) m u := frame.mono (by
    intro i hi; simp only [scatterArea,scatterBank,Stable.scatterWrites,Finset.mem_union] at hi ⊢; tauto)
  have kept (i : ℕ) (hi : i≤256) (ne : i ∉ insert 143 (insert ctl Stable.scatterRegs)) := g₂ i
    (by simp only [Stable.scatterWrites,Finset.mem_union,Finset.mem_Ico,not_or]; exact ⟨ne,by omega,by omega⟩)
  have fieldFrame : SameOutside (scatterBank ∪ Finset.Ico a.offsets (a.ids+xs.length)) m u := final.mono (by
    intro i hi; simp only [scatterArea,Finset.mem_union,Finset.mem_Ico] at hi ⊢
    rcases hi with e|e|e <;> first | exact .inl e | right; omega)
  refine ⟨u,_,head.seq (ends.seq (second.seq (scatterPath.seq (Steps.skip w u)))),by omega,final,
    ⟨keep_fields h.fields fieldFrame (by omega) (by decide) (by decide),
     (kept 140 (by decide) (by decide)).trans ((bank 140 (by decide) (by decide)).trans h.pitch),
     (kept 141 (by decide) (by decide)).trans ((bank 141 (by decide) (by decide)).trans h.base),
     (kept 151 (by decide) (by decide)).trans os,(kept 156 (by decide) (by decide)).trans id,?_,out⟩⟩
  intro c
  exact (final _ (by
    have ne := high scatterBank (by decide) (p.counts+c.val) (by omega)
    have ix := c.isLt
    simp [scatterArea,ne,Finset.mem_Ico]; omega)).trans (h.bins c)

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
