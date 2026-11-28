import LinftySVP.Layered.Impl.ReduceBasis.ArrayLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

def Layout.withBG {K} (l : Layout K) (bg : Store) : Layout K := {l with background := bg}

def Layout.banks {K J} (a : Layout K) (b : Layout J) (order : ∀ k j, a.addr k+1 < b.addr j) :
    Layout (Sum K J) where
  addr := Sum.elim a.addr b.addr
  above := by rintro (k|j); exact a.above k; exact b.above j
  apart := by
    rintro (k|j) (u|v) ne
    · exact a.apart (fun e => ne (congrArg Sum.inl e))
    · exact Or.inl (order k v)
    · exact Or.inr (order u j)
    · exact b.apart (fun e => ne (congrArg Sum.inr e))
  background := b.background

def Field.left {K J} : Field K → Field (K ⊕ J)
  | .port p => .port p | .num k => .num (.inl k) | .den k => .den (.inl k)
def Field.right {K J} : Field J → Field (K ⊕ J)
  | .port p => .port p | .num k => .num (.inr k) | .den k => .den (.inr k)

theorem Layout.banks_store {K J} (l : Layout K) (r : Layout J) (order : ∀ k j, l.addr k+1 < r.addr j)
    (h : Headers) (a : Grid K) (b : Grid J) :
    (l.banks r order).store h (Sum.elim a b)=(l.withBG (r.store h b)).store h a := by
  classical
  let u := l.banks r order
  let v := l.withBG (r.store h b)
  have left (k : Field K) : u.physical (k.left (J := J))=v.physical k := by cases k <;> rfl
  have right (k : Field J) : u.physical (k.right (K := K))=r.physical k := by cases k <;> rfl
  funext i
  change u.store h (Sum.elim a b) i=v.store h a i
  by_cases vl : ∃ f, v.physical f=i
  · obtain ⟨f,rfl⟩ := vl
    rw [v.get,← left f,u.get]
    cases f <;> rfl
  have outside : v.store h a i=ArrayKernel.finish v.background i := by simp only [Layout.store,dite_eq_right vl]
  rw [outside]
  change _=ArrayKernel.finish (r.store h b) i
  have clean := r.finish h b
  rw [clean]
  by_cases hit : ∃ f, r.physical f=i
  · obtain ⟨f,rfl⟩ := hit
    rw [r.get,← right f,u.get]
    cases f <;> rfl
  have miss : ¬∃ f, u.physical f=i := by
    rintro ⟨f,hf⟩
    cases f with
    | port p => exact vl ⟨.port p,hf⟩
    | num k => cases k with
               | inl x => exact vl ⟨.num x,hf⟩
               | inr x => exact hit ⟨.num x,hf⟩
    | den k => cases k with
               | inl x => exact vl ⟨.den x,hf⟩
               | inr x => exact hit ⟨.den x,hf⟩
  simp only [Layout.store,dite_eq_right miss,dite_eq_right hit]; rfl

theorem AtCell.left {K J} {l : Layout K} (r : Layout J) (sep : ∀ k j, l.addr k+1 < r.addr j)
    {h e k} (v : AtCell l h e k) : AtCell (l.banks r sep) h e (.inl k) :=
  ⟨v.base,v.stride,v.row,v.col,v.index⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
