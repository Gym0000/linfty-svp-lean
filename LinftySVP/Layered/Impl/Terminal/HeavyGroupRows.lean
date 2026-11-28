import LinftySVP.Layered.Impl.Terminal.SortedGroupIds
import LinftySVP.Layered.Impl.Terminal.HeavyOriginalPage

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit Search.Terminal

theorem Sort.Pairs.prefix {m : Memory} {base : ℕ} {head tail : List Radix.Record} (h : Sort.Pairs m base (head++tail)) :
    Sort.Pairs m base head := by
  induction head generalizing base with
  | nil => trivial
  | cons k tl ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem right_at {L R : ℕ} (g : List Radix.Record) (ls : List (Fin L)) (rs : List (Fin R))
    (split : g.map Radix.Record.id=ls.map (fun i => (i.val : ℤ))++rs.map (fun j => ((L+j.val : ℕ):ℤ)))
    (len : g.length=ls.length+rs.length) (j : Fin rs.length) :
    (g[ls.length+j.val]'(by rw [len]; omega)).id = ((L+rs[j.val].val : ℕ):ℤ) := by
  let t := ls.length+j.val
  have good : t<g.length := by dsimp [t]; rw [len]; omega
  let left := ls.map (fun i => (i.val : ℤ))
  let right := rs.map (fun j => ((L+j.val : ℕ):ℤ))
  have lsLen : left.length=ls.length := List.length_map ..
  have rsLen : right.length=rs.length := List.length_map ..
  change g.map Radix.Record.id=left++right at split
  have inL : t<(g.map Radix.Record.id).length := by simpa only [List.length_map] using good
  have inR : t<(left++right).length := split ▸ inL
  have e := congrArg (fun l : List ℤ => l[t]?) split
  rw [List.getElem?_eq_getElem inL,List.getElem?_eq_getElem inR,Option.some.injEq,List.getElem_map,
    List.getElem_append_right (by dsimp [t]; omega)] at e
  have key : t-left.length=j.val := by dsimp [t]; omega
  simpa only [key,right,List.getElem_map] using e

def rightKey {L R n : ℕ} (masks : Fin (L+R) → Fin (2^n)) (j : Fin R) : Fin (2^n) :=
  masks ⟨L+j.val,Nat.add_lt_add_left j.isLt _⟩

theorem group_rows {p L R n : ℕ} (keys : Fin (L+R) → Fin p) (masks : Fin (L+R) → Fin (2^n)) (begin_ : ℕ) (label : ℤ)
    {m : Memory} {src maskBase : ℕ} (runs : Sort.Pairs m src (Radix.rounds p.size (compact keys)))
    (stored : ∀ i : Fin (L+R), m (maskBase+i.val)=((masks i).val : ℤ)) :
    let full := Radix.rounds p.size (compact keys)
    let g := GroupCount.front label (full.drop begin_)
    ∃ (ls : List (Fin L)) (rs : List (Fin R)), ls.Nodup ∧ rs.Nodup ∧
      GroupCount.leftCount L g=ls.length ∧ g.length=ls.length+rs.length ∧
      (∀ i : Fin ls.length, m (src+2*(begin_+i.val)+1)=(ls[i.val].val : ℤ)) ∧
      ∀ (w : Window) (a : Stable.Arena w R (2^n) (begin_+ls.length) rs.length),
        a.records=src → a.masks=maskBase → a.leftSize=L → Stable.InputRows rs a (rightKey masks) m := by
  intro full g
  have tail := runs.drop begin_
  have pref : g <+: full.drop begin_ := List.takeWhile_prefix _
  have grp : Sort.Pairs m (src+2*begin_) g := by
    obtain ⟨suffix,e⟩ := pref
    change Sort.Pairs m (src+2*begin_) (full.drop begin_) at tail
    exact Sort.Pairs.prefix (e.symm ▸ tail : Sort.Pairs m (src+2*begin_) (g++suffix))
  have same (x : Radix.Record) (hx : x ∈ g) : x.key=label := by
    have h := List.mem_takeWhile_imp hx
    exact of_decide_eq_true h
  have sub : g.Sublist full := pref.sublist.trans (List.drop_sublist ..)
  obtain ⟨ls,rs,nl,nr,cat,count,len⟩ := group_ids_of_keys keys sub same
  refine ⟨ls,rs,nl,nr,count,len,?_,?_⟩
  · intro i
    have inside : i.val<g.length := by rw [len]; omega
    have get := (grp.atIndex ⟨i.val,inside⟩).2
    have e := congrArg (fun ws : List ℤ => ws[i.val]?) cat
    rw [List.getElem?_append_left (by simpa only [List.length_map] using i.isLt)] at e
    simp only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq] at e
    change m ((src+2*begin_)+2*i.val+1)=g[i.val].id at get
    rw [show src+2*(begin_+i.val)+1=src+2*begin_+2*i.val+1 by omega,get]
    exact e
  · intro w a order raw side
    refine ⟨fun j => ?_,fun id => ?_⟩
    · have inside : ls.length+j.val < g.length := by rw [len]; omega
      have eqn := (grp.atIndex ⟨ls.length+j.val,inside⟩).2.trans (right_at g ls rs cat len j)
      change m (a.records+(begin_+ls.length+j.val)*2+1)=((a.leftSize+rs[j.val].val : ℕ):ℤ)
      rw [order,side,show src+(begin_+ls.length+j.val)*2+1=(src+2*begin_)+2*(ls.length+j.val)+1 by omega]; exact eqn
    · change m (a.masks+(a.leftSize+id.val))=((rightKey masks id).val : ℤ)
      rw [raw,side]; exact stored ⟨L+id.val,Nat.add_lt_add_left id.isLt _⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory
