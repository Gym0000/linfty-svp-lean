import LinftySVP.Layered.Impl.Terminal.HeavyPage
import LinftySVP.Layered.Impl.Terminal.DirectoryRecords

/-! Specialize the heavy builder to the real post-sort choice of buffer.
Its offsets and right-ID array are those computed from the original right
list length and its backlink remains outside every table. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Model Kit Directory

def originalArena (w : Window) (s n L R first len src : ℕ) (low : 257<s)
    (live : src=(Layout.areas s n L R).records ∨ src=(Layout.areas s n L R).sortTemp)
    (slice : first+len ≤ L+R) (ids : len≤R) (room : s+Machine.used n L R ≤ w.hi) : Stable.Arena w R (2^n) first len := by
  let A := Layout.areas s n L R
  have bounds := buffer_bounds s n L R
  have head := bounds.1; have tmp := bounds.2.1; have mask := bounds.2.2.1; have counts := bounds.2.2.2
  change s+44 ≤ A.records at head; change A.records+2*_=A.sortTemp at tmp; change A.sortTemp+2*_=A.masks at mask
  change A.masks+_ ≤ A.matrices at counts
  change src=A.records ∨ src=A.sortTemp at live
  have m : A.counts=A.masks+(L+R) := rfl
  have o : A.offsets=A.counts+(n+1)*2^n := rfl
  have i : A.ids=A.offsets+2^n := rfl
  have link : A.links=A.ids+R := rfl
  have mat : A.matrices=A.links+((n+1)*2^n)*3 := rfl
  have co : A.cofactors=A.matrices+(n*n)*3 := rfl
  have ending : A.cofactors+n=s+Machine.used n L R := Layout.areas_end ..
  exact ⟨src,A.masks,A.offsets,A.ids,L,by omega,by omega,by omega,by omega,by omega⟩

def originalPage (w : Window) (s n L R first len src : ℕ) (low : 257<s)
    (live : src=(Layout.areas s n L R).records ∨ src=(Layout.areas s n L R).sortTemp)
    (slice : first+len ≤ L+R) (ids : len≤R) (room : s+Machine.used n L R ≤ w.hi) :
    Page (originalArena w s n L R first len src low live slice ids room) := by
  let A := Layout.areas s n L R
  have first_ := (buffer_bounds s n L R).1
  have tmp := (buffer_bounds s n L R).2.1
  change s+44 ≤ A.records at first_; change A.records+2*_=A.sortTemp at tmp; change src=A.records ∨ src=A.sortTemp at live
  have mat : A.matrices=A.links+((n+1)*2^n)*3 := rfl
  have co : A.cofactors=A.matrices+(n*n)*3 := rfl
  have ending : A.cofactors+n=s+Machine.used n L R := Layout.areas_end ..
  refine ⟨s,A.counts,A.links,n,rfl,low,?_,?_,?_,?_,?_⟩
  · change s+44 ≤ src; omega
  · change A.masks+L+R ≤ A.masks+(L+R); omega
  · exact le_rfl
  · exact le_rfl
  · rw [Nat.mul_comm 3 ((n+1)*2^n)]; omega

theorem room_of_input {a : Input} {w d z xs ys b} {r : Reduction}
    (domain : (Request.terminal (a := a) d z xs ys b).domain r)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload) :
    let p := Request.terminal (a := a) d z xs ys b
    let s := Frame.spill p w
    s+Machine.used a.n xs.length ys.length < (childWindow p w (Site.spill p)).ptr ∧
      s+Machine.used a.n xs.length ys.length ≤ w.hi := by
  intro p s
  have caps := p.listsFit_of_domain r domain
  have fit := Machine.workspace_room a caps.1 caps.2
  have end_ : s+8*page a.n a.S ≤ w.hi := sz.1
  have child : (childWindow p w (Site.spill p)).ptr=s+page a.n a.S := by simp [p,s,Frame.spill,childWindow,Window.atOffset,Site.spill]
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
