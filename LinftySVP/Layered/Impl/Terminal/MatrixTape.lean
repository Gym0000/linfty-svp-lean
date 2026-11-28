import LinftySVP.Layered.Impl.Terminal.MatrixStores
import LinftySVP.Layered.Impl.Terminal.CountedRows

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Kit Model Prime.Prepare
open private Machine.detEntry from LinftySVP.Layered.Impl.Terminal.Index

structure Tape (w : Window) (n : ℕ) where
  src : ℕ
  a : ℕ
  f : ℕ
  low : 257 < src
  apartSrc : src+2*(n*n) ≤ a
  apartAF : a+n*n ≤ f
  top : f+n*n ≤ w.hi

structure Words (w : Window) (n D sel pivot : ℕ) where
  q : ℕ → ℚ
  atCell : ℕ → ℤ
  entry : ∀ i < n, ∀ j < n, atCell (i*n+j)=value D sel pivot i j (q (i*n+j))
  pivotFit : pivot < n
  selFit : sel ≤ n
  width : bits (D : ℤ) ≤ (w.env 0).width
  words : ∀ t < n*n, bits (q t).num ≤ (w.env 0).width ∧ bits ((q t).den : ℤ) ≤ (w.env 0).width ∧
    bits (scaled D (q t)) ≤ (w.env 0).width

variable {w : Window} {n D sel pivot : ℕ}

structure State (l : Tape w n) (v : Words w n D sel pivot) (t : ℕ) (m : Memory) : Prop where
  dim : m 6=n
  selected : m 180=sel
  colIndex : m 181=pivot
  denom : m 182=D
  one : m 241=1
  two : m 242=2
  cursor : m 143=((l.src+2*t : ℕ) : ℤ)
  ptrA : m 144=((l.a+t : ℕ) : ℤ)
  ptrF : m 145=((l.f+t : ℕ) : ℤ)
  raw : ∀ j < n*n, m (l.src+2*j)=(v.q j).num ∧ m (l.src+2*j+1)=((v.q j).den : ℤ)
  copies : ∀ j < t, m (l.a+j)=v.atCell j ∧ m (l.f+j)=v.atCell j

def stateRegs : Finset ℕ := {6,143,144,145,180,181,182,241,242}

theorem State.keep {l : Tape w n} {v : Words w n D sel pivot} {t m u}
    (s : State l v t m) (reg : ∀ i ∈ stateRegs, u i=m i) (mem : ∀ i, 257 < i → u i=m i) :
    State l v t u := by
  have h := l.low; have a := l.apartSrc; have f := l.apartAF
  exact ⟨(reg 6 (by decide)).trans s.dim,(reg 180 (by decide)).trans s.selected,(reg 181 (by decide)).trans s.colIndex,
    (reg 182 (by decide)).trans s.denom,(reg 241 (by decide)).trans s.one,(reg 242 (by decide)).trans s.two,
    (reg 143 (by decide)).trans s.cursor,(reg 144 (by decide)).trans s.ptrA,(reg 145 (by decide)).trans s.ptrF,
    fun j hj => ⟨(mem _ (by omega)).trans (s.raw j hj).1,(mem _ (by omega)).trans (s.raw j hj).2⟩,
    fun j hj => ⟨(mem _ (by omega)).trans (s.copies j hj).1,(mem _ (by omega)).trans (s.copies j hj).2⟩⟩

theorem State.update {l : Tape w n} {v : Words w n D sel pivot} {t m i} (s : State l v t m)
    (x : ℤ) (lo : i ≤ 256) (ne : i ∉ stateRegs) : State l v t (m.update i x) :=
  s.keep (fun j hj => by simp [Finsupp.update_apply,show j ≠ i from fun e => ne (e ▸ hj)])
    (fun j h => by simp [Finsupp.update_apply,show j ≠ i by omega])

def areaWrites (l : Tape w n) (t len : ℕ) :=
  cellRegs ∪ (Finset.Ico (l.a+t) (l.a+t+len) ∪ Finset.Ico (l.f+t) (l.f+t+len))

theorem next_cell {l : Tape w n} {v : Words w n D sel pivot} {m : Memory} (i j : ℕ) (ri : i<n) (ci : j<n)
    (row : m 140=i) (col : m 141=j) (s : State l v (i*n+j) m) :
    ∃ u k, Steps w Machine.detEntry m u k ∧ k ≤ 19 ∧ SameOutside (cellWrites (l.a+(i*n+j)) (l.f+(i*n+j))) m u ∧
      State l v (i*n+j+1) u ∧ u 141=((j+1 : ℕ) : ℤ) := by
  let t := i*n+j
  have lt : t<n*n := Prime.Prepare.Bird.offset_lt ri ci
  have low := l.low; have sep := l.apartSrc; have apart := l.apartAF; have room := l.top
  obtain ⟨num,den⟩ := s.raw t lt
  obtain ⟨nw,qw,sw⟩ := v.words t lt
  have args : Source m D sel pivot i j (l.src+2*t) (v.q t) :=
    ⟨s.one,s.selected,s.colIndex,row,col,s.cursor,s.denom,num,den⟩
  have pts : Pointers (l.src+2*t) (l.a+t) (l.f+t) j m := ⟨s.cursor,s.ptrA,s.ptrF,col⟩
  obtain ⟨u,k,run,b,fr,aa,ff,newPts⟩ := cell_path args pts s.two ri ci v.pivotFit v.selFit
    (by omega) (by omega) (by omega) (by omega) (by omega) v.width nw qw sw
  have fixed (x : ℕ) (hh : x ∉ cellRegs) (a : x ≠ l.a+t) (f : x ≠ l.f+t) : u x=m x :=
    fr x (by simp [cellWrites,hh,a,f])
  have bank (x : ℕ) (hi : x ≤ 257) (reg : x ∉ cellRegs) := fixed x reg (by omega) (by omega)
  have heap (x : ℕ) (hi : 257 < x) (a : x ≠ l.a+t) (f : x ≠ l.f+t) : u x=m x :=
    fixed x (by simp [cellRegs,selectRegs,show ctl=256 by rfl]; omega) a f
  refine ⟨u,k,run,b,fr,?_,newPts.column⟩
  change State l v (t+1) u
  refine ⟨(bank 6 (by decide) (by decide)).trans s.dim,(bank 180 (by decide) (by decide)).trans s.selected,
    (bank 181 (by decide) (by decide)).trans s.colIndex,(bank 182 (by decide) (by decide)).trans s.denom,
    (bank 241 (by decide) (by decide)).trans s.one,(bank 242 (by decide) (by decide)).trans s.two,?_,?_,?_,?_,?_⟩
  · rw [newPts.source]; congr 1
  · rw [newPts.first]; congr 1
  · rw [newPts.second]; congr 1
  · intro a ha
    exact ⟨(heap _ (by omega) (by omega) (by omega)).trans (s.raw a ha).1,
      (heap _ (by omega) (by omega) (by omega)).trans (s.raw a ha).2⟩
  · intro a ha
    by_cases same : a=t
    · subst a; exact ⟨aa.trans (v.entry i ri j ci).symm,ff.trans (v.entry i ri j ci).symm⟩
    · exact ⟨(heap _ (by omega) (by omega) (by omega)).trans (s.copies a (by omega)).1,
        (heap _ (by omega) (by omega) (by omega)).trans (s.copies a (by omega)).2⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
