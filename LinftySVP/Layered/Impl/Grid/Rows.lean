import LinftySVP.Layered.Impl.Grid.Canonical
import LinftySVP.Layered.Impl.Grid.Layout

namespace LinftySVP.Layered.Main.Impl.Grid.Rows
open Algorithm Structured Model Kit

abbrev Item := ℤ × ℤ
def value (N : ℤ) (D S : ℕ) (r : Item) := mkRat (Canonical.num N r.1 S r.2 D) (D*S)
def encoded (N : ℤ) (D S : ℕ) (rs : List Item) := rs.flatMap (fun r => wordsQ (value N D S r))
def words (N : ℤ) (D S : ℕ) (r : Item) : List ℤ :=
  [r.1,N,S,r.2,D,r.1*N,r.1*N*S,r.2*D,Canonical.num N r.1 S r.2 D,((D*S:ℕ):ℤ)]
def writes (o n : ℕ) := Canonical.regs ∪ Finset.Ico o (o+2*n)

private theorem high {i : ℕ} (h : 256 < i) : i ∉ Canonical.regs := by
  have sub : Canonical.regs ⊆ Finset.range 257 := by decide
  intro mem; have := Finset.mem_range.mp (sub mem); omega

private theorem control {x y o len D S N m} (s : Canonical.State m x y o len N D S) :
    Canonical.State (m.update ctl 1) x y o len N D S := by
  obtain ⟨one,mn,md,sc,px,py,k,out⟩ := s
  constructor <;> simp [Finsupp.update_apply,show ctl=256 from rfl, *]

theorem run {w : Window} {K D S : ℕ} {N : ℤ} (rs : List Item)
    (word : K.size ≤ (w.env 0).width) (den : 0 < D*S)
    (x y o : ℕ) (m : Memory) (room : x+rs.length ≤ w.hi) (other : y+rs.length ≤ w.hi)
    (above : 256 < o) (first : o+2*rs.length ≤ x) (second : o+2*rs.length ≤ y)
    (s : Canonical.State m x y o rs.length N D S)
    (dx : ∀ i (hi : i < rs.length), m (x+i)=rs[i].1) (dy : ∀ i (hi : i < rs.length), m (y+i)=rs[i].2)
    (small : ∀ r ∈ rs, ∀ z ∈ words N D S r, z.natAbs ≤ K) :
    ∃ u k, Steps w (.whilePos 202 Machine.canonicalRow) m u k ∧ k ≤ rs.length*(41+30*K.size)+3 ∧
      SameOutside (writes o rs.length) m u ∧ Layout.Read u o (encoded N D S rs) ∧
      u 205=((o+2*rs.length : ℕ):ℤ) := by
  have reg : ctl < w.hi := by change 256 < _; omega
  induction rs generalizing x y o m with
  | nil =>
    have eq : m 202=0 := s.count
    have quit := Steps.whileDone (w := w) (r := 202) (body := Machine.canonicalRow)
      (by change ¬0 < m 202; omega) reg (show bits (m 202) ≤ _ by rw [eq]; exact Nat.zero_le _)
    exact ⟨_,3,quit,by simp,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide : ctl ∈ Canonical.regs)) 1,
      fun i hi => by simp [encoded] at hi,by simpa [Finsupp.update_apply,show ctl=256 from rfl] using s.output⟩
  | cons r rs ih =>
    have len : (r::rs).length=rs.length+1 := rfl
    have xs : 256 < x := by omega
    have ys : 256 < y := by omega
    have rp : m y=r.2 := dy 0 (by simp)
    obtain ⟨u,h,row,fee,frame,state,num,denom⟩ := Canonical.run xs ys above (by omega) (by omega) (by omega)
      (by omega) s (dx 0 (by simp)) rp den word (small r (by simp))
    let t := u.update ctl 1
    have cfr := frame.update (Finset.mem_union_left _ (by decide : ctl ∈ Canonical.regs)) 1
    have narrow (i : ℕ) (lo : o+2 ≤ i) : t i = m i := by
      apply cfr; simp [Canonical.writes,high (show 256 < i by omega)]; omega
    have readX (i : ℕ) (hi : i < rs.length) : t (x+1+i)=rs[i].1 := by
      rw [narrow _ (by omega),Nat.add_assoc,Nat.add_comm 1 i]
      exact dx (i+1) (by simpa using hi)
    have readY (i : ℕ) (hi : i < rs.length) : t (y+1+i)=rs[i].2 := by
      rw [narrow _ (by omega),Nat.add_assoc,Nat.add_comm 1 i]
      exact dy (i+1) (by simpa using hi)
    obtain ⟨v,k,loop,hk,rest,out,pos⟩ := ih (x+1) (y+1) (o+2) t
      (by omega) (by omega) (by omega) (by omega) (by omega) (control state)
      readX readY (fun s hs => small s (by simp [hs]))
    have cnt : m 202=(rs.length+1:ℕ) := s.count
    have cw : bits (m 202) ≤ (w.env 0).width := cnt ▸ ReduceBasis.addressWidth (by omega)
    have taken := Steps.whileMore (r := (202:Fin 256)) (by change 0 < m 202; omega) reg cw row loop
    have sub : Canonical.writes o ⊆ writes o (r::rs).length := by
      apply Finset.union_subset_union_right
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact Finset.mem_Ico.mpr ⟨le_rfl,by rw [len,Nat.mul_succ]; omega⟩
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_Ico.mpr ⟨by omega,by rw [len,Nat.mul_succ]; omega⟩
    have sub' : writes (o+2) rs.length ⊆ writes o (r::rs).length := by
      exact Finset.union_subset_union_right (Finset.Ico_subset_Ico (by omega) (by rw [len,Nat.mul_succ]; omega))
    have back (a : ℕ) (lo : o ≤ a) (hi : a < o+2) : v a=u a := by
      have f : v a=t a := rest _ (by simp [writes,high (show 256<a by omega)]; omega)
      simpa [t,Finsupp.update_apply,show ctl=256 from rfl,show a≠256 by omega] using f
    refine ⟨v,_,taken,?_,(cfr.mono sub).trans (rest.mono sub'),?_,?_⟩
    · rw [len,Nat.succ_mul]; omega
    · change Layout.Read v o ((value N D S r).num :: (↑(value N D S r).den : ℤ) :: encoded N D S rs)
      intro i hi
      cases i with
      | zero => exact (back o le_rfl (by omega)).trans num
      | succ i =>
        cases i with
        | zero => exact (back (o+1) (by omega) (by omega)).trans denom
        | succ i =>
          have ix : i < (encoded N D S rs).length := by simpa using hi
          change v (o+(i+1+1)) = (encoded N D S rs)[i]'ix
          rw [show o+(i+1+1)=o+2+i by omega]
          exact out i (by simpa using hi)
    · exact pos.trans (congrArg (fun a : ℕ => (a:ℤ)) (by simp; omega))

end LinftySVP.Layered.Main.Impl.Grid.Rows
