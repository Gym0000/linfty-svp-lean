import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMembers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 9000

theorem packed_cons {d p v} {x : Coeff d} {vs : List (Coeff d)} (head : CoeffAt v p x) (tail : Packed v (p+d) vs) : Packed v p (x::vs) := by
  intro i; cases i using Fin.cases with
  | zero => simpa using head
  | succ j => simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail j

def save := seqs [op (.sub accepted accepted rank),copyZ accepted vec,op (inc number)]
def saveRegs := vecTemps∪{209,210,ctl}
def saveBase (yes : Bool) (bp d : ℕ) := if yes then bp-d else bp
def savedList {d} (yes : Bool) (z : Coeff d) (V : List (Coeff d)) := if yes then z::V else V
theorem save_path {d bp zp : ℕ} (m : Memory) (z : Coeff d) (vs : List (Coeff d)) (yes : Bool)
    (on : m keep.val=Layer.boolWord yes) (ptr : m accepted.val=(bp : ℤ)) (count : m number.val=(vs.length : ℤ)) (src : m vec.val=(zp : ℤ))
    (high : 257<bp-d) (room : d≤bp) (safe : zp+d≤bp-d) (dim : m rank.val=(d : ℤ)) (lit : Literals m)
    (old : Packed m bp vs) (data : CoeffAt m zp z) :
    let a := saveBase yes bp d
    let L := savedList yes z vs
    ∃ u, Physical (.ifPos keep save .skip) m u ∧ SameOutside (saveRegs∪words (bp-d) d) m u ∧
      u accepted.val=(a : ℤ) ∧ u number.val=(L.length : ℤ) ∧ Packed u a L := by
  intro a L
  let D := saveRegs∪words (bp-d) d
  cases yes
  · have stop : ¬0 < m keep.val := by simp [on,Layer.boolWord]
    have reset := (SameOutside.refl ({ctl} : Finset ℕ) m).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    exact ⟨_,Physical.no (r := keep) stop (Physical.skip _),reset.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide))),
      (reset _ (by decide)).trans ptr,(reset _ (by decide)).trans count,old.keep reset (by
        intro i h; have lo := (Finset.mem_Ico.mp h).1; simp [show ctl=256 from rfl]; omega)⟩
  · have start : 0 < m keep.val := by simp [on,Layer.boolWord]
    let e := m.update 209 (m 209-m 161)
    obtain ⟨set, me⟩ := Physical.atomFrame (.sub accepted accepted rank) m 209
    have base : e accepted.val=((bp-d : ℕ) : ℤ) := by
      have pp : m 209=(bp : ℤ) := ptr
      have dd : m 161=(d : ℤ) := dim
      simp [e,accepted,Finsupp.update_apply,pp,dd,Int.ofNat_sub room]
    obtain ⟨b,copy,eb,stored⟩ := copyZ_path accepted vec (bp-d) zp z e high (by decide) (by decide) base
      ((me _ (by decide)).trans src) ((me _ (by decide)).trans dim) (local_literals (me.mono (by decide : ({209} : Finset ℕ)⊆locals 210)) lit)
      (data.keep (by decide : 256≤257) (me.mono (by decide))) (ReadableDuring.left safe)
    let u := b.update 210 (b 210+b 45)
    obtain ⟨tick, bu⟩ := Physical.atomFrame (inc number) b 210
    have mb : SameOutside D m b := (me.mono ((show ({209} : Finset ℕ)⊆saveRegs by decide).trans Finset.subset_union_left)).trans
      (eb.mono (Finset.union_subset_union (by decide : vecTemps⊆saveRegs) (by rfl)))
    have frame := mb.trans (bu.mono ((show ({210} : Finset ℕ)⊆saveRegs by decide).trans Finset.subset_union_left))
    have rest := old.keep frame (by
      intro i hit; have lo := (Finset.mem_Ico.mp hit).1
      exact Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp ((show saveRegs⊆Face.bankArea by decide) x)).2; omega,
                                     fun x => by have := (Finset.mem_Ico.mp x).2; omega⟩)
    have next := (outside_cursor high eb number (by decide)).trans ((me _ (by decide)).trans count)
    have oneB : b 45=1 := (vector_literals high eb (local_literals (me.mono (by decide : ({209} : Finset ℕ)⊆locals 210)) lit)).2.1
    refine ⟨_,Physical.yes (r := keep) start (set.seq (copy.seq (tick.seq (Physical.skip _)))),frame,
      (bu _ (by decide)).trans ((outside_cursor high eb accepted (by decide)).trans base),?_,?_⟩
    · change u 210=↑(z::vs).length; change b 210=(vs.length : ℤ) at next
      simp [u,Finsupp.update_apply,next,oneB]
    · apply packed_cons (stored.keep (by decide : 256≤257) (bu.mono (by decide)))
      simpa [Nat.sub_add_cancel room] using rest

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
