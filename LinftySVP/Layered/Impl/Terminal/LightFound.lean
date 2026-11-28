import LinftySVP.Layered.Impl.Terminal.LightVisit

/-! On the reporting edge, neither the absolute sorted position nor the
current left index is advanced. The caller can resume the same row after C2. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
open private Machine.lightRow Machine.pending Machine.nextRow from LinftySVP.Layered.Impl.Terminal.Next

def foundWrites (s : ℕ) := ({156}:Finset ℕ) ∪ probeRegs ∪ Light.writes ∪ pendingWrites s ∪ {ctl}

theorem light_found {w : Window} {s n L src masks lbase rbase stride i pos e x y j : ℕ} {m : Memory}
    (h : Sources s n L pos e src masks lbase rbase stride i x m) (active : pos < e) (low : 257 < s)
    (area : s+44 ≤ src) (sorted : src+2*pos+1 < masks) (end_ : e ≤ w.hi) (word : masks+(L+j) < w.hi)
    (ls : lbase+i*stride ≤ w.hi) (rs : rbase+j*stride ≤ w.hi) (str : stride ≤ w.hi) (li : i ≤ w.hi) (ri : j ≤ w.hi)
    (cap : 2*2^n ≤ w.hi) (xm : x < 2^n) (ym : y < 2^n) (id : m (src+2*pos+1)=((L+j : ℕ):ℤ))
    (class_ : m (masks+(L+j))=(y : ℤ)) (good : Masks.hits n y x=0) :
    ∃ u k, Steps w Machine.lightRow m u k ∧ k ≤ 10*n+43 ∧ SameOutside (foundWrites s) m u ∧
      Addresses s (lbase+i*stride) (rbase+j*stride) u := by
  obtain ⟨u,k,run,cost,_,out⟩ :=
    light_visit_with_found_frame h active low area sorted end_ word ls rs str li ri cap xm ym id class_
  rw [ite_eq_right (by omega)] at out
  exact ⟨u,k,run,cost,out.2,out.1⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek
