import LinftySVP.Layered.Impl.Terminal.CandidateHalts
import LinftySVP.Layered.Impl.Terminal.UpdateInvoke
import LinftySVP.Layered.Impl.Terminal.RawBank

/-! The actual untagged C2 enter/core/leave, for arbitrary proposal words.
The first returned numerator can be negative or arbitrarily wide. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit
open scoped Classical

private theorem enter {w c : Window} {xs m} (h : Update.Staged w c xs m) :
    RawPath (Adapters.enter .reportUpdate) m (m.update 0 c.ptr) 1 := by
  simpa [Adapters.enter,Named.Op.lower,bank,Op.eval,h.child,h.zero] using
    RawPath.atom m (.add (0 : Fin 256) 7 8) (by intro d h; cases h)

private theorem leave {c p : ℕ} {m : Memory} (low : 257<c) (base : m 0=c) (link : m (c-1)=p) :
    ∃ u, RawPath (Adapters.leave .reportUpdate) m u 3 ∧ SameOutside ({0,3,4}:Finset ℕ) m u ∧ u 0=(p : ℤ) := by
  let ops : Ops := [.const 3 1,.sub 4 0 3]
  let v := evalBlock ops m
  have f := block_frame (D := {3,4}) ops m (by decide)
  have ptr : v 4=(c : ℤ)-1 := by simp [v,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base]
  have read : v (c-1)=(p : ℤ) := (f _ (by simp; omega)).trans link
  have out : RawPath (.atom (.load 0 4)) v (v.update 0 p) 1 := by
    simpa [Named.Op.lower,bank,Op.eval,ptr,show ((c : ℤ)-1).toNat=c-1 by omega,read] using
      RawPath.atom v (.load (0 : Fin 256) 4) (by intro d h; cases h)
  exact ⟨_,(raw_block ops m (by decide)).seq out,(f.mono (by decide : ({3,4}:Finset ℕ) ⊆ {0,3,4})).update (by simp) _,by simp⟩

theorem site_run (s : Image) (ad : Adapters.Installed s) (cand : s.part .candidate=Candidate.code)
    (a : Input) (w c : Window) (b : Candidate a.B) (v : Vec a.n) {m : Memory}
    (space : sized c a 2 (Request.update b v).payload) (stage : Update.Staged w c (Request.update b v).payload m)
    (gap : 258 < c.ptr) :
    ∃ u k, FuelPath (s.call .reportUpdate (s.part .candidate)) m u k ∧ k ≤ steps a+4 ∧
      SameOutside (footprint c) m u ∧ u 0=(w.ptr : ℤ) ∧ u 1=257 ∧ u 2=(c.hi : ℤ) ∧
      Packet.Stored u (c.ptr+1) (wordsV (Model.update b v).val) := by
  let x := m.update 0 c.ptr
  have start := enter stage
  obtain ⟨y,k,run,bnd,f,out⟩ := update_run a c b v x space stage.data
  have old : y (c.ptr-1)=(w.ptr : ℤ) := (f _ (by simp [footprint]; omega)).trans
    (by simpa [x,Finsupp.update_apply,show c.ptr-1≠0 by omega] using stage.link)
  obtain ⟨u,exit,g,restore⟩ := leave c.above out.base old
  have core : FuelPath Candidate.code x y k := ⟨_,run⟩
  have en : FuelPath (Adapters.enter .reportUpdate) m x 1 := start.realize
  have all := en.seq (core.seq exit.realize)
  have first : SameOutside (footprint c) m x := (SameOutside.refl _ m).update (a := 0) (by simp [footprint]) _
  have last : ({0,3,4}:Finset ℕ) ⊆ footprint c :=
    (by decide : ({0,3,4}:Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left
  rw [Image.call,ad.enter_eq,ad.leave_eq,cand]
  exact ⟨u,_,all,by omega,(first.trans f).trans (g.mono last),restore,(g 1 (by decide)).trans out.brkReg,
    (g 2 (by decide)).trans out.top,fun i hi => (g _ (by simp; omega)).trans (out.word i hi)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
