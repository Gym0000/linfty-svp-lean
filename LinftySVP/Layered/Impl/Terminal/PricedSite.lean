import LinftySVP.Layered.Impl.Terminal.CandidateSite
import LinftySVP.Layered.Impl.Adapters
import LinftySVP.Layered.Impl.Merge.Sequence

/-! Execute the actual K1 site around a deterministic child in its parent's
window. A tagging leave reads the first word of this very child packet. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit Merge
open private Adapters.flagOps Adapters.flag_path Adapters.load_parent Adapters.scratch from LinftySVP.Layered.Impl.Adapters

theorem priced_site (s : Image) (ad : Adapters.Installed s) (site : Site) {w c : Window} {m u : Memory} {t : Text}
    {out : List ℤ} {k : ℕ} (enter : m 7=c.ptr) (zero : m 8=0) (link : m (c.ptr-1)=w.ptr)
    (above : 258 < c.ptr) (parent : w.ptr ≤ c.ptr) (room : c.ptr < w.hi) (top : c.hi=w.hi) (width : c.width=w.width)
    (body : Steps c t (m.update 0 c.ptr) u k) (same : SameOutside (footprint c) (m.update 0 c.ptr) u)
    (ret : PacketData c out u) (tag : site.testsTag=true → c.ptr+1 < w.hi ∧ bits (u (c.ptr+1)) ≤ (w.env 0).width) :
    ∃ v j, Steps w (s.call site t) m v j ∧ j ≤ enterOps+k+leaveOps ∧ SameOutside (footprint c) m v ∧
      v 0=(w.ptr : ℤ) ∧ v 1=257 ∧ v 2=(c.hi : ℤ) ∧ Packet.Stored v (c.ptr+1) out := by
  let a := m.update 0 c.ptr
  have addr : addressBits c.ptr ≤ (w.env 0).width := Rank.address_word w room.le
  have start : Steps w (Adapters.enter site) m a 1 := by
    simpa [a,Adapters.enter,Named.Op.lower,bank,Op.eval,enter,zero] using Steps.atom (w := w) (m := m) (.add (0 : Fin 256) 7 8)
      (by intro r h; cases h) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,enter,zero,addr,show bits 0=0 by rfl]; omega)
  obtain ⟨flags,f,ptr,_⟩ := Adapters.flag_path site.testsTag w c u ret.base room tag
  let y := evalBlock (Adapters.flagOps site.testsTag) u
  have back : y (c.ptr-1)=(w.ptr : ℤ) := by
    rw [show y (c.ptr-1)=u (c.ptr-1) from f _ (by simp [Adapters.scratch]; omega),same _ (by simp [footprint,Finset.mem_Ico]; omega)]
    simpa [Finsupp.update_apply,show c.ptr-1≠0 by omega] using link
  have last := Adapters.load_parent (w := w) (c := c) parent room ptr back
  let v := y.update 0 w.ptr
  have fr : SameOutside ({0,3,4,5}:Finset ℕ) u v := (f.mono (by decide)).update (a := 0) (by decide) _
  have header : SameOutside (footprint c) m a := (SameOutside.refl _ _).update (a := 0) (by simp [footprint]) _
  have reg : ({0,3,4,5}:Finset ℕ) ⊆ footprint c :=
    (by decide : ({0,3,4,5}:Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left
  have cost : (Adapters.flagOps site.testsTag).length ≤ 5 := by cases site.testsTag <;> decide
  rw [Image.call,ad.enter_eq,ad.leave_eq]
  exact ⟨v,_,start.seq ((Sequence.child top width body).seq (flags.seq last)),by
    change 1+(k+((Adapters.flagOps site.testsTag).length+1)) ≤ 1+k+12; omega,
    (header.trans same).trans (fr.mono reg),by simp [v],(fr 1 (by decide)).trans ret.brkReg,(fr 2 (by decide)).trans ret.top,
    fun i hi => (fr _ (by simp; omega)).trans (ret.word i hi)⟩

end LinftySVP.Layered.Main.Impl.Terminal
