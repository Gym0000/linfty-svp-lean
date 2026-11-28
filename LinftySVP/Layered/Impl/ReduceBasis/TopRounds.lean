import LinftySVP.Layered.Impl.ReduceBasis.TopLayout
import LinftySVP.Layered.Impl.ReduceBasis.MVTrace
import LinftySVP.Layered.Impl.ReduceBasis.MVPhysical
import LinftySVP.Layered.Impl.ReduceBasis.BasisPacket

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit C5

def frameBase (w : Window) (n : ℕ) := w.ptr+BasisPacket.length n+1

def rootFields (w : Window) (n j : ℕ) : List (ℕ × ℕ) :=
  let fp := frameBase w n
  [(SlideCalls.rows,n),(SlideCalls.rank,n),(SlideCalls.B,w.ptr+2),(SlideCalls.origin,j),
   (SlideCalls.zeroSlot,0),(SlideCalls.oneSlot,1),(projection,projectBase fp),
   (queryRecord,recordBase fp n),(coeff,coeffBase fp n),(embedded,embedBase fp n),
   (product,productBase fp n),(SlideCalls.cursor,workBase fp n)]

/-- Loop boundary after the first j model rounds. No inactive register or
recycled child heap is constrained. -/
structure RoundState {n} (w : Window) (A : RationalBasis n) (j : ℕ) (u : Memory) : Prop where
  header : BasisPacket.Header w n u
  basis : BasisPacket.Cells (w.ptr+2) (C5.rounds A j).out u
  frame : u 3=(frameBase w n : ℤ)
  fields : ∀ f∈rootFields w n j, u (frameBase w n+f.1)=(f.2 : ℤ)
  guard : u 9=((n-j : ℕ) : ℤ)

theorem RoundState.transfer {n w} {A : RationalBasis n} {j u} (h : RoundState w A j u) :
    RoundState w A j (u.update ctl 1) := by
  have above := w.above
  obtain ⟨base,brkReg,top,brk,room,head,dim⟩ := h.header
  have old (i : ℕ) (ne : i≠256) : (u.update ctl 1) i=u i := by
    simpa only [show ctl=256 from rfl,Finsupp.update_apply,ite_eq_right ne]
  refine ⟨⟨(old 0 (by decide)).trans base,(old 1 (by decide)).trans brkReg,
    (old 2 (by decide)).trans top,(old 257 (by decide)).trans brk,room,
    (old _ (by omega)).trans head,(old _ (by omega)).trans dim⟩,?_ ,
    (old 3 (by decide)).trans h.frame,?_,(old 9 (by decide)).trans h.guard⟩
  · intro i k
    exact ⟨(old _ (by omega)).trans (h.basis i k).num,(old _ (by omega)).trans (h.basis i k).den⟩
  · intro f hf
    exact (old _ (by unfold frameBase; omega)).trans (h.fields f hf)

private theorem RoundState.safeGuard {n w} {A : RationalBasis n} {j u} (h : RoundState w A j u) :
    ctl<w.hi ∧ bits (u 9) ≤ (w.env 0).width := by
  have room := h.header.room
  have high := w.above
  have square := Nat.le_mul_self n
  unfold BasisPacket.length at room
  have nn : n-j ≤ w.hi := by nlinarith [Nat.sub_le n j]
  have wd := Nat.size_le_size nn
  refine ⟨by change 256<w.hi; omega,?_⟩
  rw [h.guard]
  change (n-j).size ≤ w.width+(max w.hi 0).size+2
  rw [Nat.max_zero]; omega

/-- The local allowances can draw on adjacent arithmetic fees. Only their
whole sum is compared with the frozen work. Each run keeps its actual k. -/
def Phase (w : Window) (text : Text) (P Q : Memory → Prop) (allowance : ℕ) : Prop :=
  ∀ u, P u → ∃ v k, Steps w text u v k ∧ k ≤ allowance ∧ SameOutside (footprint w) u v ∧ Q v

def loopAllowance (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 3
  | fuel+1,j => 1+f j+2+loopAllowance f fuel (j+1)

theorem roundsPath {n} (A : RationalBasis n) (w : Window) (queryText shortText : Text) (fees : ℕ → ℕ)
    (step : ∀ j : Fin n, Phase w (roundCode queryText shortText) (RoundState w A j.val)
      (RoundState w A (j.val+1)) (fees j.val)) (fuel j : ℕ) (left : j+fuel=n) :
    Phase w (.whilePos 9 (roundCode queryText shortText)) (RoundState w A j) (RoundState w A n)
      (loopAllowance fees fuel j) := by
  have ctlOwned : ctl∈footprint w := Finset.mem_union_left _ (by decide)
  induction fuel generalizing j with
  | zero =>
    have eq : j=n := by omega
    subst j
    intro u h
    obtain ⟨cap,width⟩ := h.safeGuard
    have off : ¬0<u 9 := by rw [h.guard]; simp
    exact ⟨_,3,Steps.whileDone off cap width,le_rfl,(SameOutside.refl _ u).update ctlOwned 1,h.transfer⟩
  | succ fuel ih =>
    intro u h
    have hj : j<n := by omega
    have on : 0<u 9 := by rw [h.guard]; exact_mod_cast Nat.sub_pos_of_lt hj
    obtain ⟨cap,width⟩ := h.safeGuard
    obtain ⟨v,k,first,b1,fr,hv⟩ := step ⟨j,hj⟩ u h
    obtain ⟨x,l,last,b2,fx,post⟩ := ih (j+1) (by omega) _ hv.transfer
    refine ⟨x,_,Steps.whileMore on cap width first last,?_,(fr.update ctlOwned 1).trans fx,post⟩
    change 1+k+2+l ≤ 1+fees j+2+loopAllowance fees fuel (j+1)
    change k ≤ fees j at b1
    omega

/-- Actual path from the represented request to the complete canonical
packet. Entry, loop-back, final unsuccessful guard and final suffix are all
charged exactly once in this composition. -/
theorem kernelPath {a : Input} (A : RationalBasis a.n) (w : Window) (queryText shortText : Text)
    (baseFee endFee : ℕ) (fees : ℕ → ℕ)
    (init : Phase w enter (fun u => holds ((Request.reduceBasis A).input w) u) (RoundState w A 0) baseFee)
    (roundP : ∀ j : Fin a.n, Phase w (roundCode queryText shortText) (RoundState w A j.val)
      (RoundState w A (j.val+1)) (fees j.val))
    (finish : Phase w (suffixPass SlideCalls.B SlideCalls.zeroSlot) (RoundState w A a.n)
      (PacketData w (wordsB (C5.runReduction A).out)) endFee)
    (pooled : baseFee+loopAllowance fees a.n 0+endFee ≤ (C5.runReduction A).work) :
    Phase w (kernel queryText shortText) (fun u => holds ((Request.reduceBasis A).input w) u)
      (PacketData w (wordsB (C5.runReduction A).out)) (C5.runReduction A).work := by
  intro u h
  obtain ⟨v,i,p,op,fr,hv⟩ := init u h
  obtain ⟨x,j,q,oq,fx,hx⟩ := roundsPath A w queryText shortText fees roundP a.n 0 (Nat.zero_add _) v hv
  obtain ⟨y,k,r,orr,fy,hy⟩ := finish x hx
  exact ⟨y,_,p.seq (q.seq (r.seq (Steps.skip w y))),by omega,(fr.trans fx).trans fy,hy⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
