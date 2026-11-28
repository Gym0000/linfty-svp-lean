import LinftySVP.Layered.Impl.Terminal.NextRow
import LinftySVP.Layered.Impl.Terminal.HeavyProbe
import LinftySVP.Layered.Impl.Terminal.Light

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Kit Termination
open private Machine.heavyRow Machine.lightRow Machine.nextRow Machine.pending from LinftySVP.Layered.Impl.Terminal.Next
open private difference_word from LinftySVP.Layered.Impl.Merge.Rank

structure Advanced (s i pos : ℕ) (m : Memory) : Prop where
  left : m 140=i
  savedLeft : m (s+24)=i
  rank : m 141=pos
  savedRank : m (s+25)=pos

private theorem advanced_back {s i rank : ℕ} {m : Memory} (h : Advanced s i rank m) (low : 257 < s) :
    Advanced s i rank (m.update ctl 1) := by
  obtain ⟨a,b,c,d⟩ := h
  constructor <;> simp (disch := omega) [Finsupp.update_apply,show ctl=256 by rfl,a,b,c,d] <;> (repeat' split) <;> omega

def rowEndWrites (s : ℕ) := ({156}:Finset ℕ) ∪ heavyProbeRegs ∪ advanceWrites s ∪ {ctl}

theorem light_exhausted {w : Window} {m : Memory} {s ix left end_ rank : ℕ}
    (spill : m 244=s) (one : m 241=1) (row : m 140=ix) (edge : m 151=left) (mode : m 145=1)
    (stop : m 152=end_) (pos : m 141=rank) (past : end_ ≤ rank) (lo : 257 < s) (room : s+25 < w.hi)
    (next : ix+1 ≤ w.hi) (lf : left ≤ w.hi) (rf : rank ≤ w.hi) :
    ∃ u, Steps w Machine.lightRow m u 12 ∧ SameOutside (rowEndWrites s) m u ∧ Advanced s (ix+1) left u := by
  let t := m.update 156 ((end_ : ℤ)-rank)
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have kw : addressBits rank ≤ (w.env 0).width := Merge.Rank.address_word w rf
  have ew : addressBits end_ ≤ (w.env 0).width := Merge.Rank.address_word w (past.trans rf)
  have step : Steps w (.atom (.sub 156 152 141)) m t 1 := by
    simpa [t,Named.Op.lower,bank,Op.eval,stop,pos] using Steps.atom (w := w) (m := m) (.sub (156 : Fin 256) 152 141)
      (by intro d h; cases h) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,stop,pos,kw,ew]; omega)
  have f : SameOutside {156} m t := (SameOutside.refl _ _).update (a := 156) (by simp) _
  obtain ⟨v,act,g,i,si,r,sr⟩ := advance_row (w := w) s ix left 1 ((f 244 (by decide)).trans spill) ((f 241 (by decide)).trans one)
    ((f 140 (by decide)).trans row) ((f 151 (by decide)).trans edge) ((f 145 (by decide)).trans mode) lo room next lf le_rfl
  have neg : ¬0 < t 156 := by simp [t]; omega
  have wid : bits (t 156) ≤ (w.env 0).width := by simp [t]; exact difference_word w (past.trans rf) rf
  have go (other : Text) := Steps.ifFalse (r := (156 : Fin 256)) (a := other) neg top wid act
  rw [Light.lightRow_text]
  refine ⟨_,step.seq (go _),((f.union_trans g).mono ?_).update (by simp [rowEndWrites]) 1,advanced_back (m := v) ⟨i,si,by simpa using r,by simpa using sr⟩ lo⟩
  intro i h; simp only [rowEndWrites,Finset.mem_union] at h ⊢; tauto

theorem heavy_exhausted {w : Window} {m : Memory} (s n C x counts ix left rank count : ℕ)
    (spill : m 244=s) (one : m 241=1) (mask : m 157=x) (pos : m 141=rank)
    (pitch : m (s+9)=C) (depth : m (s+37)=n) (array : m (s+16)=counts)
    (row : m 140=ix) (edge : m 151=left) (mode : m 145=0)
    (lo : 257 < s) (start : s+37 < counts) (xm : x < C) (cr : C ≤ w.hi) (nr : n ≤ w.hi)
    (rr : rank ≤ w.hi) (past : count ≤ rank) (room : counts+(n*C+(C-1-x)) < w.hi)
    (read : m (counts+(n*C+(C-1-x)))=(count : ℤ)) (next : ix+1 ≤ w.hi) (lf : left ≤ w.hi) :
    ∃ u, Steps w Machine.heavyRow m u 27 ∧ SameOutside (rowEndWrites s) m u ∧ Advanced s (ix+1) 0 u := by
  obtain ⟨head,f,_,_,flag,width⟩ := heavy_probe (w := w) s n C x counts rank count spill one mask pos pitch depth array
    lo start xm cr nr rr (past.trans rr) room read
  let t := evalBlock heavyProbe m
  obtain ⟨v,act,g,i,si,r,sr⟩ := advance_row (w := w) s ix left 0 ((f 244 (by decide)).trans spill) ((f 241 (by decide)).trans one)
    ((f 140 (by decide)).trans row) ((f 151 (by decide)).trans edge) ((f 145 (by decide)).trans mode) lo (by omega) next lf (by decide)
  have go (other : Text) := Steps.ifFalse (r := (162 : Fin 256)) (a := other) (by change ¬0 < t 162; change t 162=(count : ℤ)-rank at flag; omega)
    (by change 256 < w.hi; omega) width act
  refine ⟨_,head.seq ((go _).seq (Steps.skip w _)),((f.union_trans g).mono ?_).update (by simp [rowEndWrites]) 1,
      advanced_back (m := v) ⟨i,si,by simpa using r,by simpa using sr⟩ lo⟩
  intro i h; simp only [rowEndWrites,Finset.mem_union] at h ⊢; tauto

end LinftySVP.Layered.Main.Impl.Terminal.Seek
