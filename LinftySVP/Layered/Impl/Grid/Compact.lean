import LinftySVP.Layered.Impl.Grid.PointerTypes

/-! Compact placement of the same matrix computation. All heap words
come from the original physical store. Only the two live pointers in
the register bank need adjustment. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.Compact
open Algorithm Structured Kit Model PointerTypes

def start {r a} (j : Call r a) := 258+j.payload.length+1
def window {r a} (j : Call r a) : Window :=
  ⟨258,start j+4*(a.n*a.n)+5*a.n,Bounds.budget a.n (payloadBits a)+2,by decide⟩
def shift (w : Window) := w.ptr-258

private def addr (d i : ℕ) := if i < 257 then i else i+d
private theorem inj (d : ℕ) : Function.Injective (addr d) := by
  intro i j h; unfold addr at h; split at h <;> split at h <;> omega

def memory {r a} (j : Call r a) (w : Window) (m : Memory) : Memory :=
  let x := Finsupp.comapDomain (addr (shift w)) m (inj _).injOn
  (x.update 183 (Layout.matrixBase (window j) a.n)).update 187 (start j)

theorem reg {r a} (j : Call r a) (w : Window) (m : Memory) (i : ℕ) (hi : i < 257)
    (ns : i ≠ 183) (nb : i ≠ 187) : memory j w m i=m i := by
  simp [memory,Finsupp.update_apply,nb,ns,Finsupp.comapDomain_apply,addr,hi]

theorem source {r a} (j : Call r a) (w : Window) (m : Memory) :
    memory j w m 183=Layout.matrixBase (window j) a.n := by simp [memory,Finsupp.update_apply]

theorem scratch {r a} (j : Call r a) (w : Window) (m : Memory) :
    memory j w m 187=start j := by simp [memory]

theorem heap {r a} (j : Call r a) (w : Window) (m : Memory) (i : ℕ) (high : 257 ≤ i) :
    memory j w m i=m (i+shift w) := by
  simp [memory,Finsupp.update_apply,show i≠187 by omega,show i≠183 by omega,Finsupp.comapDomain_apply,
    addr,show ¬ i < 257 by omega]

theorem shiftedSource {r a} (j : Call r a) (w : Window) :
    Layout.matrixBase (window j) a.n+shift w=Layout.matrixBase w a.n := by
  have := w.above
  unfold Layout.matrixBase Layout.gammaBase shift window
  dsimp
  omega

theorem shiftedStart {r a} (j : Call r a) (w : Window) :
    start j+shift w=Layout.scratch w a.B j.mode j.data := by
  have := w.above
  unfold start shift Layout.scratch Call.payload
  omega

theorem geometry {r a} (j : Call r a) (w : Window) (m : Memory) (s : MatrixCore.Input j w m) :
    Layout.matrixBase (window j) a.n+2*a.n*a.n+2 ≤ start j := by
  have eq := shiftedSource j w
  have e' := shiftedStart j w
  have cap := (Headers.geometry s.packet).1
  unfold Layout.scaleBase at cap
  omega

theorem data {r a} (j : Call r a) (w : Window) (m : Memory) (s : MatrixCore.Input j w m) :
    Layout.Read (memory j w m) (Layout.matrixBase (window j) a.n) (Gamma.InputSize.fractionWords j.data.gamma.basis) := by
  intro i hi
  have high : 257 ≤ Layout.matrixBase (window j) a.n := by unfold Layout.matrixBase Layout.gammaBase window; dsimp; omega
  rw [heap j w _ _ (by omega),Nat.add_right_comm,shiftedSource]
  exact (Layout.read a.B j.data s.packet).basis i hi

def entry : Env := [(183,.pointer),(187,.pointer),(176,.positive),(177,.positive),(175,.zero),
  (178,.natural),(179,.natural),(185,.natural),(186,.word)]

theorem represents {r a} (j : Call r a) (w : Window) (m : Memory) (s : MatrixCore.Input j w m) :
    Rep (shift w) entry (memory j w m) m := by
  have z := s.fields
  refine ⟨fun i hi => ?_,fun i h => (heap j w m i h).symm⟩
  have lower : 257 ≤ Layout.matrixBase (window j) a.n := by
    unfold Layout.matrixBase Layout.gammaBase window; dsimp; omega
  have rb := shiftedStart j w
  by_cases p : i=183
  · subst i; change m 183=memory j w m 183+shift w ∧ 257 ≤ memory j w m 183
    rw [source,z.reduced,←(shiftedSource j w),Nat.cast_add]; exact ⟨rfl,by exact_mod_cast lower⟩
  by_cases q : i=187
  · subst i; change m 187=memory j w m 187+shift w ∧ 257 ≤ memory j w m 187
    rw [scratch,z.start,←rb,Nat.cast_add]; exact ⟨rfl,by exact_mod_cast (by (unfold start; omega))⟩
  rw [reg j w m i hi p q]
  simp only [entry,PointerTypes.get,if_neg p,if_neg q]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · subst i; exact ⟨rfl,by rw [z.one]; decide⟩
  · subst i; exact ⟨rfl,by rw [z.two]; decide⟩
  · subst i; exact ⟨rfl,z.zero⟩
  · subst i; exact ⟨rfl,by rw [z.dim]; positivity⟩
  · subst i; exact ⟨rfl,by rw [z.square]; positivity⟩
  · subst i; exact ⟨rfl,by rw [s.den]; positivity⟩
  · rfl
  · trivial

end LinftySVP.Layered.Main.Impl.Grid.Compact
