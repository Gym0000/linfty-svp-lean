import LinftySVP.Layered.Impl.Terminal.CofactorPass

/-! The original packet, spill slots and all three matrices occupy disjoint
parts of the installed terminal arena on every available selector. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit Prime.Prepare
open private Machine.clearDen from LinftySVP.Layered.Impl.Terminal.Index

theorem arena_bounds {a : Input} {w : Window} {r : Reduction} {d : GridData a.n} {z xs ys b}
    (dom : (Request.terminal (a := a) d z xs ys b).domain r)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload) :
    let s := Frame.spill (.terminal (a := a) d z xs ys b) w
    let M := (Layout.areas s a.n xs.length ys.length).matrices
    CofactorPass.Arena a w s M ∧ w.ptr+2+2*(a.n*a.n) ≤ s ∧
      (Layout.areas s a.n xs.length ys.length).cofactors = CofactorPass.base M a.n := by
  intro s M
  let p := Request.terminal (a := a) d z xs ys b
  have bounded := p.listsFit_of_domain r dom
  have used := Machine.workspace_room a bounded.1 bounded.2
  have fit : s+8*page a.n a.S ≤ w.hi := size.1
  have raw : w.ptr+2+2*(a.n*a.n) ≤ s := by
    dsimp [s,Frame.spill]; rw [payload_length]; unfold fixedWords dataWords; nlinarith
  have lo : s+44 ≤ M := by
    dsimp only [M,Layout.areas,Machine.fixedSlots]
    generalize 2^a.n = pitch
    omega
  have finish := Layout.areas_end s a.n xs.length ys.length
  have co : (Layout.areas s a.n xs.length ys.length).cofactors = CofactorPass.base M a.n := by
    change M+a.n*a.n*3=M+3*(a.n*a.n); ring
  rw [co] at finish
  unfold CofactorPass.base at finish
  exact ⟨⟨by omega,lo,by omega,by omega⟩,raw,co⟩

def initialRegs := pivotRegs ∪ insert 185 (insert 245 Denominators.regs)
def firstWrites (s : ℕ) := initialRegs ∪ {s+40,s+41}

theorem fixed_after_scan {a : Input} {w : Window} {r : Reduction} {d : GridData a.n} {z xs ys b m}
    (pg : Page a w d z xs ys b m) (dom : (Request.terminal (a := a) d z xs ys b).domain r)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (width : bits (d.gamma.p : ℤ) ≤ (w.env 0).width) :
    let s := Frame.spill (.terminal (a := a) d z xs ys b) w
    let M := (Layout.areas s a.n xs.length ys.length).matrices
    Bootstrap.Restored s m →
    ∃ (j : Fin a.n) (u : Memory) (k : ℕ), pivot d.gamma.u=some j ∧
      Steps w (Machine.seqs firstParts) m u k ∧ k ≤ 7*(a.n*a.n)+7*a.n+54+30*d.gamma.p.size ∧
      SameOutside (firstWrites s) m u ∧ CofactorPass.Fixed a w s M j u ∧
      u (s+39)=(CofactorPass.base M a.n : ℤ) ∧ u (s+40)=(j.val : ℤ) ∧ u (s+41)=Nat.gcdA (d.gamma.u j) d.gamma.p := by
  intro s M rest
  obtain ⟨A,src,co⟩ := arena_bounds dom size
  change CofactorPass.Arena a w s M at A
  have lo := A.parent; have slots := A.slots; have cap := A.capacity; have above := w.above
  obtain ⟨j,v,k,hj,pvt,fuel,f,idx,jj,bz⟩ := pivot_path pg dom.1 (s := s) rfl rest (by omega) width
  have bank (i : ℕ) (small : i ≤ 256) (ne : i ∉ pivotRegs) := f i (by simp [pivotWrites,ne]; omega)
  have heap (i : ℕ) (hi : 256 < i) (a₀ : i≠s+40) (b₀ : i≠s+41) := f i (by
    have ne : i ∉ pivotRegs := fun h => by have := Finset.mem_Ico.mp (pivot_regs h); omega
    simp [pivotWrites,ne,a₀,b₀])
  have R : Bootstrap.Restored s v := ⟨(bank 240 (by decide) (by decide)).trans rest.zero,(bank 241 (by decide) (by decide)).trans rest.one,
    (bank 242 (by decide) (by decide)).trans rest.two,(bank 243 (by decide) (by decide)).trans rest.three,(bank 244 (by decide) (by decide)).trans rest.spill⟩
  have Mptr : m (s+36)=(M : ℤ) := pg.arena ⟨(36,178),M⟩ (by simp [M,s,Layout.areaBindings])
  have Cptr : m (s+39)=(CofactorPass.base M a.n : ℤ) := by
    rw [← co]; exact pg.arena ⟨(39,179),_⟩ (by simp [Layout.areaBindings])
  have dim : m (s+37)=(a.n : ℤ) := pg.wire ⟨(37,40),a.n⟩ (by simp [Layout.wireBindings])
  have Nraw : (pairs (entries a.B)).length=2*(a.n*a.n) := by rw [pairs_length,entries_length]
  have raw : Packet.Stored v (w.ptr+2) (pairs (entries a.B)) := fun i hi =>
    (heap _ (by omega) (by rw [Nraw] at hi; omega) (by rw [Nraw] at hi; omega)).trans ((original_tables pg.packet).1 i hi)
  have base := (bank 0 (by decide) (by decide)).trans pg.base
  have dn := (heap (s+37) (by omega) (by omega) (by omega)).trans dim
  obtain ⟨u,den,g,word⟩ := Denominators.clear_path raw base R dn ⟨by omega,by omega⟩ (by omega) size.2
  have last (i : ℕ) (hi : 256 < i) := g i (by simp [Denominators.regs,show ctl=256 by rfl]; omega)
  have run := Merge.Sequence.append (xs := pivotParts) (ys := [Machine.clearDen]) pvt (den.seq (Steps.skip w u))
  refine ⟨j,u,_,hj,run,by omega,(f.union_trans g).mono ?_,?_,
    (last _ (by omega)).trans ((heap _ (by omega) (by omega) (by omega)).trans Cptr),
    (last _ (by omega)).trans jj,(last _ (by omega)).trans bz⟩
  · intro i hi; simp only [firstWrites,initialRegs,pivotWrites,Finset.mem_union] at hi ⊢; tauto
  · exact ⟨fun i hi => (last _ (by omega)).trans (raw i hi),(g 0 (by decide)).trans base,
      ⟨(g 240 (by decide)).trans R.zero,(g 241 (by decide)).trans R.one,(g 242 (by decide)).trans R.two,
       (g 243 (by decide)).trans R.three,(g 244 (by decide)).trans R.spill⟩,
      (last _ (by omega)).trans ((heap _ (by omega) (by omega) (by omega)).trans Mptr),(last _ (by omega)).trans dn,
      (g 181 (by decide)).trans idx,word⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory
