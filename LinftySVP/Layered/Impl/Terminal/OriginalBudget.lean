import LinftySVP.Layered.Impl.Terminal.OriginalQuery
import LinftySVP.Layered.Impl.Terminal.BudgetInvoke
import LinftySVP.Layered.Impl.Terminal.Refused

/-! The actual first budget call consumes the fields obtained from the
nonempty original packet, returns live, and leaves the immutable input and
the parked incumbent in place. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit

theorem first_query_price (a : Input) (b : Candidate a.B) :
    8*(16+1+queryBound a b+guardCost+3) ≤ overhead a.n a.S := by
  let x := a.X
  have xp : 0 < x := a.positive
  have nx : a.n+1 ≤ x := by dsimp [x,Input.X]; omega
  have sx : a.S ≤ x := by dsimp [x,Input.X]; omega
  have xp128 : x ≤ x^128 := Nat.le_self_pow (by decide) x
  have sq : a.n*a.n ≤ x^128 := (Nat.mul_le_mul (show a.n ≤ x by omega) (by omega : a.n ≤ x)).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right xp (by decide))
  have hcap : 2^h a.n ≤ hMajor a.n := by exact_mod_cast two_pow_h_poly_bound a.n
  have major : hMajor a.n ≤ 10^52*x^128 := calc
    _ ≤ (8*32^14)*(2*x)^94 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 94)
    _ = (8*32^14*2^94)*x^94 := by simp only [mul_pow,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right xp (by decide))
  have height := (Nat.lt_two_pow_self (n := h a.n)).le.trans (hcap.trans major)
  have depth := (computedDepth_le_searchBound a.n).trans (Nat.mul_le_mul_left 304
    ((Nat.pow_le_pow_left nx 6).trans (Nat.pow_le_pow_right xp (by decide : 6 ≤ 128))))
  have onePow : 1 ≤ x^128 := Nat.one_le_pow _ _ xp
  simp only [queryBound,basis_length,vector_length,show guardCost=85 by decide] 
  change _ ≤ 10^60*x^128
  have eqn : 2*a.n*a.n=2*(a.n*a.n) := Nat.mul_assoc ..
  omega

private theorem packed {w xs m} (q : PacketData w xs m) : Packet.Stored m w.ptr ((xs.length : ℤ)::xs) := by
  intro i hi
  cases i with
  | zero => simpa using q.head
  | succ i =>
    have ok : i < xs.length := by simpa using hi
    change m (w.ptr+(i+1)) = xs[i]
    rw [show w.ptr+(i+1)=w.ptr+1+i by omega]
    exact q.word i ok

theorem original_invoke (s : Image) (own : Installed s) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (caller : s.CallAt r sm .reportBudget) (a : Input) (w : Window) (d : GridData a.n) (z : Vec a.n)
    (xs ys : List (Vec a.n)) (b : Candidate a.B) (hc : s.available r (.terminal d z xs ys b) w)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (L : ℕ) (limit : s.limit ≤ L) (st : State) (live : st.halted=false) (F : HProp)
    (frame : holds (CallSim.Owned w ∗ F) st.mem) (ready : Layout.GuardReady a w d z xs ys b st.mem) :
    let p := Request.terminal (a := a) d z xs ys b
    let c := childWindow p w (Site.spill p)
    let h := Frame.spill p w
    let best := (Layout.areas h a.n xs.length ys.length).incumbent
    let fee := (1+xs.length+ys.length)*overhead a.n a.S
    CallSim.SimAt w L (s.invoke .reportBudget (s.part .guard)) st (costed guardCost ())
      (fun _ u => Budget.ReturnState p w c best (2*a.n) (Wcap a.n a.S) fee st.mem u ∧
        u 3=1 ∧ u 25=0 ∧ holds (CallSim.Owned w ∗ F) u) := by
  intro p c h best fee
  have cap := p.listsFit_of_domain r hc.1.2.1
  have allowed : fee ≤ Wcap a.n a.S := first_reservation a.n a.S xs.length ys.length cap.1 cap.2
  have space := Machine.workspace_room a cap.1 cap.2
  have hi : h+8*page a.n a.S ≤ w.hi := by have := sz.1; dsimp [h,Frame.spill,p]; omega
  have cr : c.ptr=h+page a.n a.S := by simp [c,h,Frame.spill,childWindow,Window.atOffset,Site.spill,p]
  have bestRoom : best ≤ w.hi := by
    dsimp [best,Layout.areas,Layout.mat]
    have headSize : Machine.fixedSlots+(2+2*a.n*a.n+4*a.n) ≤ Machine.used a.n xs.length ys.length := by
      unfold Machine.used; omega
    rw [Nat.mul_assoc 2 a.n a.n] at headSize
    omega
  have nroom : 2*a.n ≤ w.hi := by have := (Packet.read ready.packet).room; omega
  have gap : h+3 < c.ptr-1 := by unfold Machine.used Machine.fixedSlots at space; omega
  have childRoom : c.ptr+4 ≤ w.hi := by unfold Machine.used Machine.fixedSlots at space; omega
  have bestWord := ready.arena ⟨(1,167),best⟩ (by simp [Layout.areaBindings,best,h,p])
  have vecWord := ready.wire ⟨(2,151),Layout.stride a.n⟩ (by simp [Layout.wireBindings])
  have actual := Budget.invoke s own r sm caller a w p hc sz (Wcap a.n a.S) fee best (2*a.n) L le_rfl allowed limit st
    live F frame gap childRoom bestRoom nroom ready.packet.base ready.packet.brkReg ready.packet.top ready.child ready.balance
    ready.amount (packed ready.packet) (cr.symm ▸ ready.prices.child) bestWord vecWord
  apply actual.weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩)
  intro _ _ _ ret
  exact ⟨ret.1,by simpa [Budget.flag,allowed] using ret.1.flagReg,
    by simpa [Budget.status,allowed] using ret.1.statusReg,ret.2⟩

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
