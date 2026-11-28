import LinftySVP.Layered.Impl.Terminal.SetupIteration
import LinftySVP.Layered.Impl.Terminal.PaidIteration
import LinftySVP.Layered.Impl.Terminal.EmptyPurse

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory

theorem active_credit {x : ScanPacket} {d : Catalog x} {m : Memory} (h : Active d m) : (m (x.s+3)).toNat ≤ Wcap x.a.n x.a.S := by
  obtain ⟨_,b,st,_⟩ := h
  change (m (Frame.spill x.req x.w+3)).toNat ≤ _
  rw [st.wallet.balance,Int.toNat_natCast]; exact st.cap

theorem step_general (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (cand : s.part .candidate=Candidate.code) (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket)
    (hc : s.available r x.req x.w) (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) (d : Catalog x)
    (m : Memory) (active : Active d m) :
    ∃ u k, FuelPath (firstBody s) m u k ∧ k ≤ x.loopFuel ∧
      ((u 4=0 ∧ ∃ (tag : ℤ) (ws : List ℤ), ws.length=2*x.a.n ∧ End.Input x.w x.areas.incumbent ws tag u) ∨
        (Active d (u.update ctl 1) ∧ ((u.update ctl 1) (x.s+3)).toNat < (m (x.s+3)).toNat)) := by
  obtain ⟨b,credit,state,mode⟩ := active
  have stop {u : Memory} (done_ : Stopped x u) : u 4=0 ∧ ∃ (tag : ℤ) (ws : List ℤ),
      ws.length=2*x.a.n ∧ End.Input x.w x.areas.incumbent ws tag u := by
    obtain ⟨off,answer,tag,data⟩ := done_
    exact ⟨off,tag,wordsV answer.val,vector_length _,data⟩
  by_cases empty : credit=0
  · subst credit
    obtain ⟨u,k,run,cost,done_⟩ := purse_empty s own ad gd r sm x hc sz fit state mode
    exact ⟨u,k,run,cost,Or.inl (stop done_)⟩
  · have once : ∃ fee, 0 < fee ∧ ∃ u k, FuelPath (firstBody s) m u k ∧ k ≤ x.loopFuel ∧ Decision d (credit-fee) u := by
      rcases mode with setup|pending
      · exact setup_step s own ad gd r sm x hc sz fit state setup
      · exact ⟨x.fee,x.fee_positive,pair_step s own ad gd cand r sm x hc sz fit state pending⟩
    obtain ⟨fee,pos,u,k,body,cost,done_|⟨live,read⟩⟩ := once
    · exact ⟨u,k,body,cost,Or.inl (stop done_)⟩
    · have low := fit.low
      have eqn : (u.update ctl 1) (x.s+3)=((credit-fee : ℕ):ℤ) := by
        simpa [Finsupp.update_apply,show ctl=256 by rfl,show x.s+3≠256 by omega] using read
      have before : m (x.s+3)=(credit : ℤ) := state.wallet.balance
      exact ⟨u,k,body,cost,Or.inr ⟨active_control fit live,by rw [eqn,before,Int.toNat_natCast,Int.toNat_natCast]; omega⟩⟩

theorem all_iterations (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (cand : s.part .candidate=Candidate.code) (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket)
    (hc : s.available r x.req x.w) (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) {d : Catalog x} {m : Memory}
    (active : Active d m) :
    ∃ (u : Memory) (k : ℕ) (tag : ℤ) (ws : List ℤ), FuelPath (.whilePos 4 (firstBody s)) m u k ∧
      k ≤ (Wcap x.a.n x.a.S+1)*(x.loopFuel+3)+3 ∧ ws.length=2*x.a.n ∧ End.Input x.w x.areas.incumbent ws tag u := by
  have lower := fit.low; have space := fit.spill_limit.1
  obtain ⟨u,k,tag,ws,run,b,sz_,stop⟩ := debit_loop s x.w x.s x.areas.incumbent (2*x.a.n) x.loopFuel (by omega)
    (Active d) (fun m h => by rw [active_flag h]; decide) (step_general s own ad gd cand r sm x hc sz fit d) active
  have bound := Nat.mul_le_mul_right (x.loopFuel+3) (Nat.add_le_add_right (active_credit active) 1)
  exact ⟨u,k,tag,ws,run,by omega,sz_,stop⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
