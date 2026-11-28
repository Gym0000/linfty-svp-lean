import LinftySVP.Layered.Impl.Amplify.Whole

/-! The whole C13 text from a represented entry: refinement and fuel. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls Compose

/-- Fuel of one round: staging, the two calls and the round end. -/
def roundFuel (a : Input) (ceiling : ℕ) (K : Input → ℕ) :=
  (8*len a+30+(ceiling+0))+((16*(a.n*a.n)+32*a.n+57+(K a+0))+(16*a.n+24))

theorem amplify_run (s : Image) (own : Installed s) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    {a : Input} {w : Window} (fr : Frame a w) {L : ℕ} (hL : s.limit ≤ L)
    (comp : Component (s.call .round s.basicText) (roundPort r sm a w) w L)
    (callU : s.CallAt r sm .roundUpdate) {K : Input → ℕ} (fin : UpdateFin s K) {F : HProp}
    (t : State) (hs : holds (localPre w a (levels a) (seeded a) ∗ F) t.mem) (live : t.halted = false) :
    Run w L (lowered s.amplifiedText) t (myLaw r a) (fun b u => holds (candidateRep w a b ∗ F) u)
      (startCost a+((R a)*(roundFuel a comp.certificate.ceiling K+3)+3+endCost a)) := by
  have pk : PacketData w (seeded a) t.mem := by
    obtain ⟨d,hd⟩ := holds_left hs
    exact packetData ⟨d,hd.2⟩
  have own₀ : holds (Owned w ∗ F) t.mem :=
    replaceSlice hs (fun _ h => packet_domain h.2) (SameOutside.refl _ _) ⟨t.mem,rfl⟩
  obtain ⟨u₁,k₁,p₁,hk₁,f₁,head₁⟩ := start_path fr pk
  have e : lowered s.amplifiedText = Stmt.seq (lowered roundsStart)
      (Stmt.seq (lowered (.whilePos 4 (body s))) (lowered roundsEnd)) := by
    rw [amplifiedText_eq,own.start,own.finish]; rfl
  rw [e]
  have first := (Run.path (L := L) p₁ t rfl live hk₁ (initial a.B a.valid)
    (post := fun v => Head a w 0 (initial a.B a.valid) v ∧ holds (Owned w ∗ F) v)
    ⟨head₁,owned_keep own₀ f₁⟩).mono hk₁
  refine Run.bind (f := fun b₀ => (loopLaw r a (R a) b₀).bind fun b => Comp.pay (endCost a) (Comp.pure b))
    first (fun y t₁ _ live₁ _ hp => ?_)
  obtain ⟨rfl,head₁',own₁⟩ := hp
  refine Run.bind (loop_run s own fr hL comp callU fin (R a) 0 (initial a.B a.valid) t₁ (by simp)
    head₁' own₁ le_rfl live₁) (fun b t₂ _ live₂ _ hp₂ => ?_)
  obtain ⟨head₂,own₂,inc₂⟩ := hp₂
  obtain ⟨u₃,k₃,p₃,hk₃,f₃,pk₃⟩ := end_path fr inc₂ head₂
  refine ((Run.path (L := L) p₃ t₂ rfl live₂ hk₃ b (post := fun v => holds (candidateRep w a b ∗ F) v)
    (replaceSlice own₂ (fun _ h => owned_domain h) f₃ pk₃.packet)).mono hk₃).weaken rfl
    (fun _ k hk => ⟨k,hk,le_rfl⟩) ?_
  rintro _ u _ ⟨rfl,h⟩
  exact h

end LinftySVP.Layered.Main.Impl.Amplify
