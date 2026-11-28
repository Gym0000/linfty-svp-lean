import LinftySVP.Layered.Impl.Amplify.Fuel

/-! C13 `Amplify`: independent repetition with a carried incumbent.

The owned text computes the child pointer and `X = (n+2)^n`, copies the
initial incumbent into the gap below the child page and runs `clog₂ X =
repetitions n` rounds. A round stages the parent's packet for C12, stages
`[1] ++ B ++ incumbent ++ returned` for the C2 update, keeps the result and
doubles `2^j`. The live words stay in the gap, an exact frame of both calls,
so the calls are used at the empty parked spill.

The certificate is the canonical execution of a uniform termination witness
of the frozen amplified text. The witness and the refinement at every
placement limit come from the same derivation, from the two frozen call
contracts of any one pair of selectors and a uniform fuel of the update call. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls Compose

/-- Entry memories of the amplify port. Neither selector occurs in it. -/
def Entry (a : Input) (w : Window) (m : Memory) : Prop :=
  ∃ _ : Unit, holds (localPre w a (treeDepth a.n+26) (seeded a)) m

/-- Every entry of the frozen amplified text returns within one common fuel. -/
def Terminates (s : Image) : Prop :=
  ∀ (a : Input) (w : Window), ∃ K, Halts Main.ctl (lowered s.amplifiedText) (Entry a w) K

/-- The witness, from the call contracts of any one pair of selectors. -/
theorem terminates (s : Image) (own : Installed s) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (callR : s.CallAt r sm .round) (callU : s.CallAt r sm .roundUpdate) {K : Input → ℕ}
    (fin : UpdateFin s K) : Terminates s := by
  intro a w
  by_cases fit : sized w a (levels a) (seeded a)
  · have fr : Frame a w := ⟨fit⟩
    obtain ⟨comp⟩ := round_comp s callR fr (L := s.limit) le_rfl
    refine ⟨startCost a+((R a)*(roundFuel a comp.certificate.ceiling K+3)+3+endCost a),
      fun st hs live => ?_⟩
    obtain ⟨_,hs⟩ := hs
    exact (amplify_run s own fr le_rfl comp callU fin st (by rw [sep_emp]; exact hs) live).2
  · refine ⟨0,fun st hs _ => ?_⟩
    obtain ⟨_,d,hd⟩ := hs
    exact (fit hd.1).elim

/-- The row of the certificate table: the canonical execution of the witness. -/
def certificate (s : Image) (t : Terminates s) : Kit.SlotCert s .amplify :=
  fun _ _ a w q _ => match q with
    | .amplify => ⟨canon (t a w).choose_spec,(t a w).choose,fun _ _ => le_rfl⟩

/-- The local contract, for callers which assemble their own call contract
of `.largeSolver` before the final table exists. -/
theorem codeRefines (s : Image) (own : Installed s) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (callR : s.CallAt r sm .round) (callU : s.CallAt r sm .roundUpdate) {K : Input → ℕ}
    (fin : UpdateFin s K) (t : Terminates s) :
    Kit.CodeRefines (s := s) (i := .amplify) (t := s.amplifiedText) (certificate s t) r sm := by
  intro a w q hc L hl
  cases q
  change Refines (canon (t a w).choose_spec) (fun _ : Unit => localPre w a (treeDepth a.n+26) (seeded a))
    (candidateRep w a) (readCandidate w a) (fun _ => amplified r a.B a.valid) (w.unit L) L (w.env L)
  apply Sim.toRefines
  · intro _ mem hm
    exact ⟨(),hm⟩
  · intro b mem hm
    exact Adapters.readCandidate_of_packet a w mem b (packet_unique w _ mem hm)
  · intro _ st F hs live
    have fit : sized w a (levels a) (seeded a) := by
      obtain ⟨d,hd⟩ := holds_left hs
      exact hd.1
    have fr : Frame a w := ⟨fit⟩
    obtain ⟨comp⟩ := round_comp s callR fr hl
    obtain ⟨value,larger⟩ := law_dominated r a
    exact (amplify_run s own fr hl comp callU fin st hs live).1.weaken value larger (fun _ _ _ h => h)

end LinftySVP.Layered.Main.Impl.Amplify
