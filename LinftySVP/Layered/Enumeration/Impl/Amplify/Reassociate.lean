import LinftySVP.Layered.Enumeration.Impl.Amplify.Simulation

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Basic Main.Impl.Compose

theorem usim_same_fragment {w : Window} {L : ℕ} {a b : Stmt} {P : Memory → Prop}
    {α : Type} {m : Comp α} {Q : α → Memory → Prop}
    (r : USim w L a P m Q)
    (same : ∀ pc, fragment ctl a pc = fragment ctl b pc) :
    USim w L b P m Q := by
  obtain ⟨K,hK⟩ := r
  have size : a.size = b.size := by
    simpa only [fragment_length] using congrArg List.length (same 0)
  have transport {s : State} {law : PMF (ℕ × State)} {k : ℕ} (f : StopsWithin ctl a s law k) :
      StopsWithin ctl b s law k :=
    ⟨f.live,f.within,fun z hz => by rw [← size]; exact f.return_pc z hz,f.running,
      fun prog fuel placed hf => f.correct prog fuel (by simpa only [same] using placed) hf⟩
  refine ⟨K,fun s hs live => ?_⟩
  obtain ⟨sim,bd⟩ := hK s hs live
  obtain ⟨law,stop,val,post,time,pref⟩ := sim
  obtain ⟨c,stop⟩ := stop
  obtain ⟨law',bd⟩ := bd
  refine ⟨⟨law,⟨c,transport stop⟩,val,post,?_,?_⟩,⟨law',transport bd⟩⟩
  · simpa only [size] using time
  · intro prog place enough cells width hc hw
    exact pref prog (by simpa only [same] using place) (by simpa only [size] using enough) cells width hc hw

end LinftySVP.Layered.Enumeration.Impl.Amplify
