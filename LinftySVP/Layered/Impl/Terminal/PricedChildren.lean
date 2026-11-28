import LinftySVP.Layered.Impl.Terminal.PricedSite
import LinftySVP.Layered.Impl.Terminal.CandidateHalts
import LinftySVP.Layered.Impl.Terminal.BudgetReturn

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Structured Model Kit Merge
open scoped Classical
open private Guard.run Guard.words Guard.reply from LinftySVP.Layered.Impl.Guard
open private Candidate.update_path Candidate.update_fuel_paid Candidate.selectedWords Candidate.accepted from LinftySVP.Layered.Impl.Candidate

theorem checked_update (a : Input) (c : Window) (b : Candidate a.B) (v : Vec a.n) (m : Memory)
    (size : sized c a 2 (Request.update b v).payload) (data : PacketData c (Request.update b v).payload m)
    (bound : (Request.update b v).widthOK) :
    ∃ u k, Steps c Candidate.code m u k ∧ k ≤ overhead a.n a.S ∧ SameOutside (footprint c) m u ∧
      PacketData c (wordsV (Model.update b v).val) u := by
  obtain ⟨u,k,run,cost,frame,out⟩ := Candidate.update_path Candidate.IntegerPreimage.kernel a c b v m size data bound
  have eq : wordsV (Model.update b v).val=Candidate.selectedWords a b v := by
    unfold Candidate.selectedWords Candidate.accepted
    have h := Candidate.update_words_if a b v
    by_cases condition : infNorm v < infNorm b.val ∧ v≠0 ∧ v ∈ lattice a.B
    · simpa only [ite_eq_left condition] using h
    · simpa only [ite_eq_right condition] using h
  exact ⟨u,k,run,cost.trans (Candidate.update_fuel_paid _),frame,eq.symm ▸ out⟩

theorem update_site (s : Image) (ad : Adapters.Installed s) (cand : s.part .candidate=Candidate.code) (a : Input)
    (w c : Window) (b : Candidate a.B) (v : Vec a.n) {m : Memory} (high : 258 < c.ptr)
    (parent : w.ptr ≤ c.ptr) (room : c.ptr < w.hi) (top : c.hi=w.hi) (word : c.width=w.width)
    (stage : Update.Staged w c (Request.update b v).payload m) (size : sized c a 2 (Request.update b v).payload)
    (bound : (Request.update b v).widthOK) :
    ∃ u k, Steps w (s.call .reportUpdate (s.part .candidate)) m u k ∧ k ≤ enterOps+overhead a.n a.S+leaveOps ∧
      SameOutside (footprint c) m u ∧ u 0=w.ptr ∧ u 1=257 ∧ u 2=c.hi ∧ Packet.Stored u (c.ptr+1) (wordsV (Model.update b v).val) := by
  obtain ⟨u,k,run,cost,f,out⟩ := checked_update a c b v _ size stage.data bound
  obtain ⟨t,j,call,pay,rest⟩ := priced_site s ad .reportUpdate stage.child stage.zero stage.link high parent room top word run f out (by intro bad; cases bad)
  rw [cand]
  exact ⟨t,j,call,by omega,rest⟩

theorem guard_site (s : Image) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code) {w c : Window} {left fee : ℕ}
    {m : Memory} (stage : Budget.Staged w c left fee m) (high : 258 < c.ptr) (parent : w.ptr ≤ c.ptr)
    (room : c.ptr+2 < w.hi) (top : c.hi=w.hi) (word : c.width=w.width) (wide : 10 ≤ (c.env 0).width)
    (lw : bits (left : ℤ) ≤ (c.env 0).width) (fw : bits (fee : ℤ) ≤ (c.env 0).width) :
    ∃ u k, Steps w (s.call .reportBudget (s.part .guard)) m u k ∧ k ≤ enterOps+24+leaveOps ∧
      SameOutside (footprint c) m u ∧ u 0=w.ptr ∧ u 1=257 ∧ u 2=c.hi ∧ u (c.ptr+1)=Budget.status left fee ∧
        (fee ≤ left → u (c.ptr+2)=((left-fee : ℕ):ℤ)) := by
  obtain ⟨u,k,run,cost,f,out⟩ := Guard.run c false left fee _ stage.data lw fw wide
  have size (p : ℕ) (h : p ≤ w.hi) : bits (p : ℤ) ≤ (w.env 0).width := Rank.address_word w h
  have sameTag : u (c.ptr+1)=Budget.status left fee := by
    by_cases enough : fee ≤ left
    · simpa [Guard.reply,Budget.status,enough] using out.word 0 (by simp [Guard.reply,enough])
    · simpa [Guard.reply,Budget.status,enough] using out.word 0 (by simp [Guard.reply,enough])
  have tag : bits (u (c.ptr+1)) ≤ (w.env 0).width := by
    rw [sameTag]; unfold Budget.status; split
    · exact Nat.zero_le _
    · exact size 5 (by omega)
  obtain ⟨t,j,call,pay,g,base,br,cap,reply⟩ := priced_site s ad .reportBudget stage.child stage.zero stage.link high parent (by omega)
    top word run f out (fun _ => ⟨by omega,tag⟩)
  rw [gd]
  refine ⟨t,j,call,by omega,g,base,br,cap,?_,?_⟩
  · by_cases enough : fee ≤ left <;> simpa [Guard.reply,Budget.status,enough] using reply 0 (by simp [Guard.reply,enough])
  · intro enough; simpa [Guard.reply,enough,Nat.add_assoc] using reply 1 (by simp [Guard.reply,enough])

end LinftySVP.Layered.Main.Impl.Terminal
