import LinftySVP.Layered.Impl.Terminal.LoopBudget

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal

theorem invoice {x : ScanPacket} {d : Catalog x} {m : Memory} {b credit} {r : Reduction}
    (dom : x.req.domain r) (h : LiveData d b credit m) (active : Setup d m ∨ Pending d m) :
    ∃ (report : Bool) (fee : ℕ), 0 < fee ∧ fee ≤ Wcap x.a.n x.a.S ∧ m 4=1 ∧
      m (x.s+4)=(if report then 2 else 1) ∧ (report=true → m (x.s+8)=fee) ∧ (report=false → m (x.s+27)=fee) := by
  rcases active with set|pair
  · obtain ⟨first,head,tl,eq,ready,pos,bound⟩ := set
    let gr := GroupCount.front head.key (head::tl)
    let l := GroupCount.leftCount x.left.length gr
    let units := GroupCount.charge x.a.n gr.length l
    have live : 0 < units := by dsimp only [units,GroupCount.charge]; split <;> positivity
    have caps := x.req.listsFit_of_domain r dom
    change x.left.length ≤ Lcap x.a.n ∧ x.right.length ≤ Lcap x.a.n at caps
    have length := congrArg List.length eq; rw [List.length_drop,d.size] at length
    have fit : gr.length ≤ x.total := by change gr.length ≤ (head::tl).length at bound; omega
    have price := first_group_fits x.a.n x.a.S x.left.length x.right.length gr.length l caps.1 caps.2 pos fit
    have fw : units*x.fee ≤ Wcap x.a.n x.a.S := (Nat.le_add_left ..).trans price
    refine ⟨false,units*x.fee,Nat.mul_pos live x.fee_positive,fw,ready.active,ready.phase,?_⟩
    constructor
    · intro bad; cases bad
    · exact fun _ => ready.price
  · obtain ⟨g,a,_,_,_,_,_,_,_,_,addr,_⟩ := pair
    refine ⟨true,x.fee,x.fee_positive,x.fee_affordable,addr.active,?_,?_⟩
    · change m (x.s+4)=2; simpa only [a.spill] using addr.phase
    · exact ⟨fun _ => h.backing.slots (8,x.fee) (by simp [Catalog.fields]),fun bad => by cases bad⟩

theorem purse_empty (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (x : ScanPacket) (hc : s.available r x.req x.w)
    (sz : sized x.w x.a 8 x.req.payload) (fit : x.Fits) {d : Catalog x} {m : Memory} {b : Candidate x.a.B}
    (v : LiveData d b 0 m) (active : Setup d m ∨ Pending d m) :
    ∃ u k, FuelPath (firstBody s) m u k ∧ k ≤ x.loopFuel ∧ Stopped x u := by
  obtain ⟨mode,fee,positive,fw,on,phase,one,two⟩ := invoice hc.1.2.1 v active
  obtain ⟨room,top,ord⟩ := fit.spill_limit
  have split := fit.split
  have wallet : Wallet x.a x.w x.req x.areas.incumbent (wordsV b.val).length 0 m := by rw [vector_length]; exact v.wallet
  obtain ⟨u,k,body,cost,off,data⟩ := refused_iteration s own ad gd r sm x.a x.w x.req hc sz mode wallet (v.current fit) v.cap fw positive on
    (by change x.s+3 < x.areas.incumbent; omega) (by change x.areas.incumbent+(wordsV b.val).length ≤ x.c.ptr-1; rw [vector_length]; omega)
    fit.parent phase one two
  exact ⟨u,k,body,by unfold loopFuel; omega,off,b,-5,data⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
