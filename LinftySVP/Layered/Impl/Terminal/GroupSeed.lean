import LinftySVP.Layered.Impl.Terminal.PortState

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal Seek Heavy.Builder

theorem group_seed {x : ScanPacket} (d : Catalog x) {m : Memory} {b : Candidate x.a.B} {credit : ℕ} (state : LiveData d b credit m)
    (fit : x.Fits) (first : ℕ) (head : Radix.Record) (tl : List Radix.Record) (at_ : d.stream.drop first=head::tl) :
    let run := GroupCount.front head.key (head::tl)
    GroupCount.Ready x.s x.a.n first run.length (GroupCount.leftCount x.left.length run) x.fee m →
      ∃ g : View x, Attached d g ∧ g.Inputs m ∧ m (x.s+20)=g.stop ∧ g.light=decide (run.length ≤ Search.Terminal.threshold x.a.n) := by
  intro run ready
  let gr := GroupCount.front head.key (d.stream.drop first)
  have same : gr=run := by dsimp only [gr,run]; rw [at_]
  have grp := group_rows d.keys d.masks first head.key state.backing.sorted state.backing.masks
  obtain ⟨ls,rs,nl,nr,how,len,ids,actual⟩ := grp
  change GroupCount.leftCount x.left.length gr=ls.length at how
  change gr.length=ls.length+rs.length at len
  have total := d.size
  have headLen := congrArg List.length at_
  simp only [List.length_drop,List.length_cons,total] at headLen
  have pref : gr <+: d.stream.drop first := List.takeWhile_prefix _
  have span := pref.length_le; rw [List.length_drop,total] at span
  have slice : first+ls.length+rs.length ≤ x.total := by omega
  have size := nr.length_le_card
  rw [Fintype.card_fin] at size
  let a := originalArena x.w x.s x.a.n x.left.length x.right.length (first+ls.length) rs.length d.src fit.low d.buffer slice size fit.arena
  let p := originalPage x.w x.s x.a.n x.left.length x.right.length (first+ls.length) rs.length d.src fit.low d.buffer slice size fit.arena
  let lclass := fun i : Fin x.left.length => d.masks ⟨i.val,i.isLt.trans_le (Nat.le_add_right ..)⟩
  let g : View x := ⟨first,ls,rs,nr,a,p,rfl,rfl,x.leftBase,x.rightBase,2*x.a.n,fit.width,fit.rowsL,fit.rowsR,
    lclass,rightKey d.masks,decide (run.length ≤ Search.Terminal.threshold x.a.n)⟩
  have leftLen : GroupCount.leftCount x.left.length run=ls.length := same ▸ how
  have groupLen : run.length=ls.length+rs.length := same ▸ len
  have endL : m (x.s+22)=((first+ls.length : ℕ):ℤ) := by simpa only [leftLen] using ready.group_.leftEnd
  have endR : m (x.s+23)=((first+ls.length+rs.length : ℕ):ℤ) := by simpa only [groupLen,Nat.add_assoc] using ready.group_.exit_
  have next : m (x.s+20)=(g.stop : ℤ) := by
    change m (x.s+20)=((first+ls.length+rs.length : ℕ):ℤ); simpa only [groupLen,Nat.add_assoc] using ready.group_.next
  have fixed (slot value : ℕ) (mem : (slot,value) ∈ d.fields) := state.backing.slots _ mem
  have seed : g.Inputs m := by
    refine ⟨?_,ready.group_.start,?_,fixed 12 _ (by simp [Catalog.fields]),fixed 13 _ (by simp [Catalog.fields]),state.wallet.sizeReg,
      ids,fun i => state.backing.masks ⟨i.val,i.isLt.trans_le (Nat.le_add_right ..)⟩,actual x.w a rfl rfl rfl⟩
    · intro e he
      change e ∈ [(9,2^x.a.n),(16,x.areas.counts),(22,first+ls.length),(23,first+ls.length+rs.length),(14,d.src),(15,x.areas.masks),
        (17,x.areas.offsets),(10,x.left.length),(18,x.areas.ids),(19,x.areas.links),(37,x.a.n)] at he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | exact endL | exact endR | apply fixed <;> simp [Catalog.fields]
    · change m (x.s+26) = ((if decide (run.length ≤ Search.Terminal.threshold x.a.n) then 1 else 0 : ℕ):ℤ)
      split <;> rename_i h
      · have yes := of_decide_eq_true h; simpa [yes] using ready.light
      · have no : ¬ run.length ≤ Search.Terminal.threshold x.a.n := by simpa using h
        simpa [no] using ready.light
  exact ⟨g,⟨rfl,rfl,rfl,rfl,rfl,rfl,slice,fit.tableEnd⟩,seed,next,rfl⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
