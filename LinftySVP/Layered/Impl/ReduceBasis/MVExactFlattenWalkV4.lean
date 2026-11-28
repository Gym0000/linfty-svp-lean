import LinftySVP.Layered.Impl.ReduceBasis.MVExactChunkHistoryV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def walkWrites (fp dst endPos : ℕ) :=
  (itemHeadWrites fp ∪ {152,153,155,234,fp+77} ∪
    ({155,161,164,166} ∪ (SlideCount.scratch SlideCopy.ctr ∪ {140,141}))) ∪ Finset.Ico dst endPos

def walkFee : List Chunk → ℕ
  | [] => 3
  | c::cs => 3+itemFee c.queries.length+walkFee cs

private theorem walk_keep {fp start final floor limit u v} (fr : SameOutside (walkWrites fp start final) u v)
    (hf : 257 < fp) (lo : fp+96 ≤ floor) (hi : limit ≤ start) : AgreeOn floor limit v u := by
  intro i l r
  exact fr i (by simp [walkWrites,itemHeadWrites,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)

private theorem walk_state_ctl {fp next dst u} (h : SlideMemory.Known (flatState fp next dst) u)
    (hf : 257 < fp) : SlideMemory.Known (flatState fp next dst) (u.update ctl 1) := by
  have a : fp≠182 := by omega
  have b : fp≠178 := by omega
  have c : fp≠179 := by omega
  simpa (disch := omega) [flatState,SlideMemory.Known,reg,field,Finsupp.update_apply,show ctl=256 from rfl,a,b,c] using h

private theorem ctl_agrees {floor limit} (u : Memory) (high : 256 < floor) :
    AgreeOn floor limit (u.update ctl 1) u := by
  intro i l _
  simp [Finsupp.update_apply,show i≠ctl by change i≠256; omega]

private theorem item_part {fp dst n endPos} (cap : dst+5*n ≤ endPos) :
    itemWrites fp dst n ⊆ walkWrites fp dst endPos := by
  intro i h
  simp only [itemWrites,walkWrites,copySlotWrites,SlideCopy.area,Finset.mem_union] at h ⊢
  rcases h with ((a | (b | (c|d))) | e)
  · exact Or.inl (Or.inl (Or.inl a))
  · exact Or.inl (Or.inr (Or.inl b))
  · exact Or.inl (Or.inr (Or.inr c))
  · exact Or.inr ((Finset.Ico_subset_Ico le_rfl cap) d)
  · exact Or.inl (Or.inl (Or.inr e))

/-- Walk all linked groups, including empty groups and duplicated queries.
Only the committed portions of the old directory and payload cells are read. -/
theorem flatten_walk_uniform (fp floor limit : ℕ) (xs : List Chunk) (dst : ℕ)
    (hf : 257 < fp) (flo : fp+96 ≤ floor) (fresh : limit ≤ dst)
    (rooms : ∀ c∈xs, ChunkRoom floor limit c) :
    let endPos := dst+5*(chunkQueries xs).length
    Paid (.whilePos 234 (code ConditionProgram.flattenItem)) (walkWrites fp dst endPos)
      (fun u => SlideMemory.Known (flatState fp (firstNode xs) dst) u ∧ Chain floor limit xs u)
      (fun v => SlideMemory.Known (flatState fp 0 endPos) v ∧ DurableDir floor endPos dst (chunkQueries xs) v)
      (walkFee xs) := by
  induction xs generalizing dst with
  | nil =>
    dsimp only [chunkQueries,List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.add_zero,walkFee,firstNode]
    apply Paid.done (x := (0:ℤ)) (by decide) (fun u h => (scalar_holds ..).mp h.1.2.2.2.2.1)
      (by simp [walkWrites,SlideCount.scratch])
    intro u h
    exact ⟨walk_state_ctl h.1 hf,fun _ _ j => Fin.elim0 j⟩
  | cons c cs ih =>
    let mid := dst+5*c.queries.length
    let last := mid+5*(chunkQueries cs).length
    have len : dst+5*(chunkQueries (c::cs)).length=last := by
      simp [chunkQueries,last,mid,Nat.mul_add,Nat.add_assoc]
    rw [len]
    have room := rooms c (by simp)
    have restRooms (x : Chunk) (hx : x∈cs) := rooms x (by simp [hx])
    have bodyInc : itemWrites fp dst c.queries.length⊆walkWrites fp dst last :=
      item_part (by dsimp [last,mid]; omega)
    let Q (v : Memory) := SlideMemory.Known (flatState fp (firstNode cs) mid) v ∧ Chain floor limit cs v ∧
      DurableDir floor mid dst c.queries v
    have body : Paid (code ConditionProgram.flattenItem) (walkWrites fp dst last)
        (fun u => SlideMemory.Known (flatState fp (firstNode (c::cs)) dst) u ∧ Chain floor limit (c::cs) u)
        Q (itemFee c.queries.length) := by
      apply SlideInstall.keepPaid (flatten_item_durable fp floor limit dst (firstNode cs) c hf flo room fresh) bodyInc
      · intro u h; exact ⟨h.1,h.2.1,h.2.2.1⟩
      · intro u v h fr out
        exact ⟨out.1,Chain.keep h.2.2.2 restRooms (item_untouched fr flo hf fresh),out.2⟩
    have md : dst ≤ mid := Nat.le_add_right .. 
    have tailInc : walkWrites fp mid last ⊆ walkWrites fp dst last :=
      Finset.union_subset_union_right (Finset.Ico_subset_Ico md le_rfl)
    have paidTail : Paid (.whilePos 234 (code ConditionProgram.flattenItem)) (walkWrites fp dst last) Q
        (fun v => SlideMemory.Known (flatState fp 0 last) v ∧ DurableDir floor last dst (chunkQueries (c::cs)) v)
        (walkFee cs) := by
      apply SlideInstall.keepPaid (ih mid (fresh.trans md) restRooms) tailInc
      · intro u h; exact ⟨h.1,h.2.1⟩
      · intro u v h fr out
        exact ⟨out.1,DurableDir.append (DurableDir.keep h.2.2 (walk_keep fr hf flo le_rfl)) out.2 (Nat.le_add_right ..)⟩
    have pos := room.nodeStart
    apply Paid.more (x := (c.node:ℤ)) (by omega)
      (fun u h => (scalar_holds ..).mp h.1.2.2.2.2.1) (by simp [walkWrites,SlideCount.scratch])
      _ body paidTail
    intro u h
    exact ⟨walk_state_ctl h.1 hf,Chain.keep h.2.1 restRooms (ctl_agrees u (by omega)),
      DurableDir.keep h.2.2 (ctl_agrees u (by omega))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
