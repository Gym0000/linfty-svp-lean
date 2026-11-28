import LinftySVP.Layered.Enumeration.Impl.Collect.FindColumn
import LinftySVP.Layered.Enumeration.Impl.Collect.SeedKey

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf
open Main.Impl.Leaf.Copy (Stored)
open Implementation (rationalInfNorm)
open scoped Classical
open private Candidate.vector_coordinates from LinftySVP.Layered.Impl.Candidate

def seedBefore (a : Input) : List ℤ := [0] ++ ctx a

private theorem seedReadback {p : Prices} {a : Input} {w : Window} {m : Memory}
    (data : PacketData w (seedPayload p a) m) :
    Stored m (w.ptr+2) (wordsB a.B) ∧
    Stored m (w.ptr+1+(seedBefore a).length) (wordsV (seedVec a)) ∧
    Stored m (payloadEnd w (seedPayload p a)-6) (p.handle a) := by
  have afterMode : Stored m (w.ptr+2) (seeded a ++ p.handle a) := stored_right (xs := [0]) data.word
  have hEq : seedPayload p a = (seedBefore a++wordsV (seedVec a))++p.handle a := by
    simp [seedPayload,seedBefore,seeded,seedVec,List.append_assoc]
  have byParts : Stored m (w.ptr+1) ((seedBefore a++wordsV (seedVec a))++p.handle a) := hEq ▸ data.word
  have e : payloadEnd w (seedPayload p a)-6 = w.ptr+1+(seedBefore a++wordsV (seedVec a)).length := by
    have hs : (seedPayload p a).length = (seedBefore a++wordsV (seedVec a)).length+6 := by
      simp [seedPayload,seedBefore,seeded,seedVec,Amplify.handle_length,List.append_assoc]; omega
    unfold payloadEnd; omega
  exact ⟨stored_left (ys := configWords (parameters a.B a.valid.1)++wordsV (seedVec a)++p.handle a)
      (by simpa only [seeded,ctx,seedVec,List.append_assoc] using afterMode),
    stored_right (xs := seedBefore a) (stored_left byParts),
    e.symm ▸ stored_right (xs := seedBefore a++wordsV (seedVec a)) byParts⟩

private theorem seedBound (p : Prices) (a : Input) (cover : Covers p needCandidate) :
    18*a.n*a.n+61*a.n+140 ≤ p.callback.atInput a-6 := by
  have nd : a.n ≤ a.X := by unfold Input.X; omega
  have dim := nd.trans (Nat.le_self_pow (n := 2) (by decide) a.X)
  have prod : a.n*a.n ≤ a.X^2 := by simpa [pow_two] using Nat.mul_le_mul nd nd
  have cb : 10001*a.X^2 ≤ p.callback.atInput a := cover a
  have positive : 1 ≤ a.X^2 := Nat.one_le_pow _ _ a.positive
  rw [Nat.mul_assoc]; omega

def SeedJournalSteps : Prop :=
  ∀ (p : Prices) (a : Input) (w : Window) (m : Memory),
    w.hi ≤ (rootWindow a).hi →
    PacketData w (seedPayload p a) m →
    ParentRegisters p a w (seedPayload p a) m →
    ∀ col : Fin a.n, seedVec a = (column a.B a.valid col).val → m 128 = col.val →
    m 23 = (rationalInfNorm (seedVec a)).num → m 24 = (rationalInfNorm (seedVec a)).den →
    ∃ t v t' z k, Steps (p.window a) (block seedHeader) m t 8 ∧
      Steps (p.window a) (copyFrom 116 119 114) t v (16*a.n+7) ∧
      Steps (p.window a) (block seedKeyStart) v t' 3 ∧
      Steps (p.window a) (.whilePos 129 seedKeyItem) t' z k ∧ k ≤ 12*a.n+3 ∧
      SameOutside (candidateCells p a w) m z ∧ PacketData w (seedPayload p a) z ∧
      Stored z (p.logBase a) (Small.journalWords a (.seed a))

private theorem seedRecord_path {p : Prices} {a : Input} {w : Window} {m : Memory}
    (write : SeedJournalSteps)
    (hi : w.hi ≤ (rootWindow a).hi)
    (pk : PacketData w (seedPayload p a) m)
    (r : ParentRegisters p a w (seedPayload p a) m)
    (col : Fin a.n) (hit : seedVec a = (column a.B a.valid col).val) (index : m 128 = col.val)
    (num : m 23 = (rationalInfNorm (seedVec a)).num) (den : m 24 = (rationalInfNorm (seedVec a)).den) :
    Path (p.window a) (candidateCells p a w)
      (.seq (block seedHeader) (.seq (copyFrom 116 119 114)
        (.seq (block seedKeyStart) (.seq (.whilePos 129 seedKeyItem) (Amplify.returnHandle 6))))) m
      (28*a.n+86) (fun u => PacketData w (p.handle a) u ∧
        Stored u (p.logBase a) (Small.journalWords a (.seed a))) := by
  let xs := seedPayload p a
  have above := w.above; have rootLog : (rootWindow a).hi ≤ p.logBase a := Nat.le_add_right _ _
  obtain ⟨t,v,t',z,k,head,copy,keyInit,keyLoop,paid,frame,parked,log⟩ :=
    write p a w m hi pk r col hit index num den
  have room : w.ptr+xs.length+1 ≤ w.hi := parked.room
  have len : xs.length = (seedBefore a).length+2*a.n+6 := by
    simp [xs,seedPayload,seedBefore,seeded,Amplify.handle_length,vectorLength]; omega
  obtain ⟨u,close,fu,packet⟩ := Amplify.returnHandle_path (parent := xs) (rewind := 6) hi
    parked.base parked.brkReg parked.top parked.head (by omega) (by decide)
    (by omega) (by omega) (seedReadback parked).2.2
  exact ⟨u,8+((16*a.n+7)+(3+(k+65))),head.seq (copy.seq (keyInit.seq (keyLoop.seq close))),
    by omega,frame.trans (fu.mono Finset.subset_union_left),packet,
    stored_stable log fu (by intro i h; simp [footprint]; omega)⟩

theorem seedStepsOfJournal (write : SeedJournalSteps) (s : Image)
    (cover : Covers s.prices needCandidate) : SeedSteps s := by
  intro a w m hi _ pk
  let p := s.prices; let parent := seedPayload p a; let x := seedVec a
  let b := w.ptr+3; let c := w.ptr+1+(seedBefore a).length
  have eq : (seedBefore a++wordsV x)++p.handle a = parent := by
    simp [seedBefore,seedPayload,seeded,x,seedVec,parent,List.append_assoc]
  have wp := w.above; have room : w.ptr+parent.length+1 ≤ w.hi := pk.room
  have high : w.hi ≤ (p.window a).hi := globalHi p a hi
  have len : parent.length = (seedBefore a).length+2*a.n+6 := by
    rw [← eq]; simp only [List.length_append,vectorLength,Amplify.handle_length]
  have matRoom : b+2*a.n+a.n*(2*a.n) ≤ (p.window a).hi := by
    have basis : (wordsB a.B).length+1 ≤ (seedBefore a).length := by
      simp only [seedBefore,ctx,List.length_append,List.length_cons,List.length_nil]; omega
    rw [basisLength] at basis
    have dim : a.n*(2*a.n) = 2*(a.n*a.n) := by ring
    dsimp [b]; omega
  have vecRoom : c+2*a.n ≤ (p.window a).hi := by dsimp [c]; omega
  have index : payloadEnd w parent-6-2*a.n = c := by unfold payloadEnd c; omega
  have vx : WordBound a (wordsV x) := fun _ hz => seeded_bits a (List.mem_append_right _ hz)
  have pk' : PacketData w ((seedBefore a++wordsV x)++p.handle a) m := eq.symm ▸ (pk : PacketData w parent m)
  obtain ⟨t,k,begin,hk,ft,tpacket,tregs⟩ := parentLayout_path (seedBefore a) x hi pk'
  rw [eq] at tpacket tregs
  have r116 : t 116 = c := tregs.vectorAt.trans (congrArg Int.ofNat index)
  obtain ⟨mat,vec,_⟩ := seedReadback tpacket
  have vector : ColumnWords t c 2 x := fun i => by
    simpa [List.getElem_ofFn] using Candidate.vector_coordinates x vec i.val (by simp)
  obtain ⟨u,j,find,hj,fu,col,hit,ci⟩ := findSeedColumn_path (p := p) (b := b) (c := c)
    ⟨by dsimp [b]; omega,by dsimp [c]; omega⟩ ⟨matRoom,vecRoom⟩ tregs.one tregs.two tregs.zero
    tregs.vecLen tregs.handleDim r116 tregs.basisAt (columnWords_of_basis mat) vector
  have r (i : ℕ) (h : i < 126 ∨ i = 141 ∨ i = 142) : u i = t i := fu i (by simp [findWrites]; omega)
  obtain ⟨z,l,norm,hl,fz,num,den⟩ := normFrom_path (p := p) 116 (by decide) x
    (by dsimp [c]; omega) vecRoom ((r 116 (by omega)).trans r116)
    ((r 7 (by omega)).trans tregs.dim) ((r 4 (by omega)).trans tregs.one)
    ((r 5 (by omega)).trans tregs.zero) ((r 6 (by omega)).trans tregs.two)
    (stored_stable vec fu (by intro i h; simp [findWrites]; omega)) vx
  have fp : Finset.range 258 ⊆ candidateCells p a w := (bankSubset w).trans Finset.subset_union_left
  have zpacket : PacketData w parent z :=
    packet_stable (packet_stable tpacket fu (by intro i h; simp [findWrites]; omega))
      fz (by intro i h; simp [normWrites]; omega)
  have zr : ParentRegisters p a w parent z :=
    tregs.keep fun i hi => (fz i (by simp [normWrites]; omega)).trans (r i (by omega))
  obtain ⟨v,g,finish,hg,fv,out⟩ := seedRecord_path write hi zpacket zr col hit ((fz 128 (by decide)).trans ci) num den
  refine ⟨v,k+(j+(l+g)),begin.seq (find.seq (norm.seq finish)),?_,
    (ft.mono ((by decide : parentRegisters ⊆ Finset.range 258).trans fp)).trans
      ((fu.mono ((by decide : findWrites ⊆ Finset.range 258).trans fp)).trans
        ((fz.mono ((by decide : normWrites ⊆ Finset.range 258).trans fp)).trans fv)),out⟩
  have calcFee := seedBound p a cover
  change 18*a.n*a.n+61*a.n+140 ≤ s.prices.callback.atInput a-6 at calcFee
  rw [Nat.mul_add,show a.n*(18*a.n) = 18*a.n*a.n by ring] at hj; omega

end LinftySVP.Layered.Enumeration.Impl.Collect
