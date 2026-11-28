import LinftySVP.Layered.Impl.ReduceBasis.MVMappedStart
import LinftySVP.Layered.Impl.ReduceBasis.MVBasisCopyFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5
open SlideInstall (Data)
open SlideWire (word changeGrid)
set_option maxRecDepth 14000

def tailWrites (fp m d : ℕ) := Face.bankArea ∪ Finset.Ico fp (Rank.limit (preparedBase fp d) m d)

theorem planeEnd (t m d : ℕ) : t+2*(m*d)≤Rank.limit t m d := by
  apply le_trans _ (Rank.work_le_limit t m d)
  simp [Rank.workAt,Rank.savedAt,Nat.mul_assoc]

structure Selection {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n : ℕ) (u : Memory) : Prop where
  saved : Saved B s fp up desc n u
  selected : ∃ sp : ℕ, u 146=(sp : ℤ) ∧ CoeffAt u sp (svpPrepared (applyChange B s.out)).out
  cash : Ledger u (svpPrepared (applyChange B s.out)).localOps (svpPrepared (applyChange B s.out)).peak
  widthC : u 152=(C5.width (applyChange B s.out) : ℤ)
  dim : u 161=(d : ℤ)
  lit : Literals u

def pickParts : List Text := [block saveOps,BasisCopy.code,block rankOps,Pick.prepared]
def rankWrites : Finset ℕ := {162,165,166,167,168}

private theorem ready {m d} (C : Mat m d) (t : ℕ) (ht : 257<t) (u : Memory) (h : BasisCopy.Output C t u) :
    let v := evalBlock rankOps u
    Physical (block rankOps) u v ∧ SameOutside rankWrites u v ∧
      BasisAt C t (2*d) v ∧ v 168=(Rank.savedAt t m d : ℤ) := by
  intro v
  have fr : SameOutside rankWrites u v := evalBlock_frame (by simp [rankWrites,rankOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  refine ⟨Physical.blockRun _ _ (by simp [rankOps,Named.Op.lower]),fr,
    ⟨(fr _ (by decide)).trans h.rows,(fr _ (by decide)).trans h.rank,(fr _ (by decide)).trans h.src,?_,ht,?_⟩,?_⟩
  · change v 162=((2*d : ℕ) : ℤ)
    simp [v,rankOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.rank]; ring
  · intro i j
    rw [show t+i.val*(2*d)+2*j.val=t+2*(i.val*d+j.val) by ring]
    apply keepPair fr _ _ (SlideWire.toPairs _ _ _ h.words i j)
    all_goals simp [rankWrites]; omega
  · simp [v,rankOps,Rank.savedAt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.rows,h.rank,h.src]; ring

theorem selected_path {m d} (B : Mat m d) (s : Run (Change d)) {c up fp desc n u}
    (room : Room c up fp m d) (h : Input B s c up fp desc n u) :
    ∃ v, Physical (seqs pickParts) u v ∧ SameOutside (tailWrites fp m d) u v ∧ Selection B s fp up desc n v := by
  let C := applyChange B s.out
  let t := preparedBase fp d
  have ht : t=fp+2+3*d := rfl
  obtain ⟨start,fa,sa,ca⟩ := save_path B s room h
  obtain ⟨hc,hu,ce,ue⟩ := room
  have high : 257<t := by omega
  have last := planeEnd t m d
  obtain ⟨b,copy,fb,cb⟩ := BasisCopy.narrow C c t hc high (Or.inr (by change c+2*(m*d)≤t; omega)) ca
  obtain ⟨head,fc,mat,ar⟩ := ready C t high b cb
  obtain ⟨v,pick,fd,ptr,ledger,width,rank,lit⟩ := Pick.prepared_return C _ mat ar
  let K := keptCells fp up d
  have noCopy (i : ℕ) (hit : i∈K) : i∉BasisCopy.exactArea t (BasisCopy.size m d) := by
    simp [K,keptCells,keptRegs,BasisCopy.exactArea,BasisCopy.bankWrites,show ctl=256 from rfl] at *; omega
  have noHead (i : ℕ) (hit : i∈K) : i∉rankWrites := by
    simp [K,keptCells,keptRegs,rankWrites] at *; omega
  have noPick (i : ℕ) (hit : i∈K) : i∉Pick.preparedWrites t m d := by
    simp [K,keptCells,keptRegs,Pick.preparedWrites,Rank.inWindow,Rank.savedAt,show ctl=256 from rfl] at *; omega
  have ca' : startWrites fp⊆tailWrites fp m d := by
    intro i hit; change i∈Face.bankArea ∪ Finset.Ico fp (Rank.limit t m d)
    simp [startWrites,Face.bankArea] at *; omega
  have cb' : BasisCopy.exactArea t (BasisCopy.size m d)⊆tailWrites fp m d := by
    apply Finset.union_subset_union (by decide : BasisCopy.bankWrites⊆Face.bankArea)
    exact Finset.Ico_subset_Ico (by omega) last
  have cc' : rankWrites⊆tailWrites fp m d := (by decide : rankWrites⊆Face.bankArea).trans Finset.subset_union_left
  have cd' : Pick.preparedWrites t m d⊆tailWrites fp m d := by
    apply Finset.union_subset_union (by decide : (Finset.Ico 10 249 ∪ {ctl})⊆Face.bankArea)
    exact Finset.Ico_subset_Ico (by change fp≤t+2*m*d; omega) le_rfl
  exact ⟨v,start.seq (copy.seq (head.seq (pick.seq (Physical.skip _)))),
    (((fa.mono ca').trans (fb.mono cb')).trans (fc.mono cc')).trans (fd.mono cd'),
    ((sa.keep fb noCopy).keep fc noHead).keep fd noPick,ptr,ledger,width,rank,lit⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
