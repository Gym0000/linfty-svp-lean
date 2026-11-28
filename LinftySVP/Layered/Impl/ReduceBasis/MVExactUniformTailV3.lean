import LinftySVP.Layered.Impl.ReduceBasis.UniformMappedTail
import LinftySVP.Layered.Impl.ReduceBasis.MVExactTailCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicEntryBudgetV2

/-! Uniform execution of the original exact tail. The prepared kernel remains
an explicit premise; all headers, copying, meters, transport, history and
same-run charging are supplied here. No new machine instructions are added. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open ArrayAudit (facts)
open private Mapped.savedFields Mapped.rankFields from
  LinftySVP.Layered.Impl.ReduceBasis.MVBasicEntryBudgetV2

def tailFront : Text := .seq (block Mapped.saveOps)
  (.seq BasisCopy.code (block Mapped.rankOps))

def PreparedInput {m d} (B : Mat m d) (s : Run (Change d))
    (fp up dir n : ℕ) (u : Memory) : Prop :=
  Mapped.Saved B s fp up dir n u ∧
    Represents (facts (Rank.seed (Mapped.preparedBase fp d) (applyChange B s.out))) u

/-- The actual save, copy and rank-header prefix has a single budget even
when the conditioner output and directory are nonempty. -/
theorem tail_front_uniform {m d c up fp dir n} (B : Mat m d) (s : Run (Change d))
    (room : Mapped.Room c up fp m d) :
    Fragment tailFront (Mapped.tailWrites fp m d)
      (Mapped.Input B s c up fp dir n) (PreparedInput B s fp up dir n) := by
  let t := Mapped.preparedBase fp d
  have hc := room.cHigh
  have hu := room.uHigh
  have ce := room.basisEnd
  have ue := room.changeEnd
  have ht : t=fp+2+3*d := rfl
  have lim := Mapped.planeEnd t m d
  obtain ⟨a,save⟩ := Mapped.savedFields B s room
  obtain ⟨b,copy⟩ := BasisCopy.paid (applyChange B s.out) c t hc (by omega) (Or.inr (by
    change c+2*(m*d)≤t; omega))
  obtain ⟨e,head⟩ := Mapped.rankFields (applyChange B s.out) t (by omega)
  refine ⟨{a.join (b.join e) with steps := a.steps+(12+10*BasisCopy.size m d)+e.steps},?_⟩
  intro w fit u pre
  obtain ⟨af,bf,ef⟩ := Budget.fits_join.mp (fit) |>.imp_right Budget.fits_join.mp
  obtain ⟨v,i,si,ib,fi,saved,src⟩ := save w af u pre
  obtain ⟨x,j,cj,jb,_,dst⟩ := copy w bf v src
  obtain ⟨_,actual,fj,_⟩ := BasisCopy.narrow (applyChange B s.out) c t hc (by omega)
    (Or.inr (by change c+2*(m*d)≤t; omega)) src
  rw [←actual.memory cj] at fj
  obtain ⟨z,k,hk,kb,fk,seed⟩ := head w ef x dst
  have f₁ : Mapped.startWrites fp⊆Mapped.tailWrites fp m d := by
    intro q h; simp [Mapped.startWrites,Mapped.tailWrites,Face.bankArea] at h ⊢
    change t+2*(m*d)≤Rank.limit (Mapped.preparedBase fp d) m d at lim
    omega
  have f₂ : BasisCopy.exactArea t (BasisCopy.size m d)⊆Mapped.tailWrites fp m d :=
    Finset.union_subset_union (by decide)
      (Finset.Ico_subset_Ico (by omega) lim)
  have f₃ : Mapped.rankWrites⊆Mapped.tailWrites fp m d :=
    (by decide : Mapped.rankWrites⊆Face.bankArea).trans Finset.subset_union_left
  have kept := saved.keep fj (by
    intro q h
    simp [Mapped.keptCells,Mapped.keptRegs,BasisCopy.exactArea,BasisCopy.bankWrites,
      show ctl=256 from rfl] at h ⊢; omega)
  refine ⟨z,_,si.seq (cj.seq hk),by
    change i+(j+k)≤a.steps+(12+10*BasisCopy.size m d)+e.steps; omega,
    (fi.mono f₁).trans ((fj.mono f₂).trans (fk.mono f₃)),?_,seed⟩
  exact kept.keep fk (by
    intro q h; simp [Mapped.keptCells,Mapped.keptRegs,Mapped.rankWrites] at h ⊢; omega)

/-- Prepared output must carry a finite borrowed pointer, in addition to
the saved conditioner frame. This is not inferred from `Selection` alone. -/
def TailPrepared {m d} (B : Mat m d) (s : Run (Change d))
    (fp up dir n limit : ℕ) : Prop :=
  Fragment Pick.prepared (Mapped.tailWrites fp m d)
    (PreparedInput B s fp up dir n) (UniformMappedTail.Input B s fp up dir n limit)

/-- The whole original mapped tail follows once its prepared fragment is
available. The budget precedes every incoming memory completion. -/
theorem tail_uniform_envelope {m d c up fp dir limit} (B : Mat m d)
    (ad : SlideOracleV2.Admissible B) (room : Mapped.Room c up fp m d)
    (prepared : TailPrepared B (conditioner B) fp up dir (conditioner B).calls.length limit) :
    Paid Mapped.tail (Mapped.tailWrites fp m d)
      (fun u => Mapped.Input B (conditioner B) c up fp dir (conditioner B).calls.length u ∧
        DirectoryBelow fp dir (conditioner B).calls u)
      (fun v => Mapped.Result (exactMV B) fp (Mapped.nested (conditioner B)) dir
          (conditioner B).calls.length v ∧ DirectoryBelow fp dir (conditioner B).calls v ∧
        SlideOracle.decode v d=exactMV B)
      ((svpPrepared (applyChange B (conditioner B).out)).work+
        arithmeticFee (Mapped.widthArg B (conditioner B).out)+SlideOracleV2.extra B) := by
  have assembled := (tail_front_uniform B (conditioner B) room).seq
    (prepared.seq (UniformMappedTail.fragment B (conditioner B) fp up dir
      (conditioner B).calls.length limit room.uHigh room.changeEnd))
  obtain ⟨b,run⟩ := assembled
  have eq : Grid.Link.Equiv (.seq tailFront (.seq Pick.prepared UniformMappedTail.code)) Mapped.tail := by
    intro pc
    simp only [tailFront,UniformMappedTail.code,Mapped.tail,seqs,List.foldr_cons,List.foldr_nil,
      Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,Grid.Link.size_skip,
      List.append_nil,List.append_assoc,Nat.add_zero,Nat.add_assoc]
  refine ⟨b,fun w fit u pre => ?_⟩
  obtain ⟨v,k,st,_,fr,out⟩ := run w fit u pre.1
  have actual := Grid.Link.steps eq st
  have history := tail_directory pre.2 fr
  exact ⟨v,k,actual,exact_tail_steps B ad room pre.1 actual,fr,out,history,
    mapped_decode B (conditioner B) out history⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
