import LinftySVP.Layered.Impl.ReduceBasis.MVMappedMetersPaidV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5
open private Mapped.ready from LinftySVP.Layered.Impl.ReduceBasis.MVMappedSelect
open private basic_init from LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn

private theorem pick_count {m d} (B : Mat m d) (s : Run (Change d)) {c up fp desc n u}
    (room : Room c up fp m d) (h : Input B s c up fp desc n u) :
    let C := applyChange B s.out
    let t := preparedBase fp d
    ∃ mid, Physical (seqs [block saveOps,BasisCopy.code,block rankOps]) u mid ∧
      BasisAt C t (2*d) mid ∧ mid 168=(Rank.savedAt t m d : ℤ) ∧
      Executed.count (seqs pickParts) u ≤ saveOps.length+(12+10*BasisCopy.size m d)+rankOps.length+
        Executed.count Pick.prepared mid := by
  intro C t
  have high : 257<t := by have := room.cHigh; have := room.basisEnd; dsimp [t,preparedBase,answerBase]; omega
  have sep : c+BasisCopy.size m d≤t := by
    have := room.basisEnd; dsimp [BasisCopy.size,t,preparedBase,answerBase]; omega
  obtain ⟨start,_,_,data⟩ := save_path B s room h
  let a := evalBlock saveOps u
  obtain ⟨b,copy,_,out⟩ := BasisCopy.narrow C c t room.cHigh high (Or.inr sep) data
  have bill := Executed.paid (BasisCopy.paid C c t room.cHigh high (Or.inr sep)) data
  obtain ⟨head,_,mat,arena⟩ := Mapped.ready C t high b out
  let mid := evalBlock rankOps b
  obtain ⟨_,pick,_⟩ := Pick.prepared_return C mid mat arena
  refine ⟨mid,start.seq (copy.seq (head.seq (Physical.skip _))),mat,arena,?_⟩
  let endPath := pick.seq (Physical.skip _)
  have joined := head.seq endPath
  change Executed.count (.seq (block saveOps) (.seq BasisCopy.code (.seq (block rankOps) (.seq Pick.prepared .skip)))) u ≤ _
  rw [Executed.seq start (copy.seq joined),Executed.seq copy joined,Executed.seq head endPath,
    Executed.seq pick (Physical.skip _),Executed.skip,Executed.block saveOps u (by simp [saveOps,Named.Op.lower]),
    Executed.block rankOps b (by simp [rankOps,Named.Op.lower])]
  change saveOps.length+(Executed.count BasisCopy.code a+(rankOps.length+(Executed.count Pick.prepared mid+0))) ≤ _
  change Executed.count BasisCopy.code a ≤ _ at bill
  omega

/-- The two unpaid numerical texts and their actual entry memories occur on
the same dense basic invocation. The difference covers both copies, all
mapped-ledger instructions, the complete coefficient transport and the
remaining fixed instructions. -/
theorem basic_count_split {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (u : Memory)
    (pre : Represents (ArrayAudit.facts (Rank.seed p B)) u) :
    let q := BasicPreparation.scratch p m d
    let t := preparedBase (frame p m d) d
    let C := applyChange B (lll B).out
    ∃ l m₀ a mid, Physical BasisCopy.code u l ∧ BasisCopy.Output B q l ∧
      Physical LLL.arrayCode l m₀ ∧ Physical (block basicOps) m₀ a ∧
      Physical (seqs [block saveOps,BasisCopy.code,block rankOps]) a mid ∧
      BasisAt C t (2*d) mid ∧ mid 168=(Rank.savedAt t m d : ℤ) ∧
      Executed.count basicCode u ≤ Executed.count LLL.arrayCode l+Executed.count Pick.prepared mid+
        arithmeticFee (widthArg B (lll B).out)+SlideOracleV2.extra B := by
  intro q t C
  have high : 257<q := by dsimp [q,BasicPreparation.scratch]; omega
  have seed := BasicPreparation.seed p hp B pre
  obtain ⟨l,copy,_,src⟩ := BasisCopy.narrow B p q hp high (Or.inr le_rfl) seed
  have paidCopy := Executed.paid (BasisCopy.paid B p q hp high (Or.inr le_rfl)) seed
  obtain ⟨bud,raw⟩ := BasicPreparation.raw q high B
  obtain ⟨x,lllPath,_,data⟩ := Physical.exists_result bud (fun w fit => raw w fit l src)
  obtain ⟨init,_,state⟩ := basic_init p hp B data
  let a := evalBlock basicOps x
  have room := basicRoom p m d hp
  have fpHigh : 257<frame p m d := by have := room.cHigh; have := room.basisEnd; omega
  obtain ⟨mid,front,mat,arena,payPick⟩ := pick_count B (lll B) room state
  obtain ⟨y,pick,_,chosen⟩ := selected_path B (lll B) room state
  obtain ⟨z,price,_,charged⟩ := costs_path B (lll B) fpHigh room.uHigh chosen
  obtain ⟨v,product,_,_⟩ := transport_path B (lll B) room.uHigh room.changeEnd charged
  have meterBound := meters_funded B (lll B) fpHigh room.uHigh chosen
  have productBound := transport_count B (lll B) room.uHigh room.changeEnd charged
  have admin := SlideOracleV2.mapped_admin_credit B
  let last := product.seq (Physical.skip _)
  let suffix := Physical.append (xs := [joinCost,measure]) (ys := [transport]) price last
  let body := Physical.append (xs := pickParts) (ys := [joinCost,measure,transport]) pick suffix
  have prep := copy.seq lllPath
  refine ⟨l,x,a,mid,copy,src,lllPath,init,front,mat,arena,?_⟩
  change Executed.count (.seq (.seq BasisCopy.code LLL.arrayCode)
    (.seq (block basicOps) (seqs (pickParts++[joinCost,measure,transport])))) u ≤ _
  rw [Executed.seq prep (init.seq body),Executed.seq copy lllPath,Executed.seq init body,
    Executed.block basicOps x (by simp [basicOps,Named.Op.lower]),
    Executed.append_count (xs := pickParts) (ys := [joinCost,measure,transport]) pick suffix]
  change _+(_+(_+Executed.count (seqs ([joinCost,measure]++[transport])) y)) ≤ _
  rw [Executed.append_single_count (xs := [joinCost,measure]) price product]
  change Executed.count (seqs pickParts) a ≤ _ at payPick
  change _+(_+(Executed.count (seqs pickParts) a+_)) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
