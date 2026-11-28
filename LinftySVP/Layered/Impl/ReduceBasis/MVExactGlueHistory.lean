import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueInputFront

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open private ConditionProgram.partialSum ConditionProgram.sumItem from LinftySVP.Layered.Impl.ReduceBasis.MVConditionHistoryCost
open private history_ops from LinftySVP.Layered.Impl.ReduceBasis.MVExactHeadersV3
open ConditionProgram (Directory sumCtr sumWrites itemOps)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· decide)))
private theorem headerIn (w : Window) {m d} (B : Mat m d) (s : Run (Change d))
    (parent c up fp dir : ℕ) (hp : 257<parent) (slots : parent+96≤w.hi)
    (mh : m<w.hi) (dh : d<w.hi) (ch : c<w.hi) (uh : up<w.hi) (fh : fp<w.hi) (dd : dir<w.hi)
    (cnt : s.calls.length<w.hi) (wide : (width B).size ≤ (w.env 0).width)
    (ops : s.localOps.size ≤ (w.env 0).width) (peak : s.peak.size ≤ (w.env 0).width) :
    Top.PRule w (ConditionBank.code (seqs exactHeaderParts)) exactHeaderWrites
      [reg 14 parent,field parent 79 (width B),field parent 10 up,field parent 76 dir,
        field parent 58 s.calls.length,field parent 0 m,field parent 1 d,field parent 18 c,
        field parent 11 fp,field parent 12 s.localOps,field parent 13 s.peak]
      [reg 160 m,reg 161 d,reg 162 (d+d),reg 164 c,reg 168 fp,reg 194 up,
        reg 215 (width B),reg 216 s.localOps,reg 217 s.peak,reg 249 dir,reg 250 s.calls.length] 31 := by
  change Top.PRule w (seqs [readParent 79 215,readParent 10 194,readParent 76 249,readParent 58 250,
    readParent 0 160,readParent 1 161,op (.add 162 161 161),readParent 18 164,
    readParent 11 168,readParent 12 216,readParent 13 217]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+(1+(3+(3+(3+(3+0))))))))))) ?_ (by decide)
  adv (read_parent_in w parent 79 (width B) 215 hp (by omega) (Kern.bits_nat wide))
  adv (read_parent_in w parent 10 up 194 hp (by omega) (Top.bitsBelow uh))
  adv (read_parent_in w parent 76 dir 249 hp (by omega) (Top.bitsBelow dd))
  adv (read_parent_in w parent 58 s.calls.length 250 hp (by omega) (Top.bitsBelow cnt))
  adv (read_parent_in w parent 0 m 160 hp (by omega) (Top.bitsBelow mh))
  adv (read_parent_in w parent 1 d 161 hp (by omega) (Top.bitsBelow dh))
  adv (InstallWindow.addWordsP w 162 161 161 d d (by omega) (Top.bitsBelow dh) (Top.bitsBelow dh))
  adv (read_parent_in w parent 18 c 164 hp (by omega) (Top.bitsBelow ch))
  adv (read_parent_in w parent 11 fp 168 hp (by omega) (Top.bitsBelow fh))
  adv (read_parent_in w parent 12 s.localOps 216 hp (by omega) (Kern.bits_nat ops))
  adv (read_parent_in w parent 13 s.peak 217 hp (by omega) (Kern.bits_nat peak))
  exact Top.finishP (by glue_read_fields)

theorem glueHistory (w : Window) (p base : ℕ) (xs : List ℕ) (hi : 257<p)
    (endAt : p+5*xs.length≤w.hi) (ph : p<w.hi) (wb : (base+xs.sum).size ≤ (w.env 0).width) :
    ∀ u, Directory p xs u ∧ u 216=(base:ℤ) → ∃ v k, Steps w ConditionProgram.workCode u v k := by
  let state (i : ℕ) (u : Memory) := Directory p xs u ∧ u 218=(ConditionProgram.partialSum xs base i : ℤ)
  have bounded {n : ℕ} (h : n ≤ base+xs.sum) : addressBits n ≤ (w.env 0).width :=
    (Nat.size_le_size h).trans wb
  have init := bounded (n := base) (Nat.le_add_right ..)
  have go := Kern.countPF w sumCtr xs.length sumWrites (block itemOps) state 7 (by decide) (by omega)
    (by omega) (fun _ _ h => h.1.count) (by
      intro i u v fr h
      exact ⟨h.1.keep hi (fr.mono (by decide)),(fr 218 (by decide)).trans h.2⟩) (by
      intro i
      apply ShortPage.recoverPaid (ConditionProgram.sumItem p base xs hi i)
      rintro u ⟨⟨dir,acc⟩,head⟩
      have index : u 251=(i.val:ℤ) := head.1
      have pos : ((p:ℤ)+i.val*5+4).toNat=p+5*i.val+4 := by rw [mul_comm (i.val:ℤ)]; omega
      have spare (r : ℕ) (hr : r≤251) : (p+5*i.val+4=r)=False := eq_false (by omega)
      have word : xs[i] ≤ xs.sum := List.single_le_sum (fun (n : ℕ) _ => Nat.zero_le n) _ (List.getElem_mem i.isLt)
      have sum := congrArg List.sum (List.take_append_drop i.val xs)
      rw [List.sum_append] at sum
      have val := bounded (n := ConditionProgram.partialSum xs base i.val) (by unfold ConditionProgram.partialSum; omega)
      have cell := bounded (n := xs[i]) (by omega)
      have addr1 := Top.bitsBelow (w := w) (x := i.val*5) (by omega)
      have addr2 := Top.bitsBelow (w := w) (x := p+i.val*5) (by omega)
      have addr3 := Top.bitsBelow (w := w) (x := p+i.val*5+4) (by omega)
      push_cast at addr1 addr2 addr3
      refine ⟨_,_,Steps.block _ ?_⟩
      simp (disch := decide) [itemOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,dir.base,index,acc,pos,spare,dir.cells i]
      (repeat' apply And.intro) <;> first | assumption | window_close)
  rintro u ⟨a,b⟩
  let os : Ops := [.const 150 0,.add 218 216 150]
  have first := Steps.block (w := w) (m := u) os (by
    simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,b]
    window_close)
  have fr : SameOutside sumWrites u (evalBlock os u) := evalBlock_frame (by
    simp [os,sumWrites,writesIn,Named.Op.lower,bank,Op.writeAddress])
  obtain ⟨v,k,loop,_,_,_⟩ := go _ ⟨a.keep hi fr,by
    simp [os,ConditionProgram.partialSum,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,b]⟩
  exact ⟨v,_,first.seq loop⟩

theorem glueInputEnd (w : Window) {m d} (B : Mat m d) (s : Run (Change d))
    (parent c up fp dir : ℕ) (hp : 257<parent) (hd : 257<dir) (slots : parent+96≤w.hi)
    (mh : m<w.hi) (dh : d<w.hi) (ch : c<w.hi) (uh : up<w.hi) (fh : fp<w.hi) (dd : dir<w.hi)
    (cap : dir+5*s.calls.length≤w.hi) (bw : (width B).size ≤ (w.env 0).width)
    (ops : s.localOps.size ≤ (w.env 0).width) (peak : s.peak.size ≤ (w.env 0).width)
    (work : s.work.size ≤ (w.env 0).width) :
    ∀ u, HeaderStored B s parent c up fp dir u ∧ DirectoryBelow fp dir s.calls u →
      ∃ v k, Steps w exactFinish u v k := by
  rintro u ⟨header,directory⟩
  have run := headerIn w B s parent c up fp dir hp slots mh dh ch uh fh dd (by omega) bw ops peak
  obtain ⟨v,k,st,_,fr,result⟩ := run u (by
    simpa only [known_cons,known_nil,and_true,reg,field,scalar_holds,Nat.add_zero] using And.intro header.parentPtr
      ⟨header.originalWidth,header.changePtr,header.directory,header.count,header.rows,header.dim,
       header.transformedPtr,header.cursor,header.ops,header.peak⟩)
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at result
  obtain ⟨_,_,_,_,_,_,_,cash,_,dirptr,len⟩ := result
  have hist := directory.keep fr (by intro a ha _; simp [exactHeaderWrites]; omega)
  let xs := s.calls.map Query.ops
  obtain ⟨z,j,last⟩ := glueHistory w dir s.localOps xs hd (by simpa [xs] using cap) dd work v
    ⟨⟨dirptr,by simpa [xs] using len,fun i => by
        simpa [xs] using history_ops hist ⟨i.val,by simpa [xs] using i.isLt⟩⟩,cash⟩
  exact ⟨z,_,st.seq last⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
