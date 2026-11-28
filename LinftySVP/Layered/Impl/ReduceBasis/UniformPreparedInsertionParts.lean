import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedCoeffMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Layered.Impl.ReduceBasis.MVKeyAndMarkDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBodyCountV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerSnoc

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open LinftySVP.Layered.Main.Impl.Grid (Link.Equiv)
set_option linter.unusedSimpArgs false

private theorem seqEquiv {a b c d : Text} (x : Impl.Grid.Link.Equiv a b) (y : Impl.Grid.Link.Equiv c d) :
    Impl.Grid.Link.Equiv (.seq a c) (.seq b d) := fun pc => by
  simp only [Impl.Grid.Link.fragment_seq,x pc,Impl.Grid.Link.Equiv.size x,y _]

private theorem whileEquiv {a b : Text} (i : R) (x : Impl.Grid.Link.Equiv a b) :
    Impl.Grid.Link.Equiv (.whilePos i a) (.whilePos i b) := by
  intro pc
  change fragment ctl (.whilePos _ (lowered a)) pc=fragment ctl (.whilePos _ (lowered b)) pc
  simp only [fragment_whilePos,Impl.Grid.Link.Equiv.size x,x _]

theorem copyIn {d} (dst src : R) (p q T X : ℕ) (z : Coeff d) (hp : 257<p)
    (dh : 120≤dst.val) (sh : 120 ≤ src.val) (apart : q=0 ∨ q+d≤p ∨ p+d≤q)
    (srcEnd : q=0 ∨ q+d≤T) (dstEnd : p+d≤T) (addrW : T.size≤X) (vals : ∀ i, bits (z i)≤X) :
    FragmentIn (copyZ dst src) (vecTemps ∪ words p d)
      (fun u => u dst.val=(p:ℤ) ∧ u src.val=(q:ℤ) ∧ u rank.val=(d:ℤ) ∧ Literals u ∧ CoeffAt u q z)
      (fun u => CoeffAt u p z) ⟨SlideMeasure.cost d 6,T,X⟩ := by
  have same : Impl.Grid.Link.Equiv (MV.times 116 117 rank (seqs [getZ 118 src 116,setZ dst 116 118])) (copyZ dst src) :=
    seqEquiv (fun _ => rfl) (whileEquiv _ (seqEquiv (pair_equiv (getZ 118 src 116) (setZ dst 116 118)) (fun _ => rfl)))
  intro w fit u h
  obtain ⟨v,k,path,fee,post⟩ := copyPrefixIn rank dst src p q T X z hp (by decide) dh sh apart srcEnd dstEnd addrW vals w fit u h
  exact ⟨v,k,Impl.Grid.Link.steps same path,fee,post⟩

private def billArgs (n ops pk : ℕ) : List (ℕ × ℤ) := [(44,0),(46,2),(154,n),(216,ops),(217,pk)]
noncomputable def billBudget (n ops pk : ℕ) : Budget :=
  let b := (scalarTrace charge (registerImage (billArgs n ops pk))).2
  ⟨b.steps,257,b.width⟩

theorem chargeIn (n ops pk : ℕ) : FragmentIn charge billWrites
    (fun u => u widthArg.val=(n:ℤ) ∧ Ledger u ops pk ∧ Literals u)
    (fun u => Ledger u (ops+arithmeticFee n) (max pk n)) (billBudget n ops pk) := by
  let args := billArgs n ops pk
  have keys : registerKeys args={44,46,154,216,217} := rfl
  have ok : (UniformVEnum.Scalar.check charge (registerKeys args)).isSome=true := by rw [keys]; decide
  obtain ⟨U,eq⟩ := Option.isSome_iff_exists.mp ok
  apply scalar_rule charge (registerImage args) eq _ (fun u h => charge_path u n ops pk h.1 h.2.1 h.2.2)
  intro u h
  apply agreeImage
  simp only [args,billArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨h.2.2.1, h.2.2.2.2, h.1, h.2.1.1, h.2.1.2⟩

theorem keyIn {d} (z : Coeff d) (src dst : R) (p : ℕ) (hp : 257<p) :
    FragmentIn (keyOf src dst) (keyWrites dst)
      (fun v => v src.val=(p:ℤ) ∧ v rank.val=(d:ℤ) ∧ Literals v ∧ ∀ j : Fin d, v (p+j.val)=z j)
      (fun v => v dst.val=(C5.parity z:ℤ)) ⟨9*d+10,p+d,addressBits p+addressBits d+d+zwidth z+1⟩ := by
  rintro w fit v ⟨base,dim,lit,read⟩
  obtain ⟨u,path,fr,out⟩ := key_run z src dst p hp w fit.1 fit.2 v base dim lit read
  exact ⟨_,_,path,le_rfl,fr,out⟩

/-- Materialize the joined coefficient vector. The load/copy uses only
the first r source words, then the final store writes the layer index. -/
theorem joinIn {r} (x : Coeff r) (p src i T X : ℕ) (hp : 257<p) (apart : src=0 ∨ src+r≤p ∨ p+r+1≤ src)
    (srcEnd : src=0 ∨ src+r≤T) (dstEnd : p+r+1≤T) (addrW : T.size≤X) (indexW : i.size≤X)
    (valW : ∀ j, bits (x j)≤X) :
    FragmentIn (seqs Layer.joinParts) (Layer.joinRegs ∪ words p (r+1))
      (fun v => v Layer.joined.val=(p:ℤ) ∧ v Layer.item.val=(src:ℤ) ∧ v Layer.index.val=(i:ℤ) ∧
        v rank.val=((r+1:ℕ):ℤ) ∧ Literals v ∧ CoeffAt v src x)
      (fun u => CoeffAt u p (Fin.snoc x (i:ℤ))) ⟨1+(SlideMeasure.cost r 6+(2+0)),T,X⟩ := by
  apply runWithSpec (fun v h => Layer.join_path x p src i v hp h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 apart)
  rintro w fit v ⟨dstP,srcP,idx,len,lit,vec⟩
  have top : T≤w.hi := fit.1
  have rd (n : ℕ) (le : n≤T) : bits (n:ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans (addrW.trans (fit.2))
  let a := v.update 122 (r:ℤ)
  have sh : safeOp w v ((Named.Op.sub 122 rank one).lower bank 0) := by
    change v 161=_ at len
    have rW : bits ((r:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using rd (r+1) (by omega)
    simp [safeOp,rank,one,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,len,lit.2.1,rW,
      show bits (1:ℤ) ≤ _ from rd 1 (by omega)] <;> omega
  have start : Steps w (op (.sub 122 rank one)) v a 1 := by
    simpa [a,op,rank,one,Named.Op.lower,bank,Op.eval,(show v 161=_ from len),lit.2.1] using
      Steps.atom (.sub 122 rank one) (by simp [Named.Op.lower]) sh
  have va : SameOutside ({122}:Finset ℕ) v a := (SameOutside.refl _ _).update (by decide : 122∈({122}:Finset ℕ)) _
  have la := local_literals (va.mono (by decide : ({122}:Finset ℕ)⊆locals 123)) lit
  have sep : src=0 ∨ src+r≤p ∨ p+r≤ src := by omega
  obtain ⟨b,k,copy,fee,ab,_⟩ := copyPrefixIn 122 Layer.joined Layer.item p src T X x hp (by decide) (by decide) (by decide)
    sep srcEnd (by omega) addrW valW w fit a ⟨(va _ (by decide)).trans dstP,(va _ (by decide)).trans srcP,by simp [a],la,vec.bank va (by decide)⟩
  have reg (q : R) (high : 120≤q.val) := outside_cursor hp ab q high
  obtain ⟨c,l,put,lf,_⟩ := setZIn Layer.joined 122 Layer.index p r T X i (by omega) (by omega) addrW indexW (by decide) w fit b
    ⟨(reg _ (by decide)).trans ((va _ (by decide)).trans dstP),(reg 122 (by decide)).trans (by simp [a]),
      (reg _ (by decide)).trans ((va _ (by decide)).trans idx)⟩
  refine ⟨_,_,start.seq (copy.seq (put.seq (Steps.skip _ _))),?_⟩
  dsimp only [Budget.join] at *
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
