import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedVectorBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterVectors

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

private theorem vectorRun {d dp T X : ℕ} (v : Memory) (body : Text) (fee : ℕ) (hp : 257<dp) (endAt : dp+d≤T)
    (addrW : T.size≤X) (ranked : v rank.val=(d:ℤ)) (lit : Literals v)
    (cell : ∀ i : Fin d, ∀ w : Window, T≤w.hi → X≤(w.env 0).width → ∀ a,
      SameOutside (vecTemps ∪ words dp i.val) v a → a 116=(i.val:ℤ) →
      ∃ b k, Steps w body a b k ∧ k≤fee ∧ SameOutside (insert (dp+i.val) vecBodyTemps) a b)
    (w : Window) (top : T≤w.hi) (wide : X≤(w.env 0).width) :
    ∃ b k, Steps w (MV.times 116 117 rank body) v b k ∧ k≤SlideMeasure.cost d fee := by
  let I (j : ℕ) (a : Memory) := SameOutside (vecTemps ∪ words dp j) v a
  let W := vecBodyTemps ∪ words dp d
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 116 117) a b) (h : I j a) : I j b :=
    h.trans (f.mono ((by decide : cursors 116 117⊆vecTemps).trans Finset.subset_union_left))
  have free (x : ℕ) (lo : x=116 ∨ x=117 ∨ x=45) : x∉W := by
    rcases lo with rfl|rfl|rfl <;> simp [W,vecBodyTemps,vecTemps,locals,words,show ctl=256 from rfl] <;> omega
  have loop := FragmentIn.times 116 117 rank body d fee T X I W (by decide) (by decide) (by decide) (by decide)
    (free 116 (by simp)) (free 117 (by simp)) (free 45 (by simp)) stable (by omega)
    (max_le ((Nat.size_le_size (by omega : 1≤T)).trans addrW) ((Nat.size_le_size (by omega : d≤T)).trans addrW)) (by
      intro i win bounds a pre
      obtain ⟨b,k,st,spent,fr⟩ := cell i win bounds.1 bounds.2 a pre.1 pre.2.1
      have incl : insert (dp+i.val) vecBodyTemps⊆W := by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl|inT
        · apply Finset.mem_union_right; simp [words,i.isLt]
        · exact Finset.mem_union_left _ inT
      have next : insert (dp+i.val) vecBodyTemps⊆vecTemps∪words dp (i.val+1) := by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl|inT
        · apply Finset.mem_union_right; simp [words]
        · exact Finset.mem_union_left _ (((Finset.erase_subset ..).trans (Finset.erase_subset ..)) inT)
      have old : words dp i.val⊆words dp (i.val+1) := Finset.Ico_subset_Ico le_rfl (by omega)
      exact ⟨_,_,st,spent,fr.mono incl,(pre.1.mono (Finset.union_subset_union (by rfl) old)).trans (fr.mono next)⟩)
  obtain ⟨b,k,st,fee,_⟩ := loop w ⟨top,wide⟩ v ⟨SameOutside.refl _ _,ranked,lit.1,lit.2.1⟩
  exact ⟨_,_,st,fee⟩

private theorem fetchAt {d dp sp T X : ℕ} {m a : Memory} (dst base : R) (dh : 120≤base.val) (z : Coeff d)
    (j : Fin d) (high : 257<dp) (cap : 257≤T) (room : sp=0 ∨ sp+d≤T) (aw : T.size≤X)
    (zw : bits (z j)≤X) (ptr : m base.val=(sp:ℤ)) (vec : CoeffAt m sp z) (sep : ReadableDuring sp dp d)
    (fr : SameOutside (vecTemps∪words dp j.val) m a) (ix : a 116=(j.val:ℤ)) (w : Window)
    (top : T≤w.hi) (wide : X≤(w.env 0).width) :
    ∃ b k, Steps w (getZ dst base 116) a b k ∧ k≤4 ∧ SameOutside (insert dst.val (locals 50)) a b ∧ b dst.val=z j := by
  have shape : sp=0 ∨ 257<sp ∧ sp+j.val<T := by
    rcases vec with h|⟨h,_⟩; · exact Or.inl h.1
    exact Or.inr ⟨h,by have := j.isLt; rcases room with eq|e <;> omega⟩
  exact getZIn dst base 116 sp j.val T X (z j) cap shape aw zw w ⟨top,wide⟩ a
    ⟨(outside_cursor high fr base dh).trans ptr,ix,source_digit vec fr j (sep j)⟩

private theorem cellSub (p : ℕ) : ({48,p}:Finset ℕ)⊆insert p vecBodyTemps := by
  intro j h
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Finset.mem_insert_of_mem (by decide)
  · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))

theorem negativeIn {d sp dp T X : ℕ} (z : Coeff d) (high : 257<dp) (safe : ReadableDuring sp dp d)
    (srcEnd : sp=0 ∨ sp+d≤T) (dstEnd : dp+d≤T) (aw : T.size≤X) (zw : zwidth z≤X) :
    FragmentIn Filter.negative (vecTemps∪words dp d)
      (fun m => m Filter.member.val=(sp:ℤ) ∧ m Filter.vec.val=(dp:ℤ) ∧ m rank.val=(d:ℤ) ∧ Literals m ∧ CoeffAt m sp z)
      (fun u => CoeffAt u dp (-z)) ⟨SlideMeasure.cost d 7,T,X⟩ := by
  apply runWithSpec (fun m h => Filter.negative_path z high h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 safe)
  rintro w fit m ⟨src,dst,dim,lit,data⟩
  apply vectorRun m _ 7 high dstEnd aw dim lit _ w fit.1 fit.2
  intro i win top wide a fr ix
  have dW : bits (z i)≤X := (SlideMemory.digit_le_width z i).trans zw
  obtain ⟨b,k,get,fee,ab,value⟩ := fetchAt 118 Filter.member (by decide) z i high (by omega) srcEnd aw dW
    src data safe fr ix win top wide
  let e := b.update 118 (b 44-b 118)
  have zz : b 44=0 := (ab _ (by decide : 44∉insert 118 (locals 50))).trans (vector_literals high fr lit).1
  change b 118=z i at value
  have zW : bits (0:ℤ) ≤ (win.env 0).width := Nat.zero_le _
  have ok : safeOp win b ((Named.Op.sub 118 zero 118).lower bank 0) := by
    simp [safeOp,zero,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zz,value,zW,dW.trans wide] <;> omega
  have negate : Steps win (op (.sub 118 zero 118)) b e 1 := Steps.atom _ (by simp [Named.Op.lower]) ok
  have az := (ab.mono (show insert 118 (locals 50)⊆vecBodyTemps by decide)).update (by decide : 118∈vecBodyTemps) (b 44-b 118)
  have low : vecBodyTemps⊆vecTemps := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have addr := (outside_cursor high (fr.trans (az.mono (low.trans Finset.subset_union_left))) Filter.vec (by decide)).trans dst
  have negW : bits (-(z i))≤X := by simpa [FasterSVP.RAM.bits] using dW
  obtain ⟨c,j,set,sf,eu,_⟩ := setZIn Filter.vec 116 118 dp i.val T X (-(z i)) (by omega) (by have := i.isLt; omega)
    aw negW (by decide) win ⟨top,wide⟩ e ⟨addr,(az _ (by decide)).trans ix,(by simp [e,Finsupp.update_apply,zz,value])⟩
  refine ⟨_,_,get.seq (negate.seq (set.seq (Steps.skip _ _))),?_,(az.mono (Finset.subset_insert ..)).trans (eu.mono (cellSub _))⟩
  change j≤2 at sf
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
