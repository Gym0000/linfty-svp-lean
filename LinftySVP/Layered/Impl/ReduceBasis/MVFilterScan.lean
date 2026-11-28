import LinftySVP.Layered.Impl.ReduceBasis.MVFilterTest

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def segment {m d} (B : Mat m d) (ts : List (Tag d)) (ops pk j : ℕ) :=
  (ts.take j).foldl (fun r t => r >>= fun vs => acceptKey B vs t.value) (⟨[],ops,[],pk⟩ : Run (List (Coeff d)))
theorem segment_next {m d} (B : Mat m d) (ts : List (Tag d)) (op pk : ℕ) (i : Fin ts.length) :
    segment B ts op pk (i.val+1)=(segment B ts op pk i.val >>= fun vs => acceptKey B vs ts[i].value) := by
  unfold segment; rw [List.take_succ_eq_append_getElem i.isLt,List.foldl_append]; rfl
theorem segment_eval {m d} (B : Mat m d) (ts : List (Tag d)) (ops pk i : ℕ) :
    let out := ((ts.take i).map Tag.value).foldlM (acceptKey B) []
    segment B ts ops pk i=⟨out.out,ops+out.localOps,out.calls,max pk out.peak⟩ := by
  intro out; unfold segment; rw [← List.foldl_map (f := Tag.value) (g := fun r z => r >>= fun v => acceptKey B v z),Face.fold_run]; rfl

def scanRegs := cursors 228 229∪testRegs
def scanHeap (a d n : ℕ) := words (deltaAt a d n) d∪Finset.Ico (afterKeys a d n) (endAt a d n)
def scanWrites (a d n : ℕ) := scanRegs∪scanHeap a d n

set_option maxHeartbeats 500000 in
theorem scan_path {m d p s a kp : ℕ} (B : Mat m d) (S : List (Coeff d)) (v : Memory) (mat : BasisAt B p s v)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<a) (hi : 257<a) (lit : Literals v)
    (signed : Packed v a S) (sorted : Sort.Buffer v kp ((refs B a S).mergeSort Sort.order)) (len : v Sort.n.val=(S.length : ℤ))
    (keys : v Sort.src.val=(kp : ℤ)) (left : deltaAt a d S.length+d≤kp) (right : kp+3*S.length≤afterKeys a d S.length)
    (diffP : v diff.val=(deltaAt a d S.length : ℤ)) (acceptedP : v accepted.val=(endAt a d S.length : ℤ)) (count : v number.val=0)
    (wbV : v wb.val=(width B : ℤ)) (ops pk : ℕ) (cash : Ledger v ops pk) :
    let t := ((S.map (keyed B)).mergeSort order).foldlM (acceptKey B) []
    ∃ (u : Memory) (bp : ℕ), Physical (times 228 229 Sort.n testKey) v u ∧ SameOutside (scanWrites a d S.length) v u ∧
      afterKeys a d S.length≤bp ∧ bp+t.out.length*d=endAt a d S.length ∧ u accepted.val=(bp : ℤ) ∧
      u number.val=(t.out.length : ℤ) ∧ Packed u bp t.out ∧ Ledger u (ops+t.localOps) (max pk t.peak) := by
  intro t
  let ts := inOrder B a S
  let n := S.length
  let dp := deltaAt a d n
  let floor := afterKeys a d n
  let top := endAt a d n
  let D := scanWrites a d n
  let W := testRegs∪scanHeap a d n
  let A := segment B ts ops pk
  change dp+d≤kp at left
  change kp+3*n≤floor at right
  have card : ts.length=n := by simp [ts,inOrder,tags,n]
  have topEq : top=floor+n*d := rfl
  have dpEq : dp=a+n*d := rfl
  have hiDP : 257<dp := by omega
  let I (i : ℕ) (u : Memory) := SameOutside D v u ∧ ∃ bp : ℕ, floor≤bp ∧ bp+(A i).out.length*d=top ∧
    u accepted.val=(bp : ℤ) ∧ u number.val=((A i).out.length : ℤ) ∧ Packed u bp (A i).out ∧ Ledger u (A i).localOps (A i).peak
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have stable (i : ℕ) {u w : Memory} (fr : SameOutside (cursors 228 229) u w) (h : I i u) : I i w := by
    obtain ⟨vu,bp,low,room,pointer,ct,buff,paid⟩ := h
    exact ⟨vu.trans (fr.mono ctr),bp,low,room,(fr _ (by decide)).trans pointer,(fr _ (by decide)).trans ct,buff.keep fr (by
      intro j hit; have := (Finset.mem_Ico.mp hit).1; simp [cursors,show ctl=256 from rfl]; omega),paid.keep fr (by decide) (by decide)⟩
  have step (i : Fin ts.length) (u : Memory) (h : I i.val u) (ix : u 228=(i.val : ℤ)) (_ : u 229=((ts.length-i.val : ℕ) : ℤ))
      (_ : u 45=1) : ∃ b, Physical testKey u b ∧ SameOutside W u b ∧ I (i.val+1) b := by
    obtain ⟨vu,bp,low,room,ptr,ct,heap,paid⟩ := h
    have cap : (A i.val).out.length≤ i.val := by
      dsimp only [A]; rw [segment_eval]
      have b := (scan_spec B ((ts.take i.val).map Tag.value) []).2
      simpa [Nat.min_eq_left (Nat.le_of_lt i.isLt)] using b
    have avail := Nat.mul_le_mul_right d (show (A i.val).out.length+1≤n by omega)
    rw [Nat.succ_mul] at avail
    have safereg (r : R) (free : r.val∉scanRegs) := vu r.val (Finset.notMem_union.mpr ⟨free,fun hit => by
      rcases Finset.mem_union.mp hit with x|x <;> have lo := (Finset.mem_Ico.mp x).1 <;> have := r.isLt <;>
        first | change dp≤_ at lo; omega | change floor≤_ at lo; omega⟩)
    have keep (j : ℕ) (hj : 257 < j) (zone : j<dp ∨ dp+d≤j ∧ j<floor) : j∉D := by
      apply Finset.notMem_union.mpr
      exact ⟨fun x => by have := (Finset.mem_Ico.mp ((show scanRegs⊆Face.bankArea by decide) x)).2; omega,
        Finset.notMem_union.mpr ⟨fun x => by obtain ⟨lo,up⟩ := Finset.mem_Ico.mp x; change dp≤j at lo; change j<dp+d at up; omega,
          fun x => by have lo := (Finset.mem_Ico.mp x).1; change floor≤j at lo; omega⟩⟩
    have matU := Height.keep_basis_below mat before hi vu (by decide) (by decide) (by intro j hit; rcases Finset.mem_union.mp hit with x|x <;>
      have lo := (Finset.mem_Ico.mp x).1 <;> first | change dp≤j at lo; omega | change floor≤j at lo; omega)
    have sU := signed.keep vu (by intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; exact keep j (by omega) (Or.inl up))
    have buf := sorted.keep vu (by
      intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; simp only [List.length_mergeSort,refs_length] at up
      exact keep j (by omega) (Or.inr ⟨by omega,by omega⟩))
    let tag := ts[i]
    obtain ⟨lb,ub,eq,z⟩ := tag.read B S sU (List.getElem_mem i.isLt)
    rw [← (sorted_keys B a S)] at buf
    have keyI : Sort.Record u (Sort.atRecord kp i.val) tag.key := by simpa [tag] using buf (⟨i.val,by simp⟩ : Fin (ts.map Tag.key).length)
    have lits : Literals u := ⟨(safereg 44 (by decide)).trans lit.1,(safereg 45 (by decide)).trans lit.2.1,(safereg 46 (by decide)).trans lit.2.2⟩
    obtain ⟨b,nxt,test,ubFr,origin,bptr,nR,pack,bill⟩ := test_path B (A i.val).out tag u matU (fun x y => (before x y).trans_le (by omega))
      hiDP lits ptr ct ((safereg Sort.src (by decide)).trans keys) ix (by omega) keyI ((safereg diff (by decide)).trans diffP) (by omega)
      z heap ub (by omega) ((safereg wb (by decide)).trans wbV) (eq ▸ key_nonnegative B tag.coeff) _ _ paid
    have sub : testWrites dp bp d⊆W := Finset.union_subset_union (by rfl) (Finset.union_subset_union (by rfl) (by
      intro j hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; exact Finset.mem_Ico.mpr ⟨by change floor≤j; omega,by change j<top; omega⟩))
    have fits := Nat.mul_le_mul_right d (accept_size B (A i.val).out tag.value)
    rw [Nat.add_mul,Nat.one_mul] at fits
    have nlow : floor≤nxt := by omega
    refine ⟨_,test,ubFr.mono sub,vu.trans (ubFr.mono (sub.trans (Finset.union_subset_union Finset.subset_union_right (by rfl)))),nxt,nlow,?_,bptr,?_,?_,?_⟩ <;>
      simpa only [A,tag,segment_next,Bind.bind] using (by first | exact origin.trans room | exact nR | exact pack | exact bill)
  have init : I 0 v := ⟨SameOutside.refl _ _,top,by omega,by simp [A,segment],acceptedP,count,fun i => Fin.elim0 i,cash⟩
  have free (r : R) (ok : r.val∉testRegs) : r.val∉W := Finset.notMem_union.mpr ⟨ok,fun hit => by
    have := r.isLt; rcases Finset.mem_union.mp hit with x|x <;> have lo := (Finset.mem_Ico.mp x).1 <;>
      first | change dp≤_ at lo; omega | change floor≤_ at lo; omega⟩
  obtain ⟨u,go,_,state⟩ := times_path 228 229 Sort.n testKey ts.length I W (by decide) (by decide) (by decide) (by decide)
    (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable step v init (by simpa only [card] using len) lit.1 lit.2.1
  obtain ⟨fr,bp,low,room,ptr,ct,buf,bill⟩ := state
  have full : A ts.length=⟨t.out,ops+t.localOps,t.calls,max pk t.peak⟩ := by dsimp only [A]; rw [segment_eval,List.take_length,sorted_values]
  exact ⟨_,bp,go,fr,low,by simpa only [full] using room,ptr,by simpa only [full] using ct,by simpa only [full] using buf,by simpa only [full] using bill⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
