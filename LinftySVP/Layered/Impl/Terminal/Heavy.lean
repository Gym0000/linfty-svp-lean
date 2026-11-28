import LinftySVP.Layered.Impl.Terminal.HeavyStep

/-! Checked binary rank lookup down to the stable leaf's original right ID.
Every hop and the final ID load have a real address, width, step and frame bound. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy
open Algorithm Structured Kit Merge Search Moments Search.Terminal

structure Bucket (w : Window) (src : Memory) {N : ℕ} (p : ℕ) (ids : List (Fin N)) : Prop where
  above : 256 < p
  room : p < w.hi
  elements : ∃ start, src p = (start : ℕ) ∧ 256 < start ∧ start+ids.length ≤ w.hi ∧
    ∀ i : Fin ids.length, src (start+i.val) = (ids[i.val].val : ℤ)

def Stored (w : Window) (src : Memory) {N : ℕ} :
    {n : ℕ} → PackedQueryTree (Fin N) 2 n → ClassVector 2 n → ℕ → Prop
  | 0, bucket, .nil, p => Bucket w src p bucket
  | _+1, (_,cs), .cons _ u, p => ∃ left right,
    Branch w src p (Retrieval.count cs[0] u) left right ∧
      Stored w src cs[0] u left ∧ Stored w src cs[1] u right

private structure Selected (w : Window) (src : Memory) {N : ℕ} (id : Fin N) (m : Memory) : Prop where
  entry : ∃ p k start, Cursor m 0 p k ∧ 256 < p ∧ p < w.hi ∧ 256 < start ∧ start+k < w.hi ∧
    src p = (start : ℤ) ∧ src (start+k) = (id.val : ℤ)

private theorem transferFrame (m : Memory) : SameOutside scratch m (m.update ctl 1) :=
  (SameOutside.refl _ _).update (by simp [scratch]) 1

private theorem keepCursor {m : Memory} {n p k : ℕ} (c : Cursor m n p k) : Cursor (m.update ctl 1) n p k := by
  obtain ⟨depth,one,two,ptr,rank⟩ := c
  constructor <;> simp [Finsupp.update_apply,show ctl = 256 by rfl,depth,one,two,ptr,rank]

private theorem loop_path {w : Window} {src m : Memory} {n N p k : ℕ} {t : PackedQueryTree (Fin N) 2 n}
    (u : ClassVector 2 n) (id : Fin N) (stored : Stored w src t u p)
    (item : Retrieval.select t u k = some id) (cur : Cursor m n p k)
    (same : SameOutside scratch src m) (kr : k ≤ w.hi) (dr : n ≤ w.hi) (reg : ctl < w.hi) :
    ∃ z j, Steps w (.whilePos 103 body) m z j ∧ j ≤ 12*n+3 ∧
      SameOutside scratch m z ∧ Selected w src id z := by
  induction u generalizing p k m with
  | nil =>
    change t[k]? = some id at item
    obtain ⟨hk,eqn⟩ := List.getElem?_eq_some_iff.mp item
    obtain ⟨lo,cap,start,addr,high,room,read⟩ := stored
    have actual := read ⟨k,hk⟩
    change src (start+k) = (t[k].val : ℤ) at actual
    rw [eqn] at actual
    have depth := cur.depth
    change m 103 = 0 at depth
    have path := Steps.whileDone (r := (103 : Fin 256)) (m := m) (w := w) (body := body)
      (by change ¬0 < m 103; omega) reg (by change bits (m 103) ≤ _; rw [depth]; exact Nat.zero_le _)
    exact ⟨_,3,path,by decide,transferFrame _,⟨p,k,start,keepCursor cur,lo,cap,high,by omega,addr,actual⟩⟩
  | @cons n a u ih =>
    rcases t with ⟨counts,cs⟩
    obtain ⟨left,right,branch,zero,one⟩ := stored
    let c := Retrieval.count cs[0] u
    obtain ⟨v,i,step,cost,frame,newCur⟩ := body_path cur branch same kr dr
    have nextK : nextRank k c ≤ k := by unfold nextRank; split <;> omega
    change (if k < c then Retrieval.select cs[0] u k else
      if a.val = 0 then none else Retrieval.select cs[1] u (k-c)) = some id at item
    have next : ∃ t' : PackedQueryTree (Fin N) 2 n,
        Stored w src t' u (nextPtr k c left right) ∧ Retrieval.select t' u (nextRank k c) = some id := by
      by_cases first : k < c
      · refine ⟨cs[0],by simpa [nextPtr,first] using zero,?_⟩
        rw [nextRank,ite_eq_left first]
        simpa only [ite_eq_left first] using item
      · by_cases digit : a.val = 0
        · simp only [ite_eq_right first,ite_eq_left digit,reduceCtorEq] at item
        · refine ⟨cs[1],by simpa [nextPtr,first] using one,?_⟩
          simpa only [ite_eq_right first,ite_eq_right digit,nextRank] using item
    obtain ⟨t',st,eqn⟩ := next
    have all := frame.trans (transferFrame v)
    obtain ⟨z,j,rest,count,zframe,out⟩ := ih st eqn (keepCursor newCur)
      (same.trans all) (nextK.trans kr) (by omega)
    have dep := cur.depth
    have path := Steps.whileMore (r := (103 : Fin 256)) (m := m) (by change 0 < m 103; rw [dep]; positivity)
      reg (by change bits (m 103) ≤ _; rw [dep]; exact Rank.address_word w dr) step rest
    exact ⟨z,_,path,by omega,all.trans zframe,out⟩

theorem select_path {w : Window} {m : Memory} {n N p k : ℕ} {t : PackedQueryTree (Fin N) 2 n}
    (u : ClassVector 2 n) (id : Fin N) (stored : Stored w m t u p)
    (item : Retrieval.select t u k = some id) (cur : Cursor m n p k)
    (kr : k ≤ w.hi) (dr : n ≤ w.hi) (idsFit : N ≤ w.hi) (reg : ctl < w.hi) :
    ∃ z ticks, Steps w code m z ticks ∧ ticks ≤ 12*n+6 ∧ SameOutside scratch m z ∧
      z 109 = (id.val : ℤ) := by
  obtain ⟨v,j,walk,cost,frame,found⟩ := loop_path u id stored item cur (SameOutside.refl _ _) kr dr reg
  obtain ⟨p,k,start,c,lo,cap,above,room,head,number⟩ := found.entry
  have address := (frame _ (high lo)).trans head
  have actual := (frame _ (high (i := start+k) (by omega))).trans number
  have ptr := c.ptr
  have rank := c.rank
  have idWidth := id.isLt.trans_le idsFit
  let ops : List Words.Instruction :=
    [.load 110 107 p start,.add 110 110 108 start k,.load 109 110 (start+k) id.val]
  have valid : Words.valid w scratch ops v := by
    simp [ops,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,scratch,Finsupp.update_apply,ptr,rank,address]
    have ne : start+k ≠ 110 := by omega
    simp [ne,actual]
    omega
  obtain ⟨safe,touched,replay⟩ := Words.trace reg valid
  change safeBlock w readId v at safe
  change writesIn scratch readId v at touched
  change evalBlock readId v = Words.replay ops v at replay
  exact ⟨_,j+3,walk.seq (Steps.block _ safe),by omega,frame.trans (evalBlock_frame touched),by
    simp [replay,ops,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value]⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy
