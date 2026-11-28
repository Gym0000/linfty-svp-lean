import LinftySVP.Layered.Impl.Terminal.GroupReservation

/-! The complete beginGroup fragment on a suffix of the sorted directory.
An empty suffix recovers the parked incumbent. A live light or heavy group
publishes its exact setup charge and a strictly greater next-group index. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
open Algorithm Structured Model Kit Termination Search.Terminal
open private Machine.countGroup Machine.finish from LinftySVP.Layered.Impl.Terminal.Next

def openFields : List Load := [(140,20),(141,30),(146,14),(150,10),(156,9)]
def openOps := loads openFields++[Named.Op.sub (145 : Fin 256) 141 140]
def beginWrites (s : ℕ) := loadWrites openFields ∪ ({145,4,16,18,25,245,ctl}:Finset ℕ) ∪ groupWrites s

structure Slots (s n i T L r fee best stride : ℕ) (m : Memory) : Prop where
  rest : Bootstrap.Restored s m
  current : m (s+20)=i
  total : m (s+30)=T
  records : m (s+14)=r
  left : m (s+10)=L
  pitch : m (s+9)=((2^n : ℕ):ℤ)
  rate : m (s+8)=fee
  incumbent : m (s+1)=best
  size : m (s+2)=stride

private theorem open_path {s n i T L r fee best stride : ℕ} {m : Memory} (st : Slots s n i T L r fee best stride m)
    (lo : 257 < s) :
    let u := evalBlock openOps m
    RawPath (block openOps) m u 16 ∧ SameOutside (loadWrites openFields ∪ {145}) m u ∧
      Start s n i T L r fee u ∧ u 145=(T : ℤ)-i := by
  have valid : ∀ t ∈ openFields, t.1.val≠244 ∧ t.1.val≠245 := by
    intro t h; simp only [openFields,List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  let x := evalBlock (loads openFields) m
  obtain ⟨f,fields⟩ := loaded openFields m st.rest.spill lo valid (by decide)
  let sub : Ops := [.sub 145 141 140]
  have g := block_frame (D := {145}) sub x (by decide)
  have a : x 140=i := (fields (140,20) (by decide)).trans st.current
  have b : x 141=T := (fields (141,30) (by decide)).trans st.total
  have fg := f.union_trans g
  refine ⟨raw_block _ _ (by decide),?_,?_,?_⟩ <;> rw [openOps,Merge.Signed.eval_append]
  · exact fg
  · exact ⟨⟨(fg 240 (by decide)).trans st.rest.zero,(fg 241 (by decide)).trans st.rest.one,(fg 242 (by decide)).trans st.rest.two,
      (fg 243 (by decide)).trans st.rest.three,(fg 244 (by decide)).trans st.rest.spill⟩,
      (g _ (by decide)).trans a,(g _ (by decide)).trans b,(g _ (by decide)).trans ((fields (150,10) (by decide)).trans st.left),
      (g _ (by decide)).trans ((fields (146,14) (by decide)).trans st.records),(g _ (by decide)).trans ((fields (156,9) (by decide)).trans st.pitch),
      (fg _ (by simp [loadWrites,openFields,loadReg]; omega)).trans st.rate⟩
  · change evalBlock sub x 145=_; simp [sub,evalBlock,Named.Op.lower,bank,Op.eval,b,a]

private theorem finish_path {s best stride : ℕ} {m : Memory} (sp : m 244=s) (low : 257 < s) (bestPtr : m (s+1)=best) (size : m (s+2)=stride) :
    ∃ u, RawPath (Machine.finish false) m u 8 ∧ SameOutside ({245,16,18,25,4}:Finset ℕ) m u ∧
      u 16=(best : ℤ) ∧ u 18=(stride : ℤ) ∧ u 25=0 ∧ u 4=0 := by
  let ls : List Load := [(16,1),(18,2)]
  have valid : ∀ t ∈ ls, t.1.val≠244 ∧ t.1.val≠245 := by
    intro t h; simp [ls] at h; rcases h with rfl|rfl <;> decide
  obtain ⟨f,load⟩ := loaded ls m sp low valid (by decide)
  let x := evalBlock (loads ls) m
  let ops : Ops := [.const 25 0,.const 4 0]
  have g := block_frame (D := {25,4}) ops x (by decide)
  have text : Machine.finish false=block (loads ls++ops) := rfl
  rw [text]
  refine ⟨_,raw_block _ _ (by decide),?_,?_,?_,?_,?_⟩ <;> rw [Merge.Signed.eval_append]
  · exact (f.union_trans g).mono (by decide)
  · exact (g 16 (by decide)).trans ((load (16,1) (by decide)).trans bestPtr)
  · exact (g 18 (by decide)).trans ((load (18,2) (by decide)).trans size)
  all_goals change evalBlock ops x _=_; simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

def Begins (s n i L fee best stride : ℕ) (xs : List Radix.Record) (u : Memory) : Prop :=
  match xs with
  | [] => u 16=(best : ℤ) ∧ u 18=(stride : ℤ) ∧ u 25=0 ∧ u 4=0
  | x::tl =>
    let run := front x.key (x::tl)
    Ready s n i run.length (leftCount L run) fee u ∧ 0 < run.length ∧ run.length ≤ (x::tl).length

theorem begin_group {s n i T L r fee best stride : ℕ} {m : Memory} (xs : List Radix.Record)
    (st : Slots s n i T L r fee best stride m) (len : i+xs.length=T) (lo : 257<s) (rl : 257<r)
    (table : Sort.Pairs m (r+2*i) xs) :
    ∃ u k, RawPath Machine.beginGroup m u k ∧ k ≤ 21*xs.length+64 ∧
      SameOutside (beginWrites s) m u ∧ Begins s n i L fee best stride xs u := by
  let v := evalBlock openOps m
  obtain ⟨start,f,data,test⟩ := open_path st lo
  have heap (j : ℕ) (hi : 256 < j) := f j (by simp [loadWrites,openFields,loadReg]; omega)
  have pre : SameOutside (beginWrites s) m v := f.mono (by
    intro j hj; apply Finset.mem_union_left
    rcases Finset.mem_union.mp hj with h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ ((by decide : ({145}:Finset ℕ) ⊆ {145,4,16,18,25,245,ctl}) h))
  cases xs with
  | nil =>
    have neg : ¬0 < v 145 := by rw [show v 145=(T : ℤ)-i from test]; simp only [List.length_nil,Nat.add_zero] at len; omega
    obtain ⟨u,run,g,src,ss,tag,exit_⟩ := finish_path data.constants.spill lo ((heap _ (by omega)).trans st.incumbent) ((heap _ (by omega)).trans st.size)
    have choice := RawPath.no (r := (145 : Fin 256)) (a := Machine.countGroup) neg run
    have mid : ({245,16,18,25,4}:Finset ℕ) ⊆ beginWrites s :=
      (by decide : ({245,16,18,25,4}:Finset ℕ) ⊆ {145,4,16,18,25,245,ctl}).trans (Finset.subset_union_right.trans Finset.subset_union_left)
    have ctlIn : ctl ∈ beginWrites s := Finset.mem_union_left _ (Finset.mem_union_right _ (by decide))
    refine ⟨_,_,start.seq (choice.seq (.skip _)),by decide,(pre.trans (g.mono mid)).update ctlIn 1,?_⟩
    · simpa [Begins,Finsupp.update_apply,show ctl=256 by rfl] using (show u 16=(best : ℤ) ∧ u 18=(stride : ℤ) ∧ u 25=0 ∧ u 4=0 from ⟨src,ss,tag,exit_⟩)
  | cons x xs =>
    have pos : 0 < v 145 := by rw [show v 145=(T : ℤ)-i from test]; simp only [List.length_cons] at len; omega
    have stored := table.keep (fun j hj _ => heap j (by omega))
    obtain ⟨u,k,body,b,g,ready⟩ := count_group x xs data len lo rl stored
    refine ⟨u,_,start.seq ((RawPath.yes (r := (145 : Fin 256)) (b := Machine.finish false) pos body).seq (.skip u)),
      by omega,pre.trans (g.mono Finset.subset_union_right),ready,by simp [front],(List.takeWhile_sublist _).length_le⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount
