import LinftySVP.Layered.Impl.Build.PlaceVectors
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open Merge.Words
open private Controller.flags from LinftySVP.Layered.Impl.Build.NodeEntry

def entrySource (x : Ctx) (i k : ℕ) := if k = 0 then x.wire i else x.marker i
def entryLength (x : Ctx) (k : ℕ) := x.common.length + (if k = 0 then 2*x.a.n else 1)

private def flagWrites : Finset ℕ := {165,166,167,168,256}

private theorem flag_block {w : Window} {m : Memory} (a b : ℕ) (ptr add : Fin 256)
    (p l e : ℕ) (pi : m ptr.val = p) (len : m 156 = l) (extra : m add.val = e)
    (zero : m 149 = 0) (np : ptr.val < 165) (na : add.val < 165) (ap : a ≤ 1) (bp : b ≤ 1)
    (hp : p ≤ w.hi) (hc : l+e ≤ w.hi) (hi : 256 < w.hi) :
    let ops : Ops := [.const 167 (a : ℤ),.const 168 (b : ℤ),Controller.copy 165 ptr,.add 166 156 add]
    let t := evalBlock ops m
    Steps w (block ops) m t 4 ∧ SameOutside flagWrites m t ∧
      t 167 = a ∧ t 168 = b ∧ t 165 = p ∧ t 166 = (l+e : ℕ) := by
  let tr : List Instruction := [.lit 167 a,.lit 168 b,.add 165 ptr 149 p 0,.add 166 156 add l e]
  have ok : Merge.Words.valid w flagWrites tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.dest,
      Instruction.value,Finsupp.update_apply,flagWrites,pi,len,extra,zero] <;> omega
  obtain ⟨safe,fr,ev⟩ := Merge.Words.trace hi ok
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  change evalBlock [.const 167 (a : ℤ),.const 168 (b : ℤ),Controller.copy 165 ptr,.add 166 156 add] m = _ at ev
  rw [ev]
  simp [tr,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply]

private theorem flags_path {x : Ctx} {i k : ℕ} {m : Memory} (live : i ≤ x.k.val) (small : k ≤ treeDepth x.a.n)
    (p : PagePointers x i m) (level : m 158 = k) (one : m 150 = 1) (zero : m 149 = 0)
    (len : m 156 = x.common.length) (width : m 154 = (2*x.a.n : ℕ)) :
    ∃ u j, Steps x.w Controller.flags m u j ∧ j ≤ 7 ∧ SameOutside flagWrites m u ∧
      u 167 = leafFlag (entryTop x.a.n k) ∧ u 168 = shiftFlag (entryTop x.a.n k) ∧
      u 165 = entrySource x i k ∧ u 166 = entryLength x k := by
  obtain ⟨b,lo,cur,mid,mark,tail⟩ := x.port_order i
  have cap := x.vector_room live
  have high := x.child_room
  have above := x.w.above
  have room : ctl < x.w.hi := by change 256 < _; omega
  have test : bits (m 158) ≤ (x.w.env 0).width := level ▸ Merge.Rank.address_word _ (small.trans (depth_in_window x))
  cases k with
  | zero =>
    obtain ⟨path,fr,ll,ss,src,n⟩ := flag_block (w := x.w) 1 0 162 154 _ _ _
      p.wire len width zero (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) room
    have run := Steps.ifFalse (r := (158 : Fin 256)) (a := block [.const 167 0,.const 168 1,
      Controller.copy 165 161,.add 166 156 150]) (by change ¬0 < m 158; omega) room test path
    let z := evalBlock [.const 167 1,.const 168 0,Controller.copy 165 162,.add 166 156 154] m
    have keep (r : ℕ) (h : r < 256) : (z.update ctl 1) r = z r := by
      simp [Finsupp.update_apply,show ctl = 256 from rfl,show r ≠ 256 by omega]
    exact ⟨_,7,run,le_rfl,fr.update (a := ctl) (by decide) _,(keep 167 (by decide)).trans ll,
      (keep 168 (by decide)).trans ss,(keep 165 (by decide)).trans src,(keep 166 (by decide)).trans n⟩
  | succ k =>
    obtain ⟨path,fr,ll,ss,src,n⟩ := flag_block (w := x.w) 0 1 161 150 _ _ _
      p.marker len (show m 150 = ((1 : ℕ) : ℤ) from one) zero (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) room
    have run := Steps.ifTrue (r := (158 : Fin 256)) (b := block [.const 167 1,.const 168 0,
      Controller.copy 165 162,.add 166 156 154]) (by change 0 < m 158; omega) room test path
    exact ⟨_,5,run,by decide,fr,ll,ss,src,n⟩

private theorem begin_mark {w : Window} {m : Memory} (b f mark : ℕ) (low : 257 < b) (bf : b ≤ f)
    (high : f+14 ≤ mark) (cap : mark < w.hi) (one : m 150 = 1) (base : m 151 = b)
    (pg : m 164 = f) (mk : m 161 = mark) :
    let ops : Ops := [.store 161 150,.store 151 164] ++ Controller.cursor 164 8
    let t := evalBlock ops m
    Steps w (block ops) m t 4 ∧ SameOutside ({b,mark,170} : Finset ℕ) m t ∧
      t b = f ∧ t mark = 1 ∧ t 170 = (f+8 : ℕ) := by
  let tr : List Instruction := [.store 161 150 mark 1,.store 151 164 b f,.lit 170 8,.add 170 164 170 f 8]
  have ok : Merge.Words.valid w {b,mark,170} tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.dest,
      Instruction.value,Finsupp.update_apply,one,base,pg,mk] <;> omega
  obtain ⟨safe,fr,ev⟩ := Merge.Words.trace (by change 256 < _; omega) ok
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  change evalBlock ([.store 161 150,.store 151 164] ++ Controller.cursor 164 8) m = _ at ev
  rw [ev]
  simp (disch := omega) [tr,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply] <;> omega

def markWrites (x : Ctx) (i : ℕ) := Finset.Ico 3 257 ∪ {x.base,x.marker i} ∪ Finset.Ico (x.slot i+8) (x.slot i+14)

structure Marked (x : Ctx) (i k : ℕ) (m : Memory) : Prop where
  active : m x.base = x.slot i
  marker : m (x.marker i) = 1
  fields : Stored m (x.slot i+8) [leafFlag (entryTop x.a.n k),shiftFlag (entryTop x.a.n k),
    (entrySource x i k : ℤ),(entryLength x k : ℤ),(k : ℤ),0]
  guard : m 4 = 1

theorem mark_entry {x : Ctx} {i k : ℕ} {m : Memory} (live : i ≤ x.k.val) (small : k ≤ treeDepth x.a.n)
    (p : PagePointers x i m) (level : m 158 = k) (page : m 164 = x.slot i) (base : m 151 = x.base)
    (one : m 150 = 1) (zero : m 149 = 0) (len : m 156 = x.common.length) (width : m 154 = (2*x.a.n : ℕ)) :
    ∃ u j, Steps x.w Controller.markEntry m u j ∧ j ≤ 24 ∧ SameOutside (markWrites x i) m u ∧ Marked x i k u := by
  obtain ⟨b,lo,cur,mid,mark,tail⟩ := x.port_order i
  have cap := x.vector_room live
  have high := x.child_room
  have above := x.w.above
  have fk : k ≤ x.w.hi := small.trans (depth_in_window x)
  obtain ⟨t,j,flags,cost,fr,leaf,shift,src,amount⟩ := flags_path live small p level one zero len width
  obtain ⟨init,fi,active,hasMark,cursor⟩ := begin_mark (w := x.w) x.base (x.slot i) (x.marker i)
    (by omega) lo (by omega) (by omega) ((fr 150 (by decide)).trans one)
    ((fr 151 (by decide)).trans base) ((fr 164 (by decide)).trans page) ((fr 161 (by decide)).trans p.marker)
  let a := evalBlock ([.store 161 150,.store 151 164] ++ Controller.cursor 164 8) t
  have keep (r : ℕ) (rlo : r < 170) : a r = t r := fi r (by simp; omega)
  let xs : List (Moves.Reg × ℕ) := [(167,if k=0 then 1 else 0),(168,if k=0 then 0 else 1),
    (165,entrySource x i k),(166,entryLength x k),(158,k),(149,0)]
  have start := keep 167 (by decide) |>.trans leaf
  have ph := keep 168 (by decide) |>.trans shift
  have ll : a 167 = ((if k=0 then 1 else 0 : ℕ) : ℤ) := by by_cases h : k=0 <;> simpa [entryTop,leafFlag,h] using start
  have ss : a 168 = ((if k=0 then 0 else 1 : ℕ) : ℤ) := by by_cases h : k=0 <;> simpa [entryTop,shiftFlag,h] using ph
  have asrc := (keep 165 (by decide)).trans src
  have alen := (keep 166 (by decide)).trans amount
  have ak := (keep 158 (by decide)).trans ((fr 158 (by decide)).trans level)
  have az := (keep 149 (by decide)).trans ((fr 149 (by decide)).trans zero)
  have sh : entrySource x i k ≤ x.w.hi := by unfold entrySource; split <;> omega
  have lh : entryLength x k ≤ x.w.hi := by unfold entryLength; split <;> omega
  have lh0 : (if k=0 then 1 else 0 : ℕ) ≤ x.w.hi := by split <;> omega
  have lh1 : (if k=0 then 0 else 1 : ℕ) ≤ x.w.hi := by split <;> omega
  have input (r) (hr : r ∈ xs) : r.1.val ≠ 170 ∧ a r.1.val = r.2 ∧ r.2 ≤ x.w.hi := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by dsimp only; decide,?_,?_⟩
    all_goals first | exact ll | exact ss | exact asrc | exact alen | exact ak | exact az | exact sh | exact lh | exact lh0 | exact lh1 | exact fk | exact Nat.zero_le _
  obtain ⟨z,store,fw,arr,_⟩ := Moves.store_path (w := x.w) xs (x.slot i+8) a cursor
    ((keep 150 (by decide)).trans ((fr 150 (by decide)).trans one))
    (by omega) (by change x.slot i+8+6 ≤ _; omega) input
  have tailStep : Steps x.w (.atom (.const (4 : Fin 256) 1)) z (z.update 4 1) 1 := by
    apply Steps.atom _ (by intro j h; cases h)
    change (∀ a ∈ [4], a < x.w.hi) ∧ ∀ v ∈ [1], bits v ≤ _
    have word : bits 1 ≤ (x.w.env 0).width := by change 1 ≤ _; simp [Window.env]
    simp [word]; omega
  have total : SameOutside (markWrites x i) m (z.update 4 1) := by
    apply (fr.mono ?_).trans ((fi.mono ?_).trans ((fw.mono ?_).update (a := 4) ?_ 1))
    · intro a h; simp [flagWrites,markWrites,Finset.mem_Ico] at h ⊢; omega
    · intro a h; simp [markWrites,Finset.mem_Ico] at h ⊢; omega
    · intro a h; simp [Moves.storeWrites,xs,markWrites,Finset.mem_Ico] at h ⊢; omega
    · simp [markWrites]
  have untouched (a : ℕ) (h : a ≠ 4) : (z.update 4 1) a = z a := SameOutside.update_singleton z 4 1 a (by simpa using h)
  refine ⟨_,_,flags.seq (init.seq (store.seq tailStep)),by change j+(4+(2*6+1)) ≤ _; omega,total,
    ⟨?_,?_,?_,by simp⟩⟩
  · exact (untouched _ (by omega)).trans ((fw x.base (by
      change x.base ∉ insert 170 (Finset.Ico (x.slot i+8) (x.slot i+8+6)); simp; omega)).trans active)
  · exact (untouched _ (by omega)).trans ((fw (x.marker i) (by
      change x.marker i ∉ insert 170 (Finset.Ico (x.slot i+8) (x.slot i+8+6)); simp; omega)).trans hasMark)
  · have kept := arr.keep (u := z.update 4 1) (by intro a hh _; simp [Finsupp.update_apply,show a ≠ 4 by omega])
    by_cases hk : k=0 <;> simpa [xs,hk,entryTop,leafFlag,shiftFlag] using kept

end LinftySVP.Layered.Main.Impl.Build
