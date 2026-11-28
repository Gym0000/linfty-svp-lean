import LinftySVP.Layered.Impl.Terminal.ExactSeek
import LinftySVP.Layered.Impl.Terminal.CheckedPositions
import LinftySVP.Layered.Impl.Terminal.NextSuccess

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}

theorem ScanOutcome.reprice {d : GroupView w n L R} {fee dst xs ps old new m u t j}
    (o : ScanOutcome d fee dst xs ps old t m u) (pay : j+old ≤ t+new) : ScanOutcome d fee dst xs ps new j m u := by
  rcases o with ⟨g,i,k,hi,r,ticket,addr,cap,list,price⟩|⟨g,empty,next,price⟩
  · exact Or.inl ⟨g,i,k,hi,r,ticket,addr,cap,list,by omega⟩
  · exact Or.inr ⟨g,empty,next,by omega⟩

theorem exact_after_positions (d : GroupView w n L R) {i k fee dst B cnt : ℕ} {xs : List Radix.Record} {m v : Memory} {stage : Text}
    (env : GroupCount.Priced.Limits w d.tables.spill n (d.stop+xs.length) L d.storage.records fee B)
    (values : GroupCount.Priced.Values w (d.stop+xs.length) B xs) (target : dst ≤ w.hi)
    (h : Heap d m) (suffix : Remainder d fee dst xs m) (r : Bootstrap.Restored d.tables.spill m)
    (path : Steps w stage m v cnt) (f : SameOutside (NoPairs.setupWrites d.tables.spill) m v)
    (ix : i ≤ d.lefts.length) (rk : k ≤ d.maxRank)
    (row : v (d.tables.spill+24)=((d.first+i : ℕ):ℤ)) (pos : v (d.tables.spill+25)=(d.position k : ℤ)) :
    ∃ u t, Steps w (.seq stage Machine.seek) m u t ∧
      ScanOutcome d fee dst xs (d.pairsFrom i k) (d.potential i k*rowCost n+cnt+25) t m u := by
  let s := d.tables.spill
  have low : 257 < s := d.tables.low
  have scoped_ : NoPairs.setupWrites s ⊆ navWrites s := Finset.union_subset_union (by decide : ({140,141,145,151,245}:Finset ℕ) ⊆ navRegs)
    (by intro j hj; simp only [mutableSlots,Finset.mem_insert,Finset.mem_singleton] at hj ⊢; tauto)
  have cells (j : ℕ) (lo : s ≤ j) (off : j ∉ mutableSlots s) := f j (by
    simp only [NoPairs.setupWrites,mutableSlots,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at off ⊢; omega)
  have view := h.keep (fun j lo _ off => cells j lo off)
  have tail := suffix.dynamic cells
  have reg (j : ℕ) (range : 240 ≤ j ∧ j ≤ 244) := f j (by simp [NoPairs.setupWrites]; omega)
  have saved : Bootstrap.Restored s v := ⟨(reg 240 (by decide)).trans r.zero,(reg 241 (by decide)).trans r.one,
    (reg 242 (by decide)).trans r.two,(reg 243 (by decide)).trans r.three,(reg 244 (by decide)).trans r.spill⟩
  obtain ⟨read,g,cursor⟩ := seek_entry view saved ix rk row pos
  have bank : entryRegs ⊆ navWrites s := (by decide : entryRegs ⊆ navRegs).trans Finset.subset_union_left
  have fields := view.keep (fun j a _ _ => entry_high g j (by omega))
  have rest := tail.heap_keep (fun j a => entry_high g j (by omega))
  obtain ⟨u,t,walk,out⟩ := exact_seek d env values target ix rk fields cursor rest
  have run := path.seq (read.seq (walk.seq (Steps.skip w u)))
  have frame := (f.mono scoped_).trans (g.mono bank)
  have more := out.prepend (j := cnt+25) (new := d.potential i k*rowCost n+cnt+25) frame (by omega)
  exact ⟨u,_,run,by simpa only [Nat.add_zero,Nat.add_assoc] using more⟩

theorem exact_choose (d : GroupView w n L R) (report : Bool) {i k fee dst B : ℕ} {xs : List Radix.Record} {m : Memory}
    (env : GroupCount.Priced.Limits w d.tables.spill n (d.stop+xs.length) L d.storage.records fee B)
    (values : GroupCount.Priced.Values w (d.stop+xs.length) B xs) (target : dst ≤ w.hi)
    (view : Heap d m) (suffix : Remainder d fee dst xs m) (r : Bootstrap.Restored d.tables.spill m)
    (phase : m 120=(if report then 2 else 1)) (flag : m 121=(if report then 1 else 0))
    (resume : report=true → i ≤ d.lefts.length ∧ k+1 ≤ d.maxRank ∧ m (d.tables.spill+24)=((d.first+i : ℕ):ℤ) ∧
      m (d.tables.spill+25)=(d.position k : ℤ)) :
    let a := if report then i else 0
    let j := if report then k+1 else 0
    ∃ u t, Steps w chooseNext m u t ∧ ScanOutcome d fee dst xs (d.pairsFrom a j) (d.potential a j*rowCost n+45) t m u := by
  have low := d.tables.low; have room := env.spill
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have one := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  cases report with
  | false =>
    dsimp only [Bool.false_eq_true,if_false]
    obtain ⟨v,setup,f,row,pos⟩ := checked_positions view r
    have saved : v (d.tables.spill+24)=((d.first+0 : ℕ):ℤ) := by simpa using row
    obtain ⟨u,t,route,out⟩ := exact_after_positions d env values target view suffix r setup f (i := 0) (k := 0) (Nat.zero_le _) (Nat.zero_le _) saved pos
    change m 120=1 at phase; change m 121=0 at flag
    have a := Steps.ifTrue (r := (120 : Fin 256)) (b := Machine.beginGroup) (by change 0 < m 120; omega) top (show bits (m 120) ≤ _ from phase ▸ one) route
    have b := Steps.ifFalse (r := (121 : Fin 256)) (a := Machine.seqs [block resumeOps,Machine.seek]) (by change ¬0 < m 121; omega) top
      (show bits (m 121) ≤ _ from flag ▸ Nat.zero_le _) a
    exact ⟨_,_,b,out.control.reprice (by change 1+(1+t)+2+(d.potential 0 0*rowCost n+16+25) ≤ t+(d.potential 0 0*rowCost n+45); omega)⟩
  | true =>
    dsimp only [if_true]
    obtain ⟨ix,kb,row,pos⟩ := resume rfl
    obtain ⟨step,f,rank⟩ := resume_positions r ix kb pos
    have fr : SameOutside (NoPairs.setupWrites d.tables.spill) m _ := f.mono (by
      intro j hj; simp only [skipWrites,NoPairs.setupWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hj ⊢; tauto)
    have saved := (f (d.tables.spill+24) (by simp [skipWrites]; omega)).trans row
    obtain ⟨u,t,body,out⟩ := exact_after_positions d env values target view suffix r step fr ix kb saved rank
    have block_ : Steps w (Machine.seqs [block resumeOps,Machine.seek]) m u t := by
      refine Merge.Sequence.transport ?_ body
      intro pc
      simp only [Machine.seqs,List.foldr_cons,List.foldr_nil,lowered,Named.Stmt.lower,fragment_seq,
        show ∀ p, fragment ctl .skip p=[] from fun _ => rfl,List.append_nil]
    change m 121=1 at flag
    have chosen := Steps.ifTrue (r := (121 : Fin 256)) (b := .ifPos 120 (.seq Machine.startRows Machine.seek) Machine.beginGroup)
      (by change 0 < m 121; omega) top (show bits (m 121) ≤ _ from flag ▸ one) block_
    exact ⟨u,_,chosen,out.reprice (by change 1+t+(d.potential i (k+1)*rowCost n+7+25) ≤ t+(d.potential i (k+1)*rowCost n+45); omega)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
