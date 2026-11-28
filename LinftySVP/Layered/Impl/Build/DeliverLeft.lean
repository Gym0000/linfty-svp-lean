import LinftySVP.Layered.Impl.Build.LeftSetup

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open private Controller.startRight from LinftySVP.Layered.Impl.Build.Controller

private theorem left_data {x : Ctx} (k : ℕ) (c p v : Vec x.a.n) (t : Top x.a.n) (fs : List (Susp x.a.n)) (ys : List (Vec x.a.n))
    (listWidth : WordBound x.a (listWords ys))
    (rightWidth : WordBound x.a (wordsV (reduceCoset x.basis (v-p))))
    {m : Memory} (f : Frame x ⟨k,c,t,⟨p,v,none⟩::fs⟩ m) (br : Back x (0::listWords ys) m)
    (sup : Except.ok ys ∈ (build x.a.S x.d k c).value.support)
    (regs : ParentReady x fs.length k 0 (listWords ys).length m) :
    ∃ u j, Steps x.w Controller.startRight m u j ∧ j ≤ 8*(listWords ys).length+
      8*(x.common.length+4*x.a.n)+65 ∧ SameOutside (areaWrites x fs.length (fs.length+1)) m u ∧
      EntryData x (fs.length+1) k (reduceCoset x.basis (v-p)) u ∧ Ancestor x fs.length (k+1) ⟨p,v,some ys⟩ u := by
  let i := fs.length
  change ParentReady x i k 0 (listWords ys).length m at regs
  let z := reduceCoset x.basis (v-p)
  let node : Node x.a.n := ⟨k,z,entryTop _ k,⟨p,v,some ys⟩::fs⟩
  have good : node.Good x := deliver_good x _ f.valid ys sup
  have dep : k+(i+1) = x.k.val := f.valid.depth
  have small : k ≤ treeDepth x.a.n := by have := x.k.isLt; omega
  have anc : Ancestor x i (k+1) ⟨p,v,none⟩ m := by
    have h := f.ancestors 0 (by simp)
    change Ancestor x ((i+1)-1-0) (k+1+0) ⟨p,v,none⟩ m at h
    simpa only [Nat.add_one_sub_one,Nat.sub_zero,Nat.add_zero] using h
  obtain ⟨b,cur,l,r,ma,wi,ta,ls,room⟩ := page_order x i
  have above := x.w.above
  have low := x.base_low
  have fits := x.frame_room i (build_length _ _ _ _ _ sup) (ys := []) (Nat.zero_le _)
  obtain ⟨a,e,move,set,fu,args,side,arr,below⟩ := left_switch (listWords ys) regs br
    listWidth (by omega) (by omega) small
  have original := f.call.payload.keep (u := e) (fun a' lo hi => below _ (by omega)
    (by unfold Ctx.base at b; omega) (by unfold Ctx.base at b; omega))
  have off := anc.right.data.keep (u := e) (fun a' lo hi => below _ (by omega)
    (by rw [vector_length] at hi; omega) (by omega))
  obtain ⟨u,j,enter,hj,fe,data⟩ := enter_page (i := i+1) z (by omega) small
    args.zero args.one args.base args.width args.len args.level args.page args.original args.right off original (by omega) (by unfold Ctx.current; omega) rightWidth
  have earlier (a' : ℕ) (lo : x.slot i+8 ≤ a') (hi : a' < x.slot (i+1)) : u a' = e a' := by
    apply fe; simp only [areaWrites,tempBank,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]; omega
  have rest (a' : ℕ) (lo : x.slot i+8 ≤ a') (hi : a' < x.lists i) (ne : a' ≠ x.slot i+13) : u a' = m a' :=
    (earlier _ lo (by omega)).trans (below _ (by omega) hi ne)
  have all : SameOutside (areaWrites x i (i+1)) m u :=
    (fu.mono (area_subset le_rfl (by omega))).trans (fe.mono (area_subset (by omega) le_rfl))
  have saved : Ancestor x i (k+1) ⟨p,v,some ys⟩ u := by
    as_aux_lemma =>
      refine ⟨(rest _ (by omega) (by omega) (by omega)).trans anc.level,
        (earlier _ (by omega) (by omega)).trans side,anc.input.preserve ?_,anc.common.preserve ?_,
        anc.sampled.preserve ?_,anc.right.preserve ?_,?_⟩
      · intro a' lo hi; rw [vector_length] at hi; exact rest _ (by omega) (by omega) (by omega)
      · intro a' lo hi; exact rest _ (by omega) (by omega) (by omega)
      · intro a' lo hi; rw [vector_length] at hi; exact rest _ (by omega) (by omega) (by omega)
      · intro a' lo hi; rw [vector_length] at hi; exact rest _ (by omega) (by omega) (by omega)
      · intro xs he
        obtain rfl := Option.some.inj he
        have bound := x.below_link (i := i) (by omega) (build_length _ _ _ _ _ sup) (ys := []) (Nat.zero_le _)
        refine ⟨by omega,by omega,arr.keep ?_⟩
        intro a' lo hi
        exact earlier _ (by omega) (by omega)
  exact ⟨u,_,move.seq (set.seq (enter.seq (Steps.skip x.w u))),by omega,all,data,saved⟩

theorem left_arm_words {x : Ctx} (k : ℕ) (c p v : Vec x.a.n) (t : Top x.a.n) (fs : List (Susp x.a.n)) (ys : List (Vec x.a.n))
    (listWidth : WordBound x.a (listWords ys))
    (rightWidth : WordBound x.a (wordsV (reduceCoset x.basis (v-p))))
    {m : Memory} (f : Frame x ⟨k,c,t,⟨p,v,none⟩::fs⟩ m) (br : Back x (0::listWords ys) m)
    (sup : Except.ok ys ∈ (build x.a.S x.d k c).value.support)
    (regs : ParentReady x fs.length k 0 (listWords ys).length m) :
    ∃ u j, Steps x.w Controller.startRight m u j ∧ j ≤ 8*(listWords ys).length+
      8*(x.common.length+4*x.a.n)+65 ∧ SameOutside (areaWrites x fs.length (fs.length+1)) m u ∧
      Landed x (ActiveFrame x) (deliver x.basis k ys (⟨p,v,none⟩::fs)) u := by
  let i := fs.length
  let z := reduceCoset x.basis (v-p)
  let node : Node x.a.n := ⟨k,z,entryTop _ k,⟨p,v,some ys⟩::fs⟩
  have good : node.Good x := deliver_good x _ f.valid ys sup
  have dep : k+(i+1) = x.k.val := f.valid.depth
  obtain ⟨u,j,path,bound,all,data,saved⟩ := left_data k c p v t fs ys listWidth rightWidth f br sup regs
  have frame : ActiveFrame x node u := data.frame (f.directory.keep (by omega) all) good (by
    intro j hj
    cases j with
    | zero => simpa [i] using saved
    | succ j =>
      have hh : j < fs.length := by simpa using hj
      apply ancestor_before (f.ancestors (j+1) (by simpa using hh)) (f.valid.frames (j+1) (by simpa using hh)) _ all
      change (i+1)-1-(j+1) < i; dsimp [i]; omega)
  exact ⟨u,j,path,bound,all,frame,data.mark.guard⟩

end LinftySVP.Layered.Main.Impl.Build
