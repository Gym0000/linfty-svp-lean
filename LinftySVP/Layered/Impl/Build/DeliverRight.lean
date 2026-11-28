import LinftySVP.Layered.Impl.Build.MergePage

/-! Pop the completed right child and restore the parent merge request. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open private Controller.startMerge from LinftySVP.Layered.Impl.Build.Controller
open private sizeOps from LinftySVP.Layered.Impl.Build.MergePage

private theorem merge_keeps {u z : Memory} {f b t p : ℕ}
    (same : SameOutside (tempBank ∪ {b,t} ∪ Finset.Ico (f+8) (f+13)) u z)
    (hi : 257 < p) (lo : f+13 ≤ p) (ne : p ≠ t) (dir : p ≠ b) : z p = u p :=
  same p (by simp [tempBank]; omega)

private theorem copy_keeps_before {a u : Memory} {d n p : ℕ} (same : SameOutside (Leaf.Copy.writes d n) a u)
    (hi : 257 < p) (before : p < d) : u p = a p :=
  same p (by simp [Leaf.Copy.writes,Leaf.Copy.bankWrites]; omega)

theorem right_arm_words {x : Ctx}
    (k : ℕ) (c p v : Vec x.a.n) (t : Top x.a.n) (fs : List (Susp x.a.n)) (xs ys : List (Vec x.a.n))
    (listWidth : WordBound x.a (listWords ys)) {m : Memory} (f : Frame x ⟨k,c,t,⟨p,v,some xs⟩::fs⟩ m) (br : Back x (0::listWords ys) m)
    (sup : Except.ok ys ∈ (build x.a.S x.d k c).value.support)
    (regs : ParentReady x fs.length k 1 (listWords ys).length m) :
    ∃ u j, Steps x.w Controller.startMerge m u j ∧ j = 8*(listWords ys).length+31 ∧
      SameOutside (areaWrites x fs.length fs.length) m u ∧
      Landed x (ActiveFrame x) (deliver x.basis k ys (⟨p,v,some xs⟩::fs)) u := by
  let i := fs.length
  change ParentReady x i k 1 (listWords ys).length m at regs
  let node : Node x.a.n := ⟨k+1,p,.merge xs ys,fs⟩
  have good : node.Good x := deliver_good x _ f.valid ys sup
  have dep : k+(i+1) = x.k.val := f.valid.depth
  have live : i ≤ x.k.val := by omega
  have anc : Ancestor x i (k+1) ⟨p,v,some xs⟩ m := by
    have h := f.ancestors 0 (by simp)
    change Ancestor x ((i+1)-1-0) (k+1+0) ⟨p,v,some xs⟩ m at h
    simpa only [Nat.add_one_sub_one,Nat.sub_zero,Nat.add_zero] using h
  obtain ⟨g,_,_,_,left⟩ := f.valid.frames 0 (by simp)
  have capL := build_length _ _ _ _ _ (left xs rfl)
  have capR := build_length _ _ _ _ _ sup
  have room := x.frame_room i capL capR
  have before := x.below_link live capL capR
  have max := x.child_room
  obtain ⟨b,cur,le,ri,ma,wi,ta,ls,vr⟩ := page_order x i
  have low := x.base_low
  have above := x.w.above
  have saved := anc.left xs rfl
  have head : m (x.lists i) = xs.length := saved.data 0 (by simp [listWords])
  obtain ⟨layout,fl,length,endPtr⟩ := append_address i xs head regs.lists regs.width regs.one
    (by omega) (by omega)
  let a := evalBlock sizeOps m
  have fb : SameOutside tempBank m a := fl.mono (by decide)
  have ar (r : ℕ) (h : r ≠ 183 ∧ r ≠ 184) := fl r (by simp; omega)
  let q := x.lists i+(listWords xs).length
  obtain ⟨u,move,fm,out⟩ := copy_into_page (i := i) 184 (by decide)
    ((ar 149 (by decide)).trans regs.zero) ((ar 172 (by decide)).trans regs.src) endPtr
    ((ar 175 (by decide)).trans regs.count) (by omega) (by omega) live (br.bank fb)
    listWidth
  have qlo : 257 < q := by dsimp [q]; omega
  have ur := copy_bank_eq fm qlo
  have keep (r : ℕ) (hr : 24 < r) (hi : r < 183) : u r = m r :=
    (ur r hr (by omega)).trans (ar r (by omega))
  obtain ⟨z,finish,ff,header⟩ := close_merge (i := i) ((keep 151 (by decide) (by decide)).trans regs.directory)
    ((keep 164 (by decide) (by decide)).trans regs.active) ((keep 163 (by decide) (by decide)).trans regs.tail)
    ((keep 177 (by decide) (by decide)).trans regs.depth) ((keep 181 (by decide) (by decide)).trans regs.oldLevel)
    ((keep 156 (by decide) (by decide)).trans regs.len) ((ur 183 (by decide) (by decide)).trans length)
    ((keep 175 (by decide) (by decide)).trans regs.count) ((keep 150 (by decide) (by decide)).trans regs.one)
    ((keep 149 (by decide) (by decide)).trans regs.zero) ((keep 162 (by decide) (by decide)).trans regs.toPagePointers.wire)
    (by (have := x.k.isLt; omega)) (by omega)
  have all : SameOutside (areaWrites x i i) m z := by
    apply (fl.mono ?_).trans ((fm.mono ?_).trans (ff.mono ?_))
    all_goals intro j hj
    all_goals simp only [mergeWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,areaWrites,tempBank,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hj ⊢
    all_goals omega
  as_aux_lemma =>
    have unchanged (j : ℕ) (lo : x.current i ≤ j) (hi : j < q) (ne : j ≠ x.tail i) : z j = m j := by
      exact (merge_keeps ff (by omega) (by omega) ne (by omega)).trans
        ((copy_keeps_before fm (by omega) hi).trans (fl j (by simp; omega)))
    have input := anc.input.preserve (u := z) (fun j lo hi => unchanged j lo (by rw [vector_length] at hi; dsimp [q]; omega)
      (by rw [vector_length] at hi; omega))
    have common := anc.common.data.keep (u := z) (fun j lo hi => unchanged j (by omega) (by dsimp [q]; omega) (by omega))
    have leftWords := saved.data.keep (u := z) (fun j lo hi => unchanged j (by omega) hi (by omega))
    have rightWords := out.keep (u := z) (fun j lo hi => merge_keeps ff (by omega) (by omega) (by omega) (by omega))
    let stage : ℤ := ((treeDepth x.a.n-(k+1) : ℕ) : ℤ)
    have tag : Stored z (x.tail i) [stage] := by
      intro j hj; obtain rfl : j = 0 := by simpa using hj
      simpa using header.stage
    have packet : Stored z (x.wire i) ((x.common++[stage])++listWords xs++listWords ys) := by
      have a : Stored z (x.wire i) (x.common++[stage]) := common.append (ta ▸ tag)
      have xptr : x.wire i+(x.common++[stage]).length = x.lists i := by simp only [List.length_append,List.length_singleton]; omega
      have bb : Stored z (x.wire i) ((x.common++[stage])++listWords xs) := a.append (xptr.symm ▸ leftWords)
      have yptr : x.wire i+((x.common++[stage])++listWords xs).length = q := by
        dsimp only [q]; simp only [List.length_append,List.length_singleton]; omega
      exact bb.append (yptr.symm ▸ rightWords)
    have data : SavedWords x (siteSource x node) (siteWords x node) z := by
      refine ⟨by change x.w.ptr ≤ x.wire i; omega,?_,packet⟩
      change x.wire i+(((x.common++[stage])++listWords xs)++listWords ys).length ≤ _
      simp only [List.length_append,List.length_singleton]; omega
    have d := f.directory.keep live all
    have fields := header.fields
    have len : (siteWords x node).length = x.common.length+1+(listWords xs).length+(listWords ys).length := by
      change (((x.common++[stage])++listWords xs)++listWords ys).length = _
      simp only [List.length_append,List.length_singleton]
    have size : z (x.slot i+11) = ((x.common.length+1+(listWords xs).length+(listWords ys).length : ℕ) : ℤ) :=
      fields 3 (by change 3<5; decide)
    have size' := size.trans (congrArg (fun l : ℕ => (l : ℤ)) len.symm)
    have frame : ActiveFrame x node z := by
      as_aux_lemma =>
        refine ⟨⟨good,⟨d.base,d.head,header.active,fields 0 (by change 0<5; decide),fields 1 (by change 1<5; decide)⟩,
          ⟨d.base,d.br,d.high,d.head,d.payload,header.active,d.child,fields 2 (by change 2<5; decide),
          size',d.link,data.data⟩,data,d.stride,d.len,d.depth,d.dim,
          fields 4 (by change 4<5; decide),input,?_⟩,by intro h; cases h⟩
        intro j hj
        have hj' : j < fs.length := hj
        have idx : (fs.length+1)-1-(j+1) = fs.length-1-j := by omega
        have lv : k+1+(j+1) = (k+1)+1+j := by omega
        have old := f.ancestors (j+1) (by change j+1 < fs.length+1; omega)
        have valid := f.valid.frames (j+1) (by change j+1 < fs.length+1; omega)
        change Ancestor x ((fs.length+1)-1-(j+1)) (k+1+(j+1)) fs[j] m at old
        change (fs[j]).Good x (k+1+(j+1)) at valid
        rw [idx,lv] at old
        rw [lv] at valid
        change Ancestor x (fs.length-1-j) ((k+1)+1+j) fs[j] z
        exact ancestor_before (i := fs.length-1-j) (j := fs.length) old valid (by omega) all
    exact ⟨z,_,layout.seq (move.seq finish),by omega,all,frame,header.guard⟩

end LinftySVP.Layered.Main.Impl.Build
