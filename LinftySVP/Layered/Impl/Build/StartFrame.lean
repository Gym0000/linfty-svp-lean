import LinftySVP.Layered.Impl.Build.MarkEntry

/-! The actual startup instructions establish the full logical and physical root frame. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open private locCells copyCells from LinftySVP.Layered.Impl.Build.PlaceVectors

private theorem stored_parts {xs ys : List ℤ} {m : Memory} {p : ℕ} (h : Stored m p (xs++ys)) :
    Stored m p xs ∧ Stored m (p+xs.length) ys := by
  constructor
  · intro i hi; exact (h i (by simp; omega)).trans (List.getElem_append_left hi)
  · intro i hi
    have atI := (h (xs.length+i) (by simp; omega)).trans (List.getElem_append_right (Nat.le_add_right ..))
    simpa [Nat.add_assoc] using atI

private theorem root_words (x : Ctx) {m : Memory} (ready : RootReady x m) :
    Stored m (x.w.ptr+1) x.common ∧ Stored m (x.w.ptr+x.common.length+2) (wordsV x.c) := by
  have words := ready.payload
  rw [x.payload_eq,List.append_assoc] at words
  obtain ⟨h1,h2⟩ := stored_parts words
  refine ⟨h1,?_⟩
  convert (stored_parts h2).2 using 1 <;> simp <;> omega

private theorem root_materialize (x : Ctx) {m : Memory} (ready : RootReady x m) :
    ∃ u j, Steps x.w Controller.enterNode m u j ∧ j ≤ 8*(x.common.length+4*x.a.n)+52 ∧
      SameOutside (vectorWrites x 0 ∪ markWrites x 0) m u ∧ Marked x 0 x.k.val u ∧
      Stored u (x.current 0) (wordsV x.c) ∧ Stored u (x.wire 0) x.common ∧
      Stored u (x.tail 0) (wordsV x.c) := by
  obtain ⟨b,f,c,mid,mark,tail⟩ := x.port_order 0
  have above := x.w.above
  have len := x.original_length
  have off : x.w.ptr+x.payload.length+1 = x.base := rfl
  obtain ⟨common,offset⟩ := root_words x ready
  have wp : WordBound x.a x.common := fun z hz => x.call.2.2 z (List.mem_append_left _ (List.mem_append_left _ hz))
  have wc : WordBound x.a (wordsV x.c) := fun z hz => x.call.2.2 z (List.mem_append_right _ hz)
  obtain ⟨t,placed,fr,p,atCur,atWire,atTail⟩ := place_vectors (i := 0) x.c (Nat.zero_le _)
    ready.zero ready.one ready.width ready.len (by rw [x.slot_zero]; exact ready.active) ready.prefixPtr
    ready.offsetPtr offset common (by omega) (by omega) wc wp
  have r (a : ℕ) (hr : a ∈ ({149,150,151,154,156,158,164} : Finset ℕ)) : t a = m a := by
    apply fr
    simp only [vectorWrites,locCells,copyCells,Leaf.Copy.bankWrites,Finset.mem_union,Finset.mem_Ico,
      Finset.mem_insert,Finset.mem_singleton] at hr ⊢; omega
  obtain ⟨u,k,endRun,bound,fe,marked⟩ := mark_entry (i := 0) (Nat.zero_le _) (Nat.le_of_lt_succ x.k.isLt) p
    ((r 158 (by decide)).trans ready.level) (by rw [x.slot_zero]; exact (r 164 (by decide)).trans ready.active)
    ((r 151 (by decide)).trans ready.basePtr) ((r 150 (by decide)).trans ready.one) ((r 149 (by decide)).trans ready.zero)
    ((r 156 (by decide)).trans ready.len) ((r 154 (by decide)).trans ready.width)
  have vc := vector_length x.c
  have dis (a : ℕ) (lo : x.current 0 ≤ a) (ne : a ≠ x.marker 0) : u a = t a := by
    apply fe
    simp only [markWrites,Finset.mem_union,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]; omega
  exact ⟨u,_,placed.seq endRun,by omega,(fr.mono Finset.subset_union_left).trans (fe.mono Finset.subset_union_right),
    marked,atCur.keep (fun a lo hi => dis a lo (by omega)),atWire.keep (fun a lo _ => dis a (by omega) (by omega)),
    atTail.keep (fun a lo _ => dis a (by omega) (by omega))⟩

private theorem start_fee (x : Ctx) :
    7*treeDepth x.a.n+34*x.a.S+5*x.a.n+151+(8*(x.common.length+4*x.a.n)+52) ≤ 8*unit x := by
  let X := x.a.n+x.a.S+1
  have positive : 1 ≤ X := by dsimp [X]; omega
  have n : x.a.n+1 ≤ X := by dsimp [X]; omega
  have size : x.a.S ≤ X := by dsimp [X]; omega
  have p := Nat.le_self_pow (by decide : 6 ≠ 0) X
  have sq : x.a.n*x.a.n ≤ X^6 := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_left (show x.a.n ≤ X by omega) 2).trans (Nat.pow_le_pow_right positive (by decide))
  have d : treeDepth x.a.n ≤ 304*X^6 := by
    rw [treeDepth_eq]; exact (computedDepth_le_searchBound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n 6))
  have budget : 10000*X^6 ≤ unit x := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr
    change 10000*X^6*64 ≤ 10^60*X^128
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right positive (by decide))
  rw [x.common_length]; omega

private theorem root_descriptor (x : Ctx) {u : Memory} (mark : Marked x 0 x.k.val u)
    (atWire : Stored u (x.wire 0) x.common) (atTail : Stored u (x.tail 0) (wordsV x.c)) :
    siteSource x (root x) = entrySource x 0 x.k.val ∧
    (siteWords x (root x)).length = entryLength x x.k.val ∧
    SavedWords x (siteSource x (root x)) (siteWords x (root x)) u := by
  obtain ⟨b,f,cur,mid,mw,wt⟩ := x.port_order 0
  have hi := x.vector_room (i := 0) (Nat.zero_le _)
  by_cases leaf : x.k.val = 0
  · have site : siteWords x (root x) = x.common ++ wordsV x.c := by simp [siteWords,root,entryTop,leaf]; rfl
    have src : siteSource x (root x) = x.wire 0 := by simp [siteSource,root,entryTop,leaf]
    rw [site,src]
    exact ⟨by simp [entrySource,leaf],by simp [entryLength,leaf,vector_length],
      ⟨by omega,by simp only [List.length_append,vector_length]; omega,
       atWire.append (wt.symm ▸ atTail)⟩⟩
  · have site : siteWords x (root x) = [1] ++ x.common := by
      simp only [siteWords,root,entryTop,ite_eq_right leaf,shiftReq,Request.payload,Ctx.common,List.append_assoc]
    have src : siteSource x (root x) = x.marker 0 := by simp [siteSource,root,entryTop,leaf]
    have first : Stored u (x.marker 0) [1] := by
      intro i hi; have zero : i=0 := by simpa using hi
      subst i; simpa using mark.marker
    rw [site,src]
    exact ⟨by simp [entrySource,leaf],by simp [entryLength,leaf],⟨by omega,
      by simp only [List.length_append,List.length_singleton]; omega,first.append (mw.symm ▸ atWire)⟩⟩

theorem start_frame (x : Ctx) (m : Memory) (raw : PacketData x.w x.payload m) :
    ∃ u k, Steps x.w treeStart m u k ∧ k ≤ 8*unit x ∧ SameOutside (footprint x.w) m u ∧
      Frame x (root x) u ∧ u 4 = 1 := by
  obtain ⟨v,k,first,kf,ff,ready⟩ := front_path x raw
  obtain ⟨u,j,rest,jr,fr,marked,current,wire,tail⟩ := root_materialize x ready
  have cost := start_fee x
  obtain ⟨b,f,cur,mid,mw,wt⟩ := x.port_order 0
  have bd := x.vector_room (i := 0) (Nat.zero_le _)
  have above := x.w.above; have cap := x.child_room
  rw [x.slot_zero] at cur f
  have keep (i : ℕ) (lo : i < 3 ∨ x.w.ptr ≤ i) (area : i < x.base ∨ x.base < i ∧ i < x.base+8 ∨
      i = x.child.ptr-1) : u i = v i := by
    apply fr
    simp only [vectorWrites,locCells,copyCells,Leaf.Copy.bankWrites,markWrites,x.slot_zero,
      Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; omega
  have base := (keep 0 (Or.inl (by decide)) (Or.inl (by omega))).trans ready.base
  have br := (keep 1 (Or.inl (by decide)) (Or.inl (by omega))).trans ready.brkReg
  have top := (keep 2 (Or.inl (by decide)) (Or.inl (by omega))).trans ready.top
  have saved : Stored u (x.w.ptr+1) x.payload := ready.payload.keep (fun i lo hi =>
    keep i (Or.inr (by omega)) (Or.inl (by unfold Ctx.base; omega)))
  have header := (keep x.w.ptr (Or.inr le_rfl) (Or.inl b)).trans ready.header
  have directory (l) (lo : 1 ≤ l) (hi : l < 6) :=
    (keep (x.base+l) (Or.inr (by omega)) (Or.inr (Or.inl ⟨by omega,by omega⟩))).trans (ready.directory l (by change l < 6; exact hi))
  have link := (keep (x.child.ptr-1) (Or.inr (by omega)) (Or.inr (Or.inr rfl))).trans ready.link
  have ⟨src,len,req⟩ := root_descriptor x marked wire tail
  have fields := marked.fields
  have active : u x.base = x.slot (root x).ctx.length := marked.active
  have sf := fields 1 (by change 1 < 6; decide)
  have source := fields 2 (by change 2 < 6; decide)
  have size := fields 3 (by change 3 < 6; decide)
  have level := fields 4 (by change 4 < 6; decide)
  have rootFrame : Frame x (root x) u := by
    refine ⟨root_good x,⟨base,header,active,(fields 0 (by change 0 < 6; decide)),sf⟩,
      ⟨base,br,top,header,saved,active,directory 2 (by decide) (by decide),src ▸ source,len ▸ size,link,req.data⟩,
      req,directory 1 (by decide) (by decide),directory 3 (by decide) (by decide),
      directory 4 (by decide) (by decide),directory 5 (by decide) (by decide),level,
      ⟨by change x.w.ptr ≤ x.current 0; omega,by change x.current 0+(wordsV x.c).length ≤ _; rw [vector_length]; omega,current⟩,
      by intro i hi; simp [root] at hi⟩
  refine ⟨u,k+j,first.seq rest,by omega,(ff.mono ?_).trans (fr.mono ?_),rootFrame,marked.guard⟩
  all_goals intro i hi
  all_goals simp only [frontWrites,vectorWrites,locCells,copyCells,Leaf.Copy.bankWrites,markWrites,
    footprint,x.slot_zero,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_range] at hi ⊢
  all_goals omega

end LinftySVP.Layered.Main.Impl.Build
