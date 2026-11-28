import LinftySVP.Layered.Impl.Parameters.EndpointScan

noncomputable section
set_option maxRecDepth 12000
namespace LinftySVP.Layered.Main.Impl.Parameters.Endpoints
open Algorithm Structured Model Kit ReduceBasis Prime.Prepare

structure Result (a : Input) (w : Window) (m : Memory) : Prop where
  matrix : readWordsAt m (w.ptr+1) (wordsB a.B)
  len : m w.ptr = (wordsB a.B).length
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  dim : m 221 = a.n
  lower : Rational.Pair m 200 (scaleLower a.B)
  upper : Rational.Pair m 202 (scaleUpper a.B a.valid.1 : ℚ)

theorem path (a : Input) {m : Memory} (data : InverseMatrix.Result a (rootWindow a) m)
    (head : m (rootWindow a).ptr = (wordsB a.B).length) :
    let w := rootWindow a
    ∃ u k, Steps w code m u k ∧ k ≤ 17+2*scanFuel a ∧ SameOutside (footprint w) m u ∧ Result a w u := by
  let w := rootWindow a
  have low := w.above
  obtain ⟨start,f0,st,brk,top⟩ := restore_path a data
  let v := evalBlock restore m
  have raw : Source a w m := ⟨data.matrix,data.inverse⟩
  have src := raw.keep f0 (by decide)
  obtain ⟨t,k,row,b0,rf,lo⟩ := scan_path a true st src (root_space a) le_rfl
  have st' : Start a w t := ⟨(rf 0 (by decide)).trans st.base,(rf 221 (by decide)).trans st.dim,
    (rf 220 (by decide)).trans st.inverse⟩
  obtain ⟨u,l,col,b1,cf,up⟩ := scan_path a false st' (src.keep rf (by decide)) (root_space a) le_rfl
  have both := rf.union_trans cf
  have frame : SameOutside (Finset.range 258) m u :=
    (f0.mono (by decide)).trans (both.mono (by decide))
  have keep (i : ℕ) (o : i ∉ scanWrites true ∪ scanWrites false) : u i = v i := both i o
  have same := (raw.keep frame Finset.Subset.rfl).basis
  exact ⟨_,_,start.seq (row.seq col),by omega,frame.mono Finset.subset_union_left,same,
    (frame _ (by simpa using (show 258 ≤ w.ptr by omega))).trans head,
    (keep 0 (by decide)).trans st.base,(keep 1 (by decide)).trans brk,(keep 2 (by decide)).trans top,
    (keep 221 (by decide)).trans st.dim,⟨(cf 200 (by decide)).trans lo.num,
    (cf 201 (by decide)).trans lo.den⟩,up⟩

end LinftySVP.Layered.Main.Impl.Parameters.Endpoints
