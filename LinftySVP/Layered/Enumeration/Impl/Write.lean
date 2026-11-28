import LinftySVP.Layered.Enumeration.Impl.WritePublication

/-! The enumeration writer's temporary contract. All logical parameters
describe entry memory and resources. The text itself reads only RAM cells. -/

namespace LinftySVP.Layered.Enumeration.Write

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit FasterSVP.GDD26
open scoped LinftySVP.Layered.Enumeration.Write

/-- Resource hypotheses for the actual reads. The two header words need their
own width bounds, including when the list is empty or has dimension zero. -/
structure Fits (w : Window) (p n : ℕ) (vs : List (Vec n)) : Prop where
  placement : Placement w p (encodeVectorList vs).length
  arenaEnd : p+2+2*(vs.length*n) ≤ w.hi
  dimensionWidth : bits (n : ℤ) ≤ (w.env 0).width
  countWidth : bits (vs.length : ℤ) ≤ (w.env 0).width
  coordinateWidth : ∀ z ∈ coordinateWords (coordinates vs), bits z ≤ (w.env 0).width

private def initRegs : Ops := [.const 254 1,.const 255 2,.const 248 1,.add 246 0 254]
private def loadDimension : Ops := [.load 250 0,.load 251 246,.mul 247 251 250]
private def setup : Text := .seq (block initRegs) (block loadDimension)
private def loadCount : Ops := [.load 250 246,.add 246 246 254]
private def stream : Text :=
  .seq setup (.seq natural (.seq (block loadCount) (.seq natural scan)))

/-- Fixed code for writing the dimension, count and all canonical vector bits. -/
def text : Text := .seq clearShadow (.seq stream publish)

private theorem initRegs_run {w : Window} {p len : ℕ} {m : Memory}
    (place : Placement w p len) (base : m 0 = p) (shadow : m 249 = (p-12 : ℕ)) :
    let u := evalBlock initRegs m
    Steps w (block initRegs) m u 4 ∧ SameOutside ({246,248,254,255} : Finset ℕ) m u ∧
      StreamAt p 1 u ∧ u 246 = (p+1 : ℕ) := by
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have wp := addrWidth w place.top
  have w1 := place.small (show 1 ≤ 256 by decide)
  have w2 := place.small (show 2 ≤ 256 by decide)
  have safe : safeBlock w initRegs m := by clear shadow; unfold initRegs; ewrite_eval
  have frame : SameOutside ({246,248,254,255} : Finset ℕ) m (evalBlock initRegs m) :=
    evalBlock_frame (by simp [initRegs,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
  refine ⟨Steps.block _ safe,frame,⟨?_,(frame _ (by decide)).trans shadow,?_,?_⟩,?_⟩
  all_goals clear shadow; unfold initRegs; ewrite_eval

private theorem loadDimension_run {w : Window} {p n : ℕ} {vs : List (Vec n)} {m : Memory}
    (fit : Fits w p n vs) (base : m 0 = p) (ptr : m 246 = (p+1 : ℕ))
    (arena : VectorArena p n vs m) :
    let u := evalBlock loadDimension m
    Steps w (block loadDimension) m u 3 ∧ SameOutside ({247,250,251} : Finset ℕ) m u ∧
      u 250 = n ∧ u 247 = (vs.length*n : ℕ) := by
  have place := fit.placement
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have top := fit.arenaEnd
  have above := place.shadow_ge
  have dn := arena.dimension
  have ct := arena.count
  have wn := fit.dimensionWidth
  have wc := fit.countWidth
  have wp := addrWidth w (show p ≤ w.hi by omega)
  have wNext := addrWidth w (show p+1 ≤ w.hi by omega)
  have neq : p ≠ 249 := by omega
  have frame : SameOutside ({247,250,251} : Finset ℕ) m (evalBlock loadDimension m) :=
    evalBlock_frame (by simp [loadDimension,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
  refine ⟨Steps.block _ (by (unfold loadDimension; ewrite_eval)),frame,?_,?_⟩
  all_goals unfold loadDimension; ewrite_eval

private theorem setup_run {w : Window} {p n : ℕ} {vs : List (Vec n)} {m : Memory}
    (fit : Fits w p n vs) (base : m 0 = p) (shadow : m 249 = (p-12 : ℕ))
    (arena : VectorArena p n vs m) :
    ∃ u, Steps w setup m u 7 ∧ SameOutside scanRegs m u ∧
      StreamAt p 1 u ∧ u 246 = (p+1 : ℕ) ∧ u 250 = n ∧ u 247 = (vs.length*n : ℕ) := by
  have place := fit.placement
  obtain ⟨init,f,st,p0⟩ := initRegs_run place base shadow
  have bankOnly : ({246,248,254,255} : Finset ℕ) ⊆ scanRegs := by decide
  have h := arena.keep place (f.mono (bankOnly.trans (by
    intro a ha
    exact Finset.mem_union_right _ (Finset.mem_union_left _ ha))))
  obtain ⟨load,g,mag,count⟩ := loadDimension_run fit ((f _ (by decide)).trans base) p0 h
  exact ⟨_,init.seq load,(f.mono bankOnly).trans (g.mono (by decide)),
    st.keep g (by decide) (by decide) (by decide) (by decide),(g _ (by decide)).trans p0,mag,count⟩

private theorem loadCount_run {w : Window} {p n i : ℕ} {vs : List (Vec n)} {m : Memory}
    (fit : Fits w p n vs) (st : StreamAt p i m)
    (ptr : m 246 = (p+1 : ℕ)) (value : m (p+1) = vs.length) :
    let u := evalBlock loadCount m
    Steps w (block loadCount) m u 2 ∧ SameOutside ({246,250} : Finset ℕ) m u ∧
      StreamAt p i u ∧ u 250 = vs.length ∧ u 246 = (p+2 : ℕ) := by
  have place := fit.placement
  have cap := place.ctl_lt
  change 256 < w.hi at cap
  have top := fit.arenaEnd
  have wP := addrWidth w (show p+1 ≤ w.hi by omega)
  have w1 := place.small (show 1 ≤ 256 by decide)
  have wV := fit.countWidth
  have o := st.one
  have safe : safeBlock w loadCount m := by unfold loadCount; ewrite_eval
  have frame : SameOutside ({246,250} : Finset ℕ) m (evalBlock loadCount m) :=
    evalBlock_frame (by simp [loadCount,writesIn,Named.Op.lower,Main.bank,Op.writeAddress])
  refine ⟨Steps.block _ safe,frame,st.keep frame (by decide) (by decide) (by decide) (by decide),?_,?_⟩
  all_goals unfold loadCount; ewrite_eval

private theorem stream_run {w : Window} {p n : ℕ} {vs : List (Vec n)} {m : Memory}
    (fit : Fits w p n vs) (base : m 0 = p) (shadow : m 249 = (p-12 : ℕ))
    (arena : VectorArena p n vs m) :
    ∃ u k, Steps w stream m u k ∧ k ≤ 25*(encodeVectorList vs).length+12 ∧
      Segment scanRegs p 1 (encodeVectorList vs) m u ∧
      StreamAt p ((encodeVectorList vs).length+1) u := by
  let bs := encodeVectorList vs
  let ns := encNat n
  let cs := encNat vs.length
  let qs := coordinates vs
  have enc : bs = ns ++ cs ++ coordinateBits qs := encodeVectorList_eq vs
  have lengths : bs.length = ns.length+cs.length+(coordinateBits qs).length := by
    rw [enc]
    simp only [List.length_append]
  have place := fit.placement
  have above := place.shadow_ge
  have outOfBank {a : ℕ} (ha : p ≤ a) : a ∉ scanRegs := by
    simp only [scanRegs,Finset.mem_Ico]
    omega
  obtain ⟨_,set,fs,s0,p0,n0,c0⟩ := setup_run fit base shadow arena
  obtain ⟨a,i,dim,paidDim,fa,sa⟩ := natural_run place (by change 1+ns.length ≤ bs.length+1; omega)
    s0 n0 fit.dimensionWidth
  have pn := (segment_keep_bank place fa.frame (show 246 ∈ Finset.Ico 246 257 by decide)
    (by decide)).trans p0
  have setupSeg := (fa.mono (E := scanRegs) encodeRegs_sub).before fs
  have ct : a (p+1) = vs.length :=
    (segment_keep_arena place (by change 1+ns.length ≤ bs.length+1; omega) setupSeg.frame
      (by omega) (outOfBank (by omega))).trans arena.count
  obtain ⟨countLoad,fl,sb,c1,p1⟩ := loadCount_run fit sa pn ct
  obtain ⟨b,j,cnt,paidCnt,fb,sc⟩ := natural_run place
    (by change 1+ns.length+cs.length ≤ bs.length+1; omega) sb c1 fit.countWidth
  have pb := (segment_keep_bank place fb.frame (show 246 ∈ Finset.Ico 246 257 by decide)
    (by decide)).trans p1
  have cb := (segment_keep_bank place fb.frame (show 247 ∈ Finset.Ico 246 257 by decide) (by decide)).trans
    ((fl _ (by decide)).trans ((segment_keep_bank place fa.frame
      (show 247 ∈ Finset.Ico 246 257 by decide) (by decide)).trans c0))
  have both : Segment scanRegs p 1 (ns++cs) m b :=
    (setupSeg.after place (by rfl) (fl.mono (by decide))).append place
      (by change 1+ns.length+cs.length ≤ bs.length+1; omega) (by rfl) (fb.mono encodeRegs_sub)
  have headerRoom : 1+(ns++cs).length ≤ bs.length+1 := by
    simp only [List.length_append]
    omega
  have rds : Reads b (p+2) (coordinateWords qs) := by
    intro x hx
    exact (segment_keep_arena place headerRoom both.frame (by omega) (outOfBank (by omega))).trans
      (arena.data x hx)
  have pa : p+2+2*qs.length ≤ w.hi := by simpa only [qs,coordinates_length] using fit.arenaEnd
  obtain ⟨u,k,body,paidBody,fu,su⟩ := scan_run place qs (1+ns.length+cs.length) (p+2) b
    (by change 1+ns.length+cs.length+(coordinateBits qs).length ≤ bs.length+1; omega)
    pa (by omega) sc pb (by simpa only [qs,coordinates_length] using cb) rds fit.coordinateWidth
  have appendRoom : 1+(ns++cs).length+(coordinateBits qs).length ≤ bs.length+1 := by
    simp only [List.length_append]
    omega
  have out := both.append place appendRoom (by rfl)
    (show Segment scanRegs p (1+(ns++cs).length) (coordinateBits qs) b u from
      by simpa only [List.length_append,← Nat.add_assoc] using fu)
  refine ⟨u,_,set.seq (dim.seq (countLoad.seq (cnt.seq body))),?_,?_,?_⟩
  · change 7+(i+(2+(j+k))) ≤ 25*bs.length+12
    change i ≤ 15*ns.length at paidDim
    change j ≤ 15*cs.length at paidCnt
    omega
  · change Segment scanRegs p 1 bs m u
    rw [enc]
    exact out
  · have e : 1+ns.length+cs.length+(coordinateBits qs).length = bs.length+1 := by omega
    exact e ▸ su

/-- Every declared cell contains its explicit nonzero tag. -/
structure PublicBuffer (bs : List Bool) (m : Memory) : Prop where
  header : m 0 = bs.length
  cells : ∀ i (hi : i < bs.length), m (1+i) = (tag bs[i] : ℕ)

theorem PublicBuffer.wellFormed {bs : List Bool} {m : Memory} (h : PublicBuffer bs m) :
    WellFormedBuffer m := by
  constructor
  · rw [h.header]
    exact Int.natCast_nonneg _
  · intro i
    have hi : i.val < bs.length := by simpa [h.header] using i.isLt
    rw [h.cells i.val hi]
    cases bs[i.val] <;> decide

theorem PublicBuffer.read {bs : List Bool} {m : Memory} (h : PublicBuffer bs m) :
    readBits m = bs := by
  apply List.ext_getElem (by simp [readBits,h.header])
  intro i hi hj
  simp only [readBits,List.getElem_ofFn]
  rw [h.cells i hj]
  cases bs[i] <;> decide

theorem PublicBuffer.decode {n : ℕ} {vs : List (Vec n)} {m : Memory}
    (h : PublicBuffer (encodeVectorList vs) m) : decodeAllOutput n m = some vs := by
  simp [decodeAllOutput,h.wellFormed,h.read]

/-- The actual returning path, at any valid code placement. The arena itself
is preserved and all actual RAM operands are bounded by the entry envelope. -/
theorem text_run {w : Window} {p n : ℕ} {vs : List (Vec n)} {m : Memory}
    (fit : Fits w p n vs) (base : m 0 = p) (arena : VectorArena p n vs m) :
    ∃ u k, Steps w text m u k ∧ k ≤ 25*(encodeVectorList vs).length+88 ∧
      SameOutside (writeCells p (encodeVectorList vs).length) m u ∧ VectorArena p n vs u ∧
      PublicBuffer (encodeVectorList vs) u ∧ decodeAllOutput n u = some vs := by
  let bs := encodeVectorList vs
  have place := fit.placement
  have shadow := place.shadow_ge
  obtain ⟨a,clear,fa,ptr,zero⟩ := clearShadow_run place base
  have inc : clearWrites p ⊆ writeCells p bs.length := Finset.subset_union_right
  have keepA := fa.mono inc
  have baseA := (fa 0 (by simp [clearWrites,scanRegs]; omega)).trans base
  obtain ⟨b,k,encoded,paid,seg,st⟩ := stream_run fit baseA ptr (arena.keep place keepA)
  have tags := shadowTags_of_segment place zero seg
  have direct (j : ℕ) (hj : j < bs.length) (h : 1+j ∉ scanRegs) :
      b (1+j) = (tag bs[j] : ℕ) := by
    have addr : stagedAddr p (1+j) = 1+j := by
      simp only [scanRegs,Finset.mem_Ico] at h
      unfold stagedAddr
      split <;> (try split) <;> omega
    simpa only [addr] using seg.tagged j hj
  have priced : 36+(k+40) ≤ 25*bs.length+88 := by
    change k ≤ 25*bs.length+12 at paid
    omega
  have streamFrame := seg.global_frame (len := bs.length) place (Nat.add_comm _ _).le (by rfl)
  obtain ⟨u,output,fc,head,cells⟩ := publish_run place st tags direct
  have keep := (keepA.trans streamFrame).trans fc
  have out : PublicBuffer bs u := ⟨head,cells⟩
  exact ⟨u,_,clear.seq (encoded.seq output),priced,keep,arena.keep place keep,out,out.decode⟩

end LinftySVP.Layered.Enumeration.Write
