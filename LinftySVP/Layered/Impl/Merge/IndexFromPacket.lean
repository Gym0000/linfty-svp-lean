import LinftySVP.Layered.Impl.Merge.Addresses
import LinftySVP.Layered.Impl.Merge.Seek

/-! Construct the indexed representation from a frozen packet and its parsed
registers at the first successful work guard. In particular the histogram and
both bucket arrays may initially contain arbitrary values. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.IndexFromPacket
open Algorithm Structured Kit Model Search Moments

theorem data_end (a : Input) (w : Window) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n)) :
    Empty.rightAddr w a.n xs.length+1+2*a.n*ys.length = Frame.start (.merge (a := a) d j xs ys) w := by
  have v (x : Vec a.n) : (wordsV x).length = 2*a.n := by
    simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
  have b (B : RationalBasis a.n) : (wordsB B).length = 1+2*a.n*a.n := by
    simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,v,Nat.mul_comm,Nat.add_comm]
  simp [Frame.start,Request.payload,Empty.rightAddr,Empty.leftAddr,Empty.leftIndex,gridWords,gammaWords,
    wordsQ,b,listWords_length]
  ring

def layout {a : Input} (w : Window) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n))
    (fit : ys.length ≤ Lcap a.n)
    (room : Frame.start (.merge (a := a) d j xs ys) w+page a.n a.S ≤ w.hi) :
    Bucket.Layout w a.n ys.length := by
  let b := Frame.start (.merge (a := a) d j xs ys) w
  have after := data_end a w d j xs ys
  have wroom := workspace_room a fit (Nat.zero_le (Lcap a.n))
  simp only [Nat.mul_zero,Nat.add_zero] at wroom
  refine ⟨Empty.rightAddr w a.n xs.length+1,b+31+a.n*3^a.n,?_,?_,?_⟩
  · have := w.above; unfold Empty.rightAddr Empty.leftAddr; omega
  · change _ ≤ b+31+a.n*3^a.n
    change _ = b at after; omega
  · change b+page _ _ ≤ _ at room
    rw [Nat.succ_mul] at wroom; omega

/-- The precondition gives only the bank outputs of parsing and staging.
All large-word bounds and all coordinate data come from the callable input. -/
theorem build {a : Input} {red : Reduction} {w : Window} {d : GridData a.n} {j xs ys}
    (m : Memory)
    (call : MergeAt red a d j xs ys)
    (width : (Request.merge (a := a) d j xs ys).widthOK)
    (sz : sized w a 5 (Request.merge (a := a) d j xs ys).payload)
    (raw : PacketData w (Request.merge (a := a) d j xs ys).payload m)
    (constants : Key.Constants m (WireFacts.radius a d.ell (j+1)))
    (dim : m 40 = a.n) (stride : m 41 = (2*a.n : ℕ)) (cap : m 42 = (3^a.n : ℕ))
    (ptr : m 57 = (Empty.rightAddr w a.n xs.length+1 : ℕ)) (count : m 58 = ys.length)
    (locations : Addresses.Output m a.n (Frame.start (.merge (a := a) d j xs ys) w) ys.length (page a.n a.S)) :
    let Y := OccurrenceList.ofList ys
    let base := Frame.start (.merge (a := a) d j xs ys) w+31
    let starts := base+(a.n+1)*3^a.n
    let data := Empty.rightAddr w a.n xs.length+1
    let arena := Lookup.Arena.mk (3^a.n) starts (starts+3^a.n) data (2*a.n) Y.length
    ∃ z k, Steps w (.seq Machine.buildBuckets Machine.buildLayers) m z k ∧
      k ≤ 15*3^a.n+(52*a.n+33)*ys.length+24+(a.n*(15*3^a.n+12)+6) ∧
      SameOutside (Bucket.touched (base+a.n*3^a.n) (3^a.n+3^a.n+ys.length) ∪
        Layers.tableWrites base a.n (3^a.n)) m z ∧
      Lookup.Stored arena z (InternalWork.occurrenceTable Y (ternary (rationalWidth a.n d.ell (j+1)))) base 0 := by
  let req := Request.merge (a := a) d j xs ys
  let b := Frame.start req w
  have room : b+page a.n a.S ≤ w.hi := by
    have fit := sz.1
    change b+5*page a.n a.S ≤ w.hi at fit
    omega
  have lengths := Request.listsFit_of_domain req red call
  let l := layout w d j xs ys lengths.2 room
  let Y := OccurrenceList.ofList ys
  let radius := WireFacts.radius a d.ell (j+1)
  have phase := WireFacts.scale call
  obtain ⟨measure,words⟩ := WireFacts.payload_width width
  have pair := WireFacts.radius_size a d.ell (j+1) (by omega) measure.1 measure.2
  have loc : l.starts = b+31+(a.n+1)*3^a.n := by
    change b+31+a.n*3^a.n+3^a.n = _
    rw [Nat.succ_mul,Nat.add_assoc]
  have loc' : l.pool = b+31+(a.n+1)*3^a.n+3^a.n := congrArg (· + 3^a.n) loc
  have source : Bucket.Source radius Y l m := ⟨constants,dim,stride,cap,ptr,count,
    loc.symm ▸ locations.starts,loc'.symm ▸ locations.ids,(Key.packet_rows raw).2⟩
  have wide := WireFacts.wide a sz
  obtain ⟨z,k,run,cost,frame,stored⟩ := Bucket.build_index radius Y l m source (b+31) (WireFacts.B a)
    rfl (by (have := w.above; dsimp [b,Frame.start]; omega)) (fun i j => by
      obtain ⟨xn,xd⟩ := words (Y.value i) (List.mem_append_right _ (List.getElem_mem i.isLt)) j
      exact ⟨xn,xd,pair.1,pair.2⟩) (by omega)
  rw [WireFacts.radius_value a d.ell phase.1.le (j+1)] at stored
  dsimp only
  have transport := congrArg₂ (fun off pool : ℕ =>
    Lookup.Stored ⟨3^a.n,off,pool,l.rows,2*a.n,Y.length⟩ z
      (InternalWork.occurrenceTable Y (ternary (rationalWidth a.n d.ell (j+1)))) (b+31) 0) loc loc'
  exact ⟨z,k,run,cost,frame,transport.mp stored⟩

end LinftySVP.Layered.Main.Impl.Merge.IndexFromPacket
