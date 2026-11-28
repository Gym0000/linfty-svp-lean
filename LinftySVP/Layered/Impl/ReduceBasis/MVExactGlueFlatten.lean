import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueChunk
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveCounters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private walk_state_ctl ctl_agrees from LinftySVP.Layered.Impl.ReduceBasis.MVExactFlattenWalkV4

private theorem firstBelow {floor limit : ℕ} {cs : List Chunk} (pos : 0<limit)
    (rooms : ∀ c∈cs, ChunkRoom floor limit c) : firstNode cs < limit := by
  cases cs with
  | nil => exact pos
  | cons c cs => have h := (rooms c List.mem_cons_self).nodeEnd; change c.node<limit; omega

private theorem dirCapBits {limit dir : ℕ} {qs : List Query} {u : Memory} {w : Window}
    (top : limit<w.hi) (data : DirectoryBelow limit dir qs u)
    (good : ∀ q∈qs, 0<q.rank ∧ q.ops.size ≤ (w.env 0).width) :
    (descriptorCap limit qs).size ≤ (w.env 0).width := by
  have small (q) (mem : q∈qs) : q.rows≤limit ∧ q.rank≤limit := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨_,_,_,_,_,be,_,ze,_⟩ := data ⟨i,hi⟩
    have bd := Nat.le_mul_of_pos_right (2*qs[i].rows) ((good _ (List.getElem_mem hi)).1)
    change _+2*qs[i].rows*qs[i].rank ≤ limit at be
    change _+qs[i].rank ≤ limit at ze
    omega
  have maxSize {a b X : ℕ} (ha : a.size≤X) (hb : b.size≤X) : (max a b).size ≤ X :=
    Nat.size_le.mpr (max_lt_iff.mpr ⟨Nat.size_le.mp ha,Nat.size_le.mp hb⟩)
  have sizes (q) (mem : q∈qs) : (max q.rows (max q.rank q.ops)).size ≤ (w.env 0).width := by
    obtain ⟨rows,rank⟩ := small q mem
    exact maxSize (Top.abBelow (rows.trans_lt top)) (maxSize (Top.abBelow (rank.trans_lt top)) (good q mem).2)
  have aux (xs : List Query) (sub : ∀ q∈xs, q∈qs) : (descriptorCap limit xs).size ≤ (w.env 0).width := by
    induction xs with
    | nil => exact Top.abBelow top
    | cons q xs ih =>
      exact maxSize (sizes q (sub q List.mem_cons_self)) (ih (fun x h => sub x (List.mem_cons_of_mem q h)))
  exact aux qs (fun _ h => h)

private theorem flatWalk (w : Window) (fp floor limit : ℕ) (xs : List Chunk) (dst : ℕ)
    (hf : 257<fp) (lo : fp+96≤floor) (fresh : limit≤dst) (floorEnd : floor≤limit)
    (endAt : dst+5*(chunkQueries xs).length<w.hi)
    (rooms : ∀ c∈xs, ChunkRoom floor limit c)
    (good : ∀ q∈chunkQueries xs, 0<q.rank ∧ q.ops.size ≤ (w.env 0).width) :
    ∀ u, Known (flatState fp (firstNode xs) dst) u ∧ Chain floor limit xs u →
      ∃ v k, Steps w (.whilePos 234 (code ConditionProgram.flattenItem)) u v k := by
  induction xs generalizing dst with
  | nil =>
    intro u h
    have tag : u 234=(0:ℤ) := (scalar_holds ..).mp h.1.2.2.2.2.1
    exact ⟨_,_,Steps.whileDone (r := (234:R)) (by change ¬0<u 234; rw [tag]; decide)
      (by change 256<w.hi; omega) (by change bits (u 234) ≤ _; rw [tag]; exact Nat.zero_le _)⟩
  | cons c cs ih =>
    intro u h
    let next := firstNode cs
    let mid := dst+5*c.queries.length
    have eq : chunkQueries (c::cs)=c.queries++chunkQueries cs := rfl
    rw [eq,List.length_append,Nat.mul_add] at endAt
    have tailRoom (z) (hit : z∈cs) := rooms z (List.mem_cons_of_mem c hit)
    have nextHi : next<limit := firstBelow (by omega) tailRoom
    have cg (q) (hq : q∈c.queries) := good q (eq ▸ List.mem_append_left _ hq)
    let x (i : Fin (5*c.queries.length)) := u (c.directory+i.val)
    have word (i) : bits (x i) ≤ (w.env 0).width := by
      obtain ⟨z,le,val⟩ := directory_word h.2.2.1.read i
      dsimp only [x]; rw [val]
      exact Kern.bits_nat ((Nat.size_le_size le).trans (dirCapBits (by omega : limit<w.hi) h.2.2.1.read cg))
    obtain ⟨hn,ne,hs,se⟩ := rooms c List.mem_cons_self
    have step := glueFlatItem w x fp c.node next c.directory dst hf (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) word
    obtain ⟨r₁,r₂,r₃,r₄,tag,_⟩ := h.1
    obtain ⟨n₁,n₂,n₃,_⟩ := h.2.1
    obtain ⟨v,j,st,_,fr,o⟩ := step u ⟨r₁,r₃,r₂,n₁,n₂,n₃,r₄,fun _ => rfl,trivial⟩
    obtain ⟨f₁,f₂,f₃,f₄,f₅,_⟩ := o
    have keep := Chain.keep h.2.2.2 tailRoom (item_untouched fr lo hf fresh)
    obtain ⟨z,k,rest⟩ := ih mid (by dsimp [mid]; omega) (by dsimp [mid]; omega) tailRoom
      (fun q mem => good q (eq ▸ List.mem_append_right _ mem)) (v.update ctl 1)
      ⟨walk_state_ctl (⟨f₁,f₂,f₃,f₄,f₅,trivial⟩) hf,Chain.keep keep tailRoom (ctl_agrees _ (by omega))⟩
    have g : u 234=(c.node:ℤ) := (scalar_holds ..).mp tag
    exact ⟨z,_,Steps.whileMore (r := (234:R)) (g ▸ by omega) (by change 256<w.hi; omega)
      (g ▸ Top.bitsBelow (by omega)) st rest⟩

theorem glueFlatten {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {w : Window} (fit : (reserveStar.budget p B).fits w) :
    WindowRun w (code ConditionProgram.flatten) (iterationInput p B d (min d d))
      (prefixOutput p B d (visitExit p B d (reserveTop p B))) := by
  let fp := p+2*m*d
  let floor := firstScratch fp d
  let l := visitLayouts B fp (min d d)
  let xs := ClosedChunk.order l.chunks
  have hf : 257<fp := by dsimp [fp]; omega
  have lo : fp+96≤floor := Nat.le_add_right .. 
  have ok := visitLayouts_ok B fp (min d d) (Nat.min_le_left ..)
  have start : floor≤l.cursor := ok.cursor
  have rooms := ClosedChunk.rooms ok.ordered ok.frontier
  have hist : chunkQueries xs=(conditionPrefix B d).calls := by simpa only [xs,l,min_self] using ok.history
  have bound := (reserve_exit_room p B ad hp).trans fit.1
  have positive := ad.positive
  have hm := ad.columns_le_rows
  have prod : 0 < m*d := Nat.mul_pos (by omega) positive
  change l.cursor+5*(conditionPrefix B d).calls.length+2*(m*d)+reserveSlice m d (width B)≤w.hi at bound
  have stop : l.cursor+5*(chunkQueries xs).length<w.hi := by rw [hist]; omega
  obtain ⟨_,_,profile⟩ := C5.conditioner_profile
  have wide : reserveWords m d (width B)+_+2 ≤ (w.env 0).width := fit.2
  have good (q) (mem : q∈chunkQueries xs) : 0<q.rank ∧ q.ops.size ≤ (w.env 0).width := by
    rw [hist] at mem
    exact ⟨((profile B positive ad.independent).children q mem).1,(reserve_record_counter B ad le_rfl q mem).trans (by omega)⟩
  apply gluePost (uniformPaid (visit_exit_paid p B d (reserveTop p B) hp))
  intro u pre
  have controls : Known (flatInputs fp (firstNode xs) l.cursor) u := by
    apply known_of_subset _ pre.1
    intro z hit
    simp [flatInputs] at hit
    rcases hit with rfl|rfl|rfl|rfl <;> simp [visitFields,initialControls,xs,l,fp]
  obtain ⟨v,i,openPath,_,fr,opened⟩ := glueFlatOpen w fp (firstNode xs) l.cursor hf (by omega)
    ((firstBelow (cs := xs) (floor := floor) (limit := l.cursor) (by omega) rooms).trans (by omega)) (by omega) u controls
  have ch : Chain floor l.cursor xs v := Chain.keep (ClosedChunk.as_chain ok.ordered pre.2 ok.frontier) rooms (by
    intro a low high; apply fr; simp [flatOpenWrites]; omega)
  have walking := flatWalk w fp floor l.cursor xs l.cursor hf lo le_rfl start stop rooms good
  have ref := uniformPaid (flatten_walk_uniform fp floor l.cursor xs l.cursor hf lo le_rfl rooms)
  obtain ⟨z,j,loop,out⟩ := gluePost ref walking v ⟨opened.2,ch⟩
  obtain ⟨a,_,_,cursor,_,_⟩ := out.1
  obtain ⟨e,k,last,_,_,_⟩ := glueMove w fp 11 77 (l.cursor+5*(chunkQueries xs).length) hf
    (by omega) (by omega) (Top.abBelow stop) z ⟨a,cursor,trivial⟩
  exact ⟨e,_,SlideLink.steps (flatOpen.map code) _ (openPath.seq (loop.seq (last.seq (Steps.skip w e))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
