import LinftySVP.Layered.Impl.ReduceBasis.MVExactFlattenItemV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory

/-- A durable directory can be decoded from this interval alone. This
also records that later writes to fields inside the parent frame are harmless. -/
def AgreeOn (lo hi : ℕ) (v u : Memory) := ∀ i, lo ≤ i → i < hi → v i=u i
def DurableDir (lo hi src : ℕ) (qs : List Query) (u : Memory) :=
  ∀ v, AgreeOn lo hi v u → DirectoryBelow hi src qs v

theorem DurableDir.read {lo hi src qs u} (h : DurableDir lo hi src qs u) : DirectoryBelow hi src qs u :=
  h u (fun _ _ _ => rfl)

theorem DurableDir.keep {lo hi src qs u v} (h : DurableDir lo hi src qs u) (same : AgreeOn lo hi v u) :
    DurableDir lo hi src qs v := fun t eq => h t fun i a b => (eq i a b).trans (same i a b)

theorem DirectoryBelow.enlarge {lo hi src qs u} (h : DirectoryBelow lo src qs u) (inc : lo ≤ hi) :
    DirectoryBelow hi src qs u := by
  intro j
  obtain ⟨bp,zp,hd,hde,hb,hbe,hz,hze,rest⟩ := h j
  exact ⟨bp,zp,hd,hde.trans inc,hb,hbe.trans inc,hz,hze.trans inc,rest⟩

theorem DirectoryBelow.append {hi src xs ys u} (h : DirectoryBelow hi src xs u)
    (g : DirectoryBelow hi (src+5*xs.length) ys u) : DirectoryBelow hi src (xs++ys) u := by
  intro i
  have lt := i.isLt
  simp only [List.length_append] at lt
  by_cases l : i.val < xs.length
  · change RecordBelow hi _ ((xs++ys)[i.val]) u
    rw [List.getElem_append_left l]
    exact h ⟨i.val,l⟩
  · have r : i.val-xs.length < ys.length := by omega
    change RecordBelow hi _ ((xs++ys)[i.val]) u
    rw [List.getElem_append_right (by omega : xs.length ≤ i.val)]
    have got : RecordBelow hi (src+5*xs.length+5*(i.val-xs.length)) ys[i.val-xs.length] u := g ⟨i.val-xs.length,r⟩
    rw [show src+5*xs.length+5*(i.val-xs.length)=src+5*i.val by omega] at got
    exact got

theorem DurableDir.append {floor mid hi src xs ys u} (h : DurableDir floor mid src xs u)
    (g : DurableDir floor hi (src+5*xs.length) ys u) (inc : mid ≤ hi) :
    DurableDir floor hi src (xs++ys) u := by
  intro v same
  exact DirectoryBelow.append (DirectoryBelow.enlarge (h v fun i l r => same i l (r.trans_le inc)) inc) (g v same)

structure Chunk where
  node : ℕ
  directory : ℕ
  queries : List Query

def firstNode : List Chunk → ℕ | [] => 0 | c::_ => c.node
def chunkQueries (xs : List Chunk) := xs.flatMap Chunk.queries

structure ChunkRoom (floor limit : ℕ) (c : Chunk) : Prop where
  nodeStart : floor ≤ c.node
  nodeEnd : c.node+3 ≤ limit
  descStart : floor ≤ c.directory
  descEnd : c.directory+5*c.queries.length ≤ limit

def Chunk.words (c : Chunk) (next : ℕ) :=
  [field c.node 0 next,field c.node 1 c.directory,field c.node 2 c.queries.length]

def Chain (floor limit : ℕ) : List Chunk → Memory → Prop
  | [],_ => True
  | c::cs,u => SlideMemory.Known (c.words (firstNode cs)) u ∧
      DurableDir floor limit c.directory c.queries u ∧ Chain floor limit cs u

theorem Chain.keep {floor limit xs u v} (h : Chain floor limit xs u)
    (rooms : ∀ c∈xs, ChunkRoom floor limit c) (eq : AgreeOn floor limit v u) :
    Chain floor limit xs v := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    have r := rooms c (by simp)
    obtain ⟨a,b,d,rest⟩ := (by simpa [Chunk.words,SlideMemory.Known,field] using h.1 :
      u c.node=(firstNode cs : ℤ) ∧ u (c.node+1)=(c.directory : ℤ) ∧ u (c.node+2)=(c.queries.length : ℤ) ∧ True)
    refine ⟨?_,DurableDir.keep h.2.1 eq,ih h.2.2 (fun x hx => rooms x (by simp [hx]))⟩
    simp [Chunk.words,SlideMemory.Known,field]
    have hn := r.nodeStart
    have he := r.nodeEnd
    exact ⟨(eq _ hn (by omega)).trans a,(eq _ (by omega) (by omega)).trans b,(eq _ (by omega) (by omega)).trans d⟩

def flatState (fp next dst : ℕ) := [reg 14 fp,field fp 74 5,field fp 78 next,field fp 77 dst,reg 234 next]

theorem item_untouched {fp dst n u v} (fr : SameOutside (itemWrites fp dst n) u v)
    {floor limit} (floorOk : fp+96 ≤ floor) (fpHi : 257 < fp) (fresh : limit ≤ dst) : AgreeOn floor limit v u := by
  intro i lo hi
  apply fr
  simp [itemWrites,itemHeadWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,
    Port.reg,show ctl=256 from rfl]
  omega

/-- Header values range over the finite words determined by the original
query list and frontier. The linked body returns the same record order and
persistent payloads for every completion of the old directory. -/
theorem flatten_item_durable (fp floor limit dst next : ℕ) (c : Chunk) (hf : 257 < fp)
    (floorOk : fp+96 ≤ floor) (room : ChunkRoom floor limit c) (fresh : limit ≤ dst) :
    Paid (ConditionBank.code ConditionProgram.flattenItem) (itemWrites fp dst c.queries.length)
      (fun u => SlideMemory.Known (flatState fp c.node dst) u ∧ SlideMemory.Known (c.words next) u ∧
        DurableDir floor limit c.directory c.queries u)
      (fun v => SlideMemory.Known (flatState fp next (dst+5*c.queries.length)) v ∧
        DurableDir floor (dst+5*c.queries.length) dst c.queries v) (itemFee c.queries.length) := by
  classical
  let n := c.queries.length
  let I := Fin (5*n) → Fin (descriptorCap limit c.queries+1)
  let value (x : I) (i : Fin (5*n)) : ℤ := (x i).val
  have hs := room.descStart
  have he := room.descEnd
  let run (x : I) := flatten_item_uniform (value x) fp c.node next c.directory dst hf
    (floorOk.trans (room.nodeStart)) (floorOk.trans hs) (he.trans fresh)
  let budget (x : I) := Classical.choose (run x)
  let b : Budget := ⟨itemFee n,Finset.univ.sup fun x => (budget x).top,Finset.univ.sup fun x => (budget x).width⟩
  refine ⟨b,fun w fit u pre => ?_⟩
  choose z le stored using directory_word (DurableDir.read pre.2.2)
  let x : I := fun i => ⟨z i,Nat.lt_succ_of_le (le i)⟩
  have data (i : Fin (5*n)) : u (c.directory+i.val)=value x i := stored i
  have enough : (budget x).fits w :=
    ⟨(Finset.le_sup (f := fun x => (budget x).top) (Finset.mem_univ x)).trans fit.1,
      (Finset.le_sup (f := fun x => (budget x).width) (Finset.mem_univ x)).trans fit.2⟩
  have args : SlideMemory.Known (itemArgs fp c.node next c.directory dst n++[⟨c.directory,5*n,value x⟩]) u := by
    obtain ⟨a,b,c0,e,_⟩ := pre.1
    obtain ⟨f,g,h,_⟩ := pre.2.1
    exact ⟨a,c0,b,f,g,h,e,data,trivial⟩
  obtain ⟨v,k,st,bill,fr,out⟩ := Classical.choose_spec (run x) w enough u args
  obtain ⟨fpWord,five,nextWord,dstWord,tag,copied,_⟩ := out
  refine ⟨v,k,st,bill,fr,⟨fpWord,five,nextWord,dstWord,tag,trivial⟩,?_⟩
  intro t matchNew
  have old (i : ℕ) (l : floor ≤ i) (h : i < limit) : t i=u i :=
    (matchNew i l (by omega)).trans ((item_untouched fr floorOk hf fresh) i l h)
  apply DirectoryBelow.relocate (pre.2.2 t old) (by omega) (by omega) le_rfl (fun _ _ _ => rfl)
  intro i
  have toDest : v (dst+i.val)=value x i := copied i
  exact (matchNew _ (by omega) (by omega)).trans
    (toDest.trans ((data i).symm.trans (old _ (by omega) (by omega)).symm))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
