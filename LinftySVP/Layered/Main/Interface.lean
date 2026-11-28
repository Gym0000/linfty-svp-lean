import LinftySVP.Layered.Main.Model
import LinftySVP.Layered.Lib.Arrays
import LinftySVP.Layered.Lib.Regs
import LinftySVP.Layered.Lib.Blocks
import LinftySVP.Layered.Lib.Refine
import LinftySVP.Layered.Lib.Weaken
import LinftySVP.Preprocessing.ClosureB07Polynomial
import LinftySVP.Preprocessing.CompletionEncoding

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Structured Constructors.Resources Model
open scoped Classical
open Preprocessing.ClosureB07Polynomial

structure Input where
  n : ℕ
  B : RationalBasis n
  valid : ValidInput B

abbrev Input.S (a : Input) := inputSize a.B
abbrev Input.X (a : Input) := a.n+a.S+1
theorem Input.positive (a : Input) : 1 ≤ a.X := by unfold Input.X; omega

/-- A DFS level can park occurrence lists, independent of the table recycled
between searches. The polynomial summand reserves input, output and kernel
scratch. Units here are addressable integer cells. -/
def hMajor (n : ℕ) := 8 * 32^14 * (n+2)^94
def pageFactor (n S : ℕ) := (4*n+16)*(hMajor n)^5 + (n+S+2)^2048
def scaleCountBound (n S : ℕ) := 54*(n+S+1)^7+1
def bootstrapWords (n S : ℕ) := 8+2*n*n+2*n+2*scaleCountBound n S
def packetPadding (n S : ℕ) := bootstrapWords n S + 8*(n*n) + 20*n + 80
def page (n S : ℕ) := 3^n * pageFactor n S
def bootstrapBits (n S : ℕ) := n+S+Implementation.ClosureThreshold.width n S+scaleCountBound n S+
  (2*n+312*S^4+14+54*(n+S+1)^7*(4*n^3+12))
def cap (n S : ℕ) := 258 + S + bootstrapWords n S + (treeDepth n+100)*page n S

theorem scales_length (a : Input) : (scaleGrid a.B a.valid.1).length ≤ scaleCountBound a.n a.S :=
  (scaleGrid_length_le ..).trans (Nat.add_le_add_right (scaleSteps_polynomial a.B a.valid.1) 1)

private theorem dim_poly : Poly Input.X Input.n := Poly.argument.mono
  (fun a => show a.n ≤ a.X by unfold Input.X; omega)
private theorem size_poly : Poly Input.X Input.S := Poly.argument.mono
  (fun a => show a.S ≤ a.X by unfold Input.X; omega)

theorem scaleCount_poly : Poly Input.X (fun a => scaleCountBound a.n a.S) :=
  ((Poly.constant 54).mul (Poly.argument.pow 7)).add Input.positive (Poly.constant 1)
private theorem bootstrapWords_poly : Poly Input.X (fun a => bootstrapWords a.n a.S) :=
  (((Poly.constant 8).add Input.positive (((Poly.constant 2).mul dim_poly).mul dim_poly)).add
    Input.positive ((Poly.constant 2).mul dim_poly)).add Input.positive ((Poly.constant 2).mul scaleCount_poly)
private theorem bootstrapBits_poly : Poly Input.X (fun a => bootstrapBits a.n a.S) := by
  have w : Poly Input.X (fun a => Implementation.ClosureThreshold.width a.n a.S) :=
    (Poly.constant 10000000).mul (Poly.argument.pow 6)
  exact ((((dim_poly.add Input.positive size_poly).add Input.positive w).add Input.positive scaleCount_poly).add
    Input.positive (((((Poly.constant 2).mul dim_poly).add Input.positive ((Poly.constant 312).mul
    (size_poly.pow 4))).add Input.positive (Poly.constant 14)).add Input.positive
      (((Poly.constant 54).mul (Poly.argument.pow 7)).mul
        (((Poly.constant 4).mul (dim_poly.pow 3)).add Input.positive (Poly.constant 12)))))

theorem list_table_capacity (n S extra : ℕ) (pad : extra ≤ (n+S+2)^2048) :
    (4*n+16)*Lcap n + extra*3^n ≤ page n S := by
  have hh : 2^h n ≤ hMajor n := by exact_mod_cast two_pow_h_poly_bound n
  have list : Lcap n ≤ 3^n*(hMajor n)^5 := by
    calc Lcap n = k n*(2^h n)^5 := by
          change 2^(3*h n)*k n*2^(2*h n) = _
          rw [mul_comm 3, mul_comm 2 (h n),pow_mul,pow_mul]; ring
         _ ≤ _ := Nat.mul_le_mul (k_le_three_pow n) (Nat.pow_le_pow_left hh _)
  unfold page pageFactor
  rw [Nat.mul_add]
  apply Nat.add_le_add
  · simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (Nat.mul_le_mul_left (4*n+16) list)
  · simpa only [Nat.mul_comm] using (Nat.mul_le_mul_right (3^n) pad)

theorem list_capacity (n S : ℕ) : (4*n+16)*Lcap n + (n+1)*3^n ≤ page n S :=
  list_table_capacity n S _ ((show n+1 ≤ n+S+2 by omega).trans (Nat.le_self_pow (by decide) _))

private theorem padding_le (n S : ℕ) : packetPadding n S ≤ (n+S+2)^2048 := by
  let x := n+S+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hn : n ≤ x := by dsimp [x]; omega
  have one : 1 ≤ x^7 := Nat.one_le_pow _ _ (by omega)
  have h₁ := hn.trans (Nat.le_self_pow (by decide : 7 ≠ 0) x)
  have h₂ : n*n ≤ x^7 := (Nat.mul_le_mul hn hn).trans (by
    rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
  have h₃ := Nat.pow_le_pow_left (show n+S+1 ≤ x by dsimp [x]; omega) 7
  have small : packetPadding n S ≤ 256*x^7 := by
    simp only [packetPadding,bootstrapWords,scaleCountBound,Nat.mul_assoc]; omega
  calc
    _ ≤ 256*x^7 := small
    _ ≤ x^8*x^7 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx 8)
    _ = x^15 := (pow_add x 8 7).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem packet_capacity (n S : ℕ) : (4*n+16)*Lcap n + packetPadding n S ≤ page n S := by
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^n)) _).trans
    (list_table_capacity n S _ (padding_le n S))

private theorem factor_poly : Poly Input.X (fun a => pageFactor a.n a.S) := by
  have x := (Poly.argument : Poly Input.X Input.X)
  have n := x.mono (fun a => show a.n ≤ a.X by unfold Input.X; omega)
  have n₂ := n.add Input.positive (Poly.constant 2)
  have major := (Poly.constant (8*32^14)).mul (n₂.pow 94)
  have f := ((Poly.constant 4).mul n).add Input.positive (Poly.constant 16)
  exact (f.mul (major.pow 5)).add Input.positive ((x.add Input.positive (Poly.constant 1)).pow 2048)

theorem cap_growth : Exp Input.n Input.X (fun a => cap a.n a.S) := by
  have x := (Poly.argument : Poly Input.X Input.X)
  have n := x.mono (fun a => show a.n ≤ a.X by unfold Input.X; omega)
  have s := x.mono (fun a => show a.S ≤ a.X by unfold Input.X; omega)
  have depth : Poly Input.X (fun a => treeDepth a.n) :=
    ((Poly.constant 304).mul ((n.add Input.positive (Poly.constant 1)).pow 6)).mono
      (fun a => (treeDepth_eq a.n).le.trans (computedDepth_le_searchBound a.n))
  have pages := (Exp.exponential (n := Input.n) (X := Input.X)).mulPoly factor_poly
  have pages' : Exp Input.n Input.X (fun a => page a.n a.S) := pages
  have stack := pages'.mulPoly (depth.add Input.positive (Poly.constant 100))
  exact (Exp.ofPoly (((Poly.constant 258).add Input.positive s).add Input.positive bootstrapWords_poly)).add Input.positive
    (stack.mono (fun a => (Nat.mul_comm (treeDepth a.n+100) (page a.n a.S)).le))

structure Window where
  ptr : ℕ
  hi : ℕ
  width : ℕ
  above : 257 < ptr

def primeBits (a : Input) := determinantEncodingBound a.B + 19*a.n + a.n*candidateEncodingBound a.B +
  36*hMajor a.n+24

def meshBits (a : Input) := 2*(primeBits a + a.S + candidateEncodingBound a.B +
  (depthSearchBound a.n+1)*(4*a.n^3+19+23*depthSearchBound a.n+candidateEncodingBound a.B) + 10*a.n)+17

def payloadBits (a : Input) := bootstrapBits a.n a.S + primeBits a + meshBits a +
  (6*a.S+7) + 10^20*(a.n+a.S+2)^256
def stdWidth (a : Input) := 100*(a.n+a.S+payloadBits a+2)^6

def rootWindow (a : Input) : Window := ⟨258,cap a.n a.S,stdWidth a,by decide⟩

theorem rootWidth_poly : Poly Input.X (fun a => (rootWindow a).width) := by
  let n := dim_poly
  let t := size_poly
  let x := (Poly.argument : Poly Input.X Input.X)
  let c := fun k => (Poly.constant (X := Input.X) k)
  have det : Poly Input.X (fun a => determinantEncodingBound a.B) :=
    (((c 2).mul ((n.mul n).add Input.positive (n.mul t))).add Input.positive
      ((c 4).mul ((n.mul (t.add Input.positive (c 1))).add Input.positive (c 1)))).add Input.positive (c 3)
  have cand : Poly Input.X (fun a => candidateEncodingBound a.B) :=
    ((((c 2).mul n).add Input.positive ((c 312).mul (t.pow 4))).add Input.positive (c 14)).add Input.positive
      (((c 54).mul (x.pow 7)).mul (((c 4).mul (n.pow 3)).add Input.positive (c 12)))
  have maj := (c (8*32^14)).mul ((n.add Input.positive (c 2)).pow 94)
  have pr : Poly Input.X primeBits :=
    (((det.add Input.positive ((c 19).mul n)).add Input.positive (n.mul cand)).add
      Input.positive ((c 36).mul maj)).add Input.positive (c 24)
  have dp := (c 304).mul ((n.add Input.positive (c 1)).pow 6)
  have term := ((((c 4).mul (n.pow 3)).add Input.positive (c 19)).add Input.positive
    ((c 23).mul dp)).add Input.positive cand
  have me : Poly Input.X meshBits := ((c 2).mul ((((pr.add Input.positive t).add Input.positive cand).add
    Input.positive ((dp.add Input.positive (c 1)).mul term)).add Input.positive ((c 10).mul n))).add Input.positive (c 17)
  have ns := n.add Input.positive t
  have bits : Poly Input.X payloadBits := ((((bootstrapBits_poly.add Input.positive pr).add Input.positive me).add
    Input.positive (((c 6).mul t).add Input.positive (c 7))).add Input.positive
    ((c (10^20)).mul ((ns.add Input.positive (c 2)).pow 256)))
  exact (c 100).mul (((ns.add Input.positive bits).add Input.positive (c 2)).pow 6)

def Window.env (w : Window) (L : ℕ) : Envelope :=
  ⟨w.hi, w.width + addressBits (max w.hi L) + 2⟩

def Window.unit (w : Window) (L : ℕ) := price (addressBits (max w.hi L)) (w.env L).width

theorem rootUnit_poly (L : ℕ) : Poly Input.X (fun a => (rootWindow a).unit L) := by
  obtain ⟨C,k,hc⟩ := cap_growth
  have db : Poly Input.X (fun a => addressBits (cap a.n a.S)) := by
    have major := ((Poly.constant (addressBits C+2)).add Input.positive ((Poly.constant 2).mul dim_poly)).add
      Input.positive ((Poly.constant k).mul (Poly.argument : Poly Input.X Input.X))
    apply major.mono
    intro a
    have h := Nat.size_le_size (hc a)
    have h₁ := Implementation.addressBits_mul_le (C*3^a.n) (a.X^k)
    have h₂ := Implementation.addressBits_mul_le C (3^a.n)
    have h₃ := Implementation.addressBits_pow_le 3 a.n
    have h₄ := Implementation.addressBits_pow_le a.X k
    change addressBits (cap a.n a.S) ≤ addressBits _ at h
    rw [show addressBits 3 = 2 by decide] at h₃
    have hk := Nat.mul_le_mul_left k (Implementation.MatrixParsing.addressBits_le_value a.X)
    rw [Nat.mul_comm a.n 2] at h₃
    omega
  have ab := (db.maximum Input.positive (Poly.constant (addressBits L))).mono
    (fun a => show addressBits (max (cap a.n a.S) L) ≤ max (addressBits (cap a.n a.S)) (addressBits L) by
      rcases le_total (cap a.n a.S) L with h | h <;> simp [h])
  have wb := (rootWidth_poly.add Input.positive ab).add Input.positive (Poly.constant 2)
  exact ((Poly.constant 1).add Input.positive ((Poly.constant 3).mul ab)).add Input.positive
    ((wb.add Input.positive (Poly.constant 1)).pow 2)

/-- The bank owns the compiler control cell. Direct registers 0, 1 and 2
contain the packet pointer, break-cell pointer and high endpoint. The break
cell is separate from both the bank and the addressed packet. -/
def packet (w : Window) (xs : List ℤ) : HProp :=
  hexists fun v : Fin 256 → ℤ => fun h =>
    (v 0 = w.ptr ∧ v 1 = 257 ∧ v 2 = w.hi) ∧
    (Regs bank 0 v ∗ IsArray w.ptr (↑xs.length :: xs) ∗
      Pool 257 (w.ptr+xs.length+1) w.hi) h

def readPacket (w : Window) (m : Memory) : List ℤ :=
  List.ofFn fun i : Fin (m w.ptr).toNat => m (w.ptr+1+i.val)

def packetRegs (w : Window) (r : Fin 256) : ℤ :=
  if r = 0 then w.ptr else if r = 1 then 257 else if r = 2 then w.hi else 0

theorem packet_exists (w : Window) (xs : List ℤ) (room : w.ptr+xs.length+1 ≤ w.hi) :
    ∃ m, holds (packet w xs) m := by
  let v := packetRegs w
  have h := bank_pool_array bank 0 w.ptr 257 (w.hi-(w.ptr+xs.length+1)) v
    (↑xs.length :: xs) (by decide) w.above
  have e : w.ptr + (xs.length+1) + (w.hi-(w.ptr+xs.length+1)) = w.hi := by omega
  dsimp only at h
  simp only [List.length_cons] at h
  rw [e] at h
  obtain ⟨f,hf⟩ := h
  exact ⟨_,f,v,by simp [v,packetRegs],by simpa only [Nat.add_assoc] using hf⟩

private theorem packet_array {w : Window} {xs : List ℤ} {m : Memory} (hm : holds (packet w xs) m) :
    holds (IsArray w.ptr (↑xs.length :: xs)) m := by
  obtain ⟨f,v,_,hf⟩ := hm
  exact holds_left (holds_right (show holds (Regs bank 0 v ∗ IsArray w.ptr (↑xs.length :: xs) ∗
    Pool 257 (w.ptr+xs.length+1) w.hi) m from ⟨f,hf⟩))

theorem packet_unique (w : Window) (xs : List ℤ) (m : Memory) (hm : holds (packet w xs) m) :
    readPacket w m = xs := by
  have h := packet_array hm
  have head := holds_read h (fun _ ha => array_value ha (i := 0) (by simp))
  change m (w.ptr+0) = (xs.length : ℤ) at head
  rw [Nat.add_zero] at head
  change readArray m (w.ptr+1) (m w.ptr).toNat = xs
  rw [head,Int.toNat_natCast]
  apply List.ext_getElem (by simp [readArray])
  intro i _ hi
  have hi' : i+1 < (↑xs.length :: xs).length := by simpa using hi
  have hv : m (w.ptr+(i+1)) = (↑xs.length :: xs)[i+1] :=
    holds_read h (fun _ ha => array_value ha hi')
  simp only [readArray,List.getElem_ofFn]
  change m (w.ptr+1+i) = xs[i]
  rw [show w.ptr+1+i = w.ptr+(i+1) by omega]; exact hv

def Window.fits (w : Window) (len levels stride width : ℕ) : Prop :=
  w.ptr+len+1+levels*stride ≤ w.hi ∧ width ≤ w.width

def sized (w : Window) (a : Input) (levels : ℕ) (xs : List ℤ) :=
  w.fits xs.length levels (page a.n a.S) (stdWidth a)

def localPre (w : Window) (a : Input) (levels : ℕ) (xs : List ℤ) : HProp :=
  fun h => sized w a levels xs ∧ packet w xs h

def raw (a : Input) : HProp := fun h =>
  h = Heap.slice (Finset.range (cap a.n a.S)) (loadBits (encodeBasis a.B))

theorem raw_initial (a : Input) : holds (raw a ∗ emp) (loadBits (encodeBasis a.B)) := by
  rw [sep_emp]; exact ⟨_,rfl⟩

theorem initial_dense (a : Input) : Dense (loadBits (encodeBasis a.B)) (cap a.n a.S) := by
  intro i hi
  have h := Finset.mem_range.mp (loadBits_support_subset _ hi)
  change i < a.S+1 at h
  unfold cap; omega

/-- Public observation is stable under every extension of the owned output
footprint. This includes the tagged header and every bit named by the header. -/
def published (a : Input) (o : Option (Vec a.n)) : HProp := fun h =>
  ∀ m : Memory, (∀ i z, h i = some z → m i = z) →
    WellFormedBuffer m ∧ (m 0).toNat < cap a.n a.S ∧ decodeOutput a.n m = o

theorem published_unique (a : Input) (m : Memory) (o) (hh : holds (published a o) m) :
    decodeOutput a.n m = o := by
  obtain ⟨f,h⟩ := hh
  apply (h m ?_).2.2
  intro i z hz
  by_cases hi : i ∈ f <;> simp_all [Heap.slice]

def ctx (a : Input) := wordsB a.B ++ configWords (parameters a.B a.valid.1)
def seeded (a : Input) := ctx a ++ wordsV (initial a.B a.valid).val
private theorem wordsV_length {n} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]
private theorem wordsB_length {n} (B : RationalBasis n) : (wordsB B).length = 1+2*n*n := by
  simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,wordsV_length,Nat.mul_comm,Nat.add_comm]
private theorem scalesWords_length (ls : List ℚ) : (ls.flatMap wordsQ).length = 2*ls.length := by
  induction ls with | nil => rfl | cons x xs ih => simp [wordsQ,ih]; omega

theorem seeded_size (a : Input) : (seeded a).length+1 ≤ bootstrapWords a.n a.S := by
  have hl := scales_length a
  simp only [seeded,ctx,configWords,parameters,List.length_append,List.length_cons,List.length_nil,
    scalesWords_length,wordsV_length,wordsB_length,bootstrapWords]
  omega

private theorem rat_words (q : ℚ) {z} (h : z ∈ wordsQ q) : bits z ≤ (FasterSVP.GDD26.encRat q).length := by
  simp only [wordsQ,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl <;> simp [Preprocessing.Encoding.encRat_length,bits,FasterSVP.RAM.bits] <;> omega

private theorem vec_words {n} {v : Vec n} {z} (h : z ∈ wordsV v) : ∃ i, z ∈ wordsQ (v i) := by
  simpa [wordsV,List.mem_flatten,List.mem_ofFn] using h

private theorem seeded_width (a : Input) : ∀ z ∈ seeded a, bits z ≤ bootstrapBits a.n a.S := by
  let K := bootstrapBits a.n a.S
  have ge (i j) {z} (hz : z ∈ wordsQ (a.B i j)) : bits z ≤ K := by
    have h := (rat_words _ hz).trans (Preprocessing.matrix_entry_encoding_length_le a.B i j)
    change bits z ≤ a.S at h
    dsimp [K,bootstrapBits]; omega
  have wd := Implementation.ClosureThreshold.widths a.n a.S
  have wd' : ∀ z ∈ ([treeDepth a.n,Q a.n,h a.n,N a.n,(scaleGrid a.B a.valid.1).length] : List ℤ), bits z ≤ K := by
    have hl := (Implementation.MatrixParsing.addressBits_le_value _).trans (scales_length a)
    rw [treeDepth_eq]
    have hd := wd.depth; have hq := wd.nodes; have hh := wd.height; have hn := wd.intensity
    intro z hz
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> change addressBits _ ≤ K <;> dsimp [K,bootstrapBits] <;> omega
  intro z hz
  change bits z ≤ K
  simp only [seeded,ctx,List.mem_append] at hz
  rcases hz with (hz|hz)|hz
  · rcases (List.mem_cons.mp hz) with rfl|hz
    · have h := Implementation.MatrixParsing.addressBits_le_value a.n
      change addressBits a.n ≤ K; dsimp [K,bootstrapBits]; omega
    · obtain ⟨v,hv,hz⟩ := List.mem_flatten.mp hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
      obtain ⟨j,hj⟩ := vec_words hz
      exact ge i j hj
  · simp only [configWords,parameters,List.mem_append] at hz
    rcases hz with hz|hz
    · exact wd' _ hz
    · obtain ⟨q,hq,hz⟩ := List.mem_flatMap.mp hz
      have h := (rat_words _ hz).trans (scaleGrid_encoding_polynomial a.B a.valid.1 q hq)
      change bits z ≤ 2*a.n+312*a.S^4+14+54*(a.n+a.S+1)^7*(4*a.n^3+12) at h
      dsimp [K,bootstrapBits]; omega
  · obtain ⟨i,hi⟩ := vec_words hz
    obtain ⟨j,hj⟩ := initial_column a.B a.valid
    rw [hj] at hi
    exact ge i j hi

theorem seeded_sized (a : Input) : sized (rootWindow a) a (treeDepth a.n+30) (seeded a) := by
  have h := seeded_size a
  refine ⟨?_,le_rfl⟩
  change 258+_+1+_ ≤ cap _ _
  unfold cap; simp only [Nat.add_mul]; omega

def candidateRep (w : Window) (a : Input) (v : Candidate a.B) := packet w (wordsV v.val)

def incumbent (a : Input) (v : Candidate a.B) := infNorm v.val ≤ infNorm (initial a.B a.valid).val

def writable (w : Window) (a : Input) (v : Candidate a.B) : HProp :=
  fun h => incumbent a v ∧ candidateRep w a v h

theorem incumbent_bits (a : Input) (v : Candidate a.B) (h : incumbent a v) :
    ∀ z ∈ wordsV v.val, bits z ≤ payloadBits a := by
  intro z hz
  obtain ⟨i,hi⟩ := vec_words hz
  have bound := W06ScaleIterationWidth.scalar a.B a.valid v.val v.property.1
    (h.trans (initial_min a.B a.valid ⟨0,a.valid.1⟩)) i
  change _ ≤ 6*a.S+7 at bound
  exact (rat_words _ hi).trans (bound.trans (by unfold payloadBits; omega))

theorem basic_candidate_bits (r : Reduction) (a : Input) (v : BasicResult a.B)
    (hv : v ∈ (basic r a.B a.valid).value.support) : ∀ z ∈ wordsV v.best.val, bits z ≤ payloadBits a :=
  incumbent_bits a v.best (basic_norm _ _ _ _ hv)

theorem incumbent_capacity (a : Input) (v : Candidate a.B) (h : incumbent a v) :
    (FasterSVP.GDD26.encVec v.val).length < cap a.n a.S := by
  let x := a.n+a.S+1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hn : a.n ≤ x := by dsimp [x]; omega
  have hs : a.S ≤ x := by dsimp [x]; omega
  have sq : a.n*a.S ≤ x^7 :=
    (Nat.mul_le_mul hn hs).trans (by rw [← sq]; exact Nat.pow_le_pow_right hx (by decide))
  have dim := hn.trans (Nat.le_self_pow (by decide : 7 ≠ 0) x)
  have enc := incumbent_encoding a.B a.valid v h
  change _ ≤ a.n*(6*a.S+7) at enc
  rw [Nat.mul_add,show a.n*(6*a.S) = 6*(a.n*a.S) by ring,Nat.mul_comm a.n 7] at enc
  change _ < 258+a.S+(8+2*a.n*a.n+2*a.n+2*(54*x^7+1))+(treeDepth a.n+100)*page a.n a.S
  omega

def readCandidate (w : Window) (a : Input) (m : Memory) : Candidate a.B :=
  let v : Vec a.n := fun i => (m (w.ptr+1+2*i.val) : ℚ) / (m (w.ptr+2+2*i.val) : ℚ)
  (checked a.B v).getD (initial a.B a.valid)

theorem bootstrap_packets_exist (a : Input) :
    (∃ m, holds (packet (rootWindow a) (wordsB a.B)) m) ∧
    (∃ m, holds (packet (rootWindow a) (0 :: ctx a)) m) := by
  have h := seeded_size a
  simp only [seeded,ctx,List.length_append] at h
  have n := a.valid.1
  constructor <;> apply packet_exists <;> change 258+_+1 ≤ cap _ _ <;>
    simp only [ctx,cap,List.length_append,List.length_cons,wordsV_length] at * <;> omega

inductive Id
  | parse | parameters | candidate | prime | gamma | preprocess | grid | leaf | merge
  | build | terminal | guard | basic | amplify | dispatch | write | reduceBasis | exactSmall
  deriving DecidableEq

/-- Each constructor is one callable mode. Branch tags, the input matrix,
parameters and the ordered occurrence lists are part of the actual input. -/
inductive Request (a : Input) : Id → Type
  | parse : Request a .parse
  | parameters : Request a .parameters
  | seed : Request a .candidate
  | update (b : Candidate a.B) (v : Vec a.n) : Request a .candidate
  | prime (ell : ℚ) : Request a .prime
  | gamma (p : ℕ) : Request a .gamma
  | preprocess (ell : ℚ) (g : Gamma a.n) : Request a .preprocess
  | root (g : Gamma a.n) (ell : ℚ) : Request a .grid
  | shift (d : GridData a.n) : Request a .grid
  | leaf (d : GridData a.n) (c : Vec a.n) : Request a .leaf
  | merge (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n)) : Request a .merge
  | build (d : GridData a.n) (left : Fin (treeDepth a.n+1)) (c : Vec a.n) : Request a .build
  | terminal (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) (best : Candidate a.B) :
      Request a .terminal
  | workCheck (left fee : ℕ) : Request a .guard
  | listCheck (len : ℕ) : Request a .guard
  | basic : Request a .basic
  | amplify : Request a .amplify
  | dispatch : Request a .dispatch
  | write : Request a .write
  | reduceBasis (A : RationalBasis a.n) : Request a .reduceBasis
  | exactSmall : Request a .exactSmall

def gammaWords {n} (g : Gamma n) : List ℤ :=
  (g.p : ℤ) :: ((List.ofFn (fun i => (g.u i : ℤ))) ++ wordsB g.basis)
def gridWords {n} (d : GridData n) := gammaWords d.gamma ++ wordsQ d.ell ++ wordsQ d.delta
def listWords {n} (xs : List (Vec n)) := (xs.length : ℤ) :: xs.flatMap wordsV
def answerWords {α} (f : α → List ℤ) : Answer α → List ℤ
  | .ok x => 0 :: f x
  | .error e => [-((e.ctorIdx+1 : ℕ) : ℤ)]

/-- Protocols are defined below, never supplied by an obligation witness. -/
structure Protocol where
  In : Type
  Out : Type
  pre : In → HProp
  post : Out → HProp
  decode : Memory → Out
  model : In → Comp Out

def fixed (P Q : HProp) (cost : Comp Unit) : Protocol :=
  ⟨Unit,Unit,fun _ => P,fun _ => Q,fun _ => (),fun _ => cost⟩

def wire {α} (a : Input) (w : Window) (levels : ℕ) (payload : List ℤ)
    (encode : α → List ℤ) (c : Comp α) : Protocol :=
  ⟨Unit,List ℤ,fun _ => localPre w a levels payload,packet w,readPacket w,fun _ => mapC encode c⟩

def resultPort (a : Input) (w : Window) (P : HProp) (c : Comp (Candidate a.B)) : Protocol :=
  ⟨Unit,Candidate a.B,fun _ => P,candidateRep w a,readCandidate w a,fun _ => c⟩

def ready (a : Input) (w : Window) := localPre w a (treeDepth a.n+30) (seeded a)

def Request.payload {a : Input} {i} : Request a i → List ℤ
  | .parse => [] | .parameters => wordsB a.B | .seed => 0 :: ctx a
  | .update b v => [1] ++ wordsB a.B ++ wordsV b.val ++ wordsV v
  | .prime ell => wordsB a.B ++ wordsQ ell
  | .gamma p => wordsB a.B ++ [(p : ℤ)]
  | .preprocess ell g => wordsB a.B ++ wordsQ ell ++ gammaWords g
  | .root g ell => [0] ++ wordsB a.B ++ gammaWords g ++ wordsQ ell
  | .shift d => [1] ++ wordsB a.B ++ gridWords d
  | .leaf d c => wordsB a.B ++ gridWords d ++ wordsV c
  | .merge d j xs ys => wordsB a.B ++ gridWords d ++ [↑j] ++ listWords xs ++ listWords ys
  | .build d k c => wordsB a.B ++ gridWords d ++ [↑k.val] ++ wordsV c
  | .terminal d z xs ys b =>
      wordsB a.B ++ gridWords d ++ wordsV z ++ listWords xs ++ listWords ys ++ wordsV b.val
  | .workCheck left fee => [0,left,fee] | .listCheck len => [1,len,Lcap a.n]
  | .basic | .amplify | .dispatch => seeded a
  | .write => [] | .reduceBasis A => wordsB A | .exactSmall => wordsB a.B

def Request.levels {a : Input} {i} : Request a i → ℕ
  | .build _ k _ => k.val+12
  | .basic => treeDepth a.n+20 | .amplify => treeDepth a.n+26 | .dispatch => treeDepth a.n+30
  | .terminal .. => 8 | .leaf .. | .merge .. => 5 | .root .. | .preprocess .. => 4
  | .shift .. => 3 | .workCheck .. | .listCheck .. => 1 | _ => 2

def Request.input {a : Input} {i} (q : Request a i) (w : Window) := localPre w a q.levels q.payload

def wireAt {a : Input} {i α} (q : Request a i) (w : Window) (enc : α → List ℤ) (c : Comp α) :=
  wire a w q.levels q.payload enc c

def readBasis (n : ℕ) (w : Window) (m : Memory) : RationalBasis n :=
  fun i j => let slot := w.ptr+2+2*(i.val*n+j.val)
             (m slot : ℚ) / (m (slot+1) : ℚ)

def protocol (red : Reduction) {cutoff} (sm : SmallSolution cutoff) (a : Input) (w : Window) :
    {i : Id} → Request a i → Protocol
  | _, .parse => fixed (raw a) (packet w (wordsB a.B)) (mapC (fun _ => ()) (Model.parse a.n (encodeBasis a.B)))
  | _, .parameters => fixed (packet w (wordsB a.B)) (packet w (0 :: ctx a))
      (mapC (fun _ => ()) (configure a.B a.valid.1))
  | _, .seed => fixed (packet w (0 :: ctx a)) (ready a w) (costed (overhead a.n a.S) ())
  | _, q@(.update b v) => wireAt q w (fun b : Candidate a.B => wordsV b.val) (costed (overhead a.n a.S) (update b v))
  | _, q@(.prime ell) => wireAt q w (answerWords fun p : ℕ => [(p : ℤ)]) (primeSearch a.B ell)
  | _, q@(.gamma p) => wireAt q w (answerWords gammaWords) (gamma a.B p)
  | _, q@(.preprocess ell g) => wireAt q w (answerWords gammaWords) (preprocess red a.S ell g)
  | _, q@(.root g ell) => wireAt q w (answerWords fun dz => gridWords dz.1 ++ wordsV dz.2) (root a.B g ell)
  | _, q@(.shift d) => wireAt q w (answerWords wordsV) (shift a.S d)
  | _, q@(.leaf d c) => wireAt q w (answerWords listWords) (leaf a.S d c)
  | _, q@(.merge d j xs ys) => wireAt q w (answerWords listWords) (merge a.S d j xs ys)
  | _, q@(.build d k c) => wireAt q w (answerWords listWords) (build a.S d k.val c)
  | _, q@(.terminal d z xs ys b) => wireAt q w (fun r : SearchResult a.B =>
      answerWords (fun _ : Unit => []) (match r.stop with | none => .ok () | some e => .error e) ++ wordsV r.best.val)
      (terminal d z xs ys b)
  | _, q@(.workCheck left fee) => wireAt q w (answerWords fun k : ℕ => [(k : ℤ)]) (costed 24 (guardWork left fee))
  | _, q@(.listCheck len) => wireAt q w (answerWords fun _ => []) (costed 24 (guardList len (Lcap a.n)))
  | _, q@(.basic) => resultPort a w (q.input w) (mapC BasicResult.best (basic red a.B a.valid))
  | _, q@(.amplify) => resultPort a w (q.input w) (amplified red a.B a.valid)
  | _, .dispatch => resultPort a w (ready a w) (solve red sm a.B a.valid)
  | _, .write => ⟨Candidate a.B,Option (Vec a.n),writable w a,published a,decodeOutput a.n,
      fun v => costed (overhead a.n a.S + (FasterSVP.GDD26.encVec v.val).length) (some v.val)⟩
  | _, q@(.reduceBasis A) => ⟨Unit,RationalBasis a.n,fun _ => q.input w,fun M => packet w (wordsB M),
      readBasis a.n w,fun _ => costed (red.cost A) (red.select A)⟩
  | _, q@(.exactSmall) => resultPort a w (q.input w)
      (if hn : a.n < cutoff then small sm a.B a.valid hn else Comp.pure (initial a.B a.valid))

def PrimeAt (a : Input) (ell : ℚ) (p : ℕ) := Except.ok p ∈ (primeSearch a.B ell).value.support
def GammaAt (a : Input) (ell : ℚ) (g : Gamma a.n) :=
  ∃ p, PrimeAt a ell p ∧ Except.ok g ∈ (gamma a.B p).value.support
def ReducedAt (red : Reduction) (a : Input) (ell : ℚ) (g : Gamma a.n) :=
  ∃ g₀, GammaAt a ell g₀ ∧ Except.ok g ∈ (preprocess red a.S ell g₀).value.support
def RootAt (red : Reduction) (a : Input) (ell : ℚ) (d : GridData a.n) (z : Vec a.n) :=
  ∃ g, ReducedAt red a ell g ∧ Except.ok (d,z) ∈ (root a.B g ell).value.support

/-- Local contracts need only implement the domains on which Algorithm 2
calls them. The scale, prime, reduced basis and mesh belong to the same run.
A DFS offset may be any representative in this grid. -/
def activeGrid (red : Reduction) (a : Input) (d : GridData a.n) : Prop :=
  ∃ ell ∈ scaleGrid a.B a.valid.1, ∃ z, RootAt red a ell d z

/-- Actual DFS offsets, including the right child formed from this very left
offset. False-positive prime paths and finite random aborts use the same code. -/
inductive NodeAt (r : Reduction) (a : Input) (d : GridData a.n) : ℕ → Vec a.n → Prop
  | root {ell z} : ell ∈ scaleGrid a.B a.valid.1 → RootAt r a ell d z → NodeAt r a d (treeDepth a.n) z
  | left {k c v} : NodeAt r a d (k+1) c → Except.ok v ∈ (shift a.S d).value.support → NodeAt r a d k v
  | right {k c v} : NodeAt r a d (k+1) c → Except.ok v ∈ (shift a.S d).value.support →
      NodeAt r a d k (reduceCoset d.gamma.basis (v-c))

theorem NodeAt.active {r a d k c} (h : NodeAt r a d k c) : activeGrid r a d := by
  induction h with
  | root he hr => exact ⟨_,he,_,hr⟩
  | left _ _ ih | right _ _ ih => exact ih

theorem ReducedAt.valid {r a ell g} (spec : ReductionSpec r) (h : ReducedAt r a ell g) :
    ValidInput g.basis := by
  obtain ⟨g₀,_,h⟩ := h
  obtain ⟨A,ha,rfl,_⟩ := reduced_return h
  by_cases hv : ValidInput g₀.basis
  · simp only [reduced,ite_eq_left hv,costed_value,PMF.mem_support_pure_iff,Option.some.injEq] at ha
    rw [show ( {g₀ with basis := A} : Gamma a.n).basis = A from rfl,ha]
    exact ⟨hv.1,FasterSVP.GDD26.A4Math.det_ne_zero_of_sameLattice (spec _ hv).1 hv.2⟩
  · simp [reduced,hv] at ha

def MergeAt (r : Reduction) (a : Input) (d : GridData a.n) (j : ℕ) (xs ys : List (Vec a.n)) : Prop :=
  ∃ k c offset, NodeAt r a d (k+1) c ∧ Except.ok offset ∈ (shift a.S d).value.support ∧
    j = treeDepth a.n-(k+1) ∧ Except.ok xs ∈ (build a.S d k offset).value.support ∧
    Except.ok ys ∈ (build a.S d k (reduceCoset d.gamma.basis (offset-c))).value.support

def TerminalAt (r : Reduction) (a : Input) (d : GridData a.n) (z : Vec a.n) (xs ys : List (Vec a.n)) : Prop :=
  (∃ ell ∈ scaleGrid a.B a.valid.1, RootAt r a ell d z) ∧
    Except.ok xs ∈ (build a.S d (treeDepth a.n) z).value.support ∧
    Except.ok ys ∈ (build a.S d (treeDepth a.n) z).value.support

def Request.domain (red : Reduction) {a : Input} {i} (q : Request a i) : Prop :=
  match q with
  | .update b _ => incumbent a b
  | .prime ell => ell ∈ scaleGrid a.B a.valid.1
  | .gamma p => ∃ ell ∈ scaleGrid a.B a.valid.1, PrimeAt a ell p
  | .preprocess ell g => ell ∈ scaleGrid a.B a.valid.1 ∧ GammaAt a ell g
  | .reduceBasis A => ValidInput A ∧ ∃ ell ∈ scaleGrid a.B a.valid.1, ∃ g, GammaAt a ell g ∧ A = g.basis
  | .root g ell => ell ∈ scaleGrid a.B a.valid.1 ∧ ReducedAt red a ell g
  | .shift d => activeGrid red a d
  | .leaf d c => NodeAt red a d 0 c
  | .build d k c => NodeAt red a d k.val c
  | .merge d j xs ys => MergeAt red a d j xs ys
  | .terminal d z xs ys b => TerminalAt red a d z xs ys ∧ incumbent a b
  | _ => True

def Request.widthOK {a : Input} {i} (q : Request a i) := ∀ z ∈ q.payload, bits z ≤ payloadBits a

def Request.placement {a : Input} {i} (q : Request a i) (w : Window) : Prop :=
  match q with
  | .parse | .parameters | .seed | .dispatch | .write => w = rootWindow a
  | _ => True

def callable (red : Reduction) {a : Input} {i} (q : Request a i) (w : Window) : Prop :=
  q.placement w ∧ q.domain red ∧ q.widthOK

theorem seeded_bits (a : Input) {z} (hz : z ∈ seeded a) : bits z ≤ payloadBits a :=
  (seeded_width a z hz).trans (by unfold payloadBits; omega)

theorem root_callables (red : Reduction) (a : Input) :
    callable red (.parse : Request a _) (rootWindow a) ∧ callable red (.parameters : Request a _) (rootWindow a) ∧
    callable red (.seed : Request a _) (rootWindow a) ∧ callable red (.dispatch : Request a _) (rootWindow a) ∧
    callable red (.write : Request a _) (rootWindow a) := by
  refine ⟨⟨rfl,trivial,by simp [Request.widthOK,Request.payload]⟩,⟨rfl,trivial,?_⟩,⟨rfl,trivial,?_⟩,
    ⟨rfl,trivial,fun _ hz => seeded_bits a hz⟩,⟨rfl,trivial,by simp [Request.widthOK,Request.payload]⟩⟩
  · intro z hz
    exact seeded_bits a (List.mem_append_left _ (List.mem_append_left _ hz))
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Nat.zero_le _
    · exact seeded_bits a (List.mem_append_left _ hz)

theorem prime_bits (a : Input) {ell p} (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell p) :
    p.size ≤ primeBits a := by
  have r := (primeLoop_range _ _ _ _ _ p hp).2
  have hy := Nat.mul_le_mul_left 2 (primeSearchLower_integer_bound a.B ell)
  have hlt : p < 2^((FasterSVP.GDD26.encRat (primeTarget a.B ell)).length+3) := by
    rw [show (FasterSVP.GDD26.encRat (primeTarget a.B ell)).length+3 =
      ((FasterSVP.GDD26.encRat (primeTarget a.B ell)).length+1)+2 by omega,pow_add]
    have := Nat.one_le_pow ((FasterSVP.GDD26.encRat (primeTarget a.B ell)).length+1) 2 (by decide)
    norm_num only [Nat.reducePow]; omega
  exact (Nat.size_le.mpr hlt).trans (by
    have := primeTarget_candidate_encoding a.B a.valid.1 ell he
    dsimp [primeBits,hMajor]; omega)

theorem mesh_bits (a : Input) {ell p} (he : ell ∈ scaleGrid a.B a.valid.1) (hp : PrimeAt a ell p) :
    (FasterSVP.GDD26.encRat (mesh a.B p ell)).length ≤ payloadBits a := by
  have r := (primeLoop_range _ _ _ _ _ p hp).1
  have pos := primeSearchLower_ge_two a.B ell
  have h := Implementation.scheduledMesh_candidate_encoding a.B p a.valid.1 (by omega) ell he
  have k := prime_bits a he hp
  unfold Implementation.scheduledMeshEncodingBound at h
  change _ ≤ 2*(p.size+a.S+_+_+_)+17 at h
  exact h.trans (by unfold payloadBits meshBits; omega)

theorem root_mesh_bits (r : Reduction) (a : Input) {ell d z}
    (he : ell ∈ scaleGrid a.B a.valid.1) (h : RootAt r a ell d z) :
    ∀ b ∈ wordsQ d.delta, bits b ≤ payloadBits a := by
  obtain ⟨g,⟨raw,⟨p,hp,hg⟩,hr⟩,hz⟩ := h
  obtain ⟨A,_,rfl,_⟩ := reduced_return hr
  obtain ⟨rfl,_⟩ := root_return hz
  intro b hb
  apply (rat_words _ hb).trans
  change (FasterSVP.GDD26.encRat (mesh a.B raw.p ell)).length ≤ _
  rw [gamma_prime_tag hg]
  exact mesh_bits a he hp

theorem payload_fits_word (a : Input) : payloadBits a ≤ stdWidth a := by
  let b := a.n+a.S+payloadBits a+2
  exact (show payloadBits a ≤ b by dsimp [b]; omega).trans
    ((Nat.le_self_pow (by decide : 6 ≠ 0) b).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 100)))

theorem listWords_length {n} (xs : List (Vec n)) : (listWords xs).length = 1+2*n*xs.length := by
  have aux (ys : List (Vec n)) : (ys.flatMap wordsV).length = (2*n)*ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.flatMap_cons,List.length_append,wordsV_length,ih,List.length_cons]; ring
  simp [listWords,aux,Nat.add_comm]

def Request.listsFit {a : Input} {i} (q : Request a i) : Prop :=
  match q with
  | .merge _ _ xs ys | .terminal _ _ xs ys _ => xs.length ≤ Lcap a.n ∧ ys.length ≤ Lcap a.n
  | _ => True

theorem Request.listsFit_of_domain {a : Input} {i} (q : Request a i) (r : Reduction) (h : q.domain r) :
    q.listsFit := by
  cases q <;> try trivial
  case merge =>
    obtain ⟨_,_,_,_,_,_,hx,hy⟩ := h
    exact ⟨build_length _ _ _ _ _ hx,build_length _ _ _ _ _ hy⟩
  case terminal =>
    exact ⟨build_length _ _ _ _ _ h.1.2.1,build_length _ _ _ _ _ h.1.2.2⟩

theorem Request.room {a : Input} {i} (q : Request a i) (ls : q.listsFit) :
    q.payload.length+1 ≤ page a.n a.S := by
  have large := packet_capacity a.n a.S
  simp only [packetPadding] at large
  have seed := seeded_size a
  have ctxLen : (ctx a).length ≤ bootstrapWords a.n a.S := by
    simp only [seeded,List.length_append] at seed; omega
  have twoLists (xs ys : List (Vec a.n)) (hx : xs.length ≤ Lcap a.n) (hy : ys.length ≤ Lcap a.n) :
      (2*a.n)*xs.length+(2*a.n)*ys.length ≤ (4*a.n+16)*Lcap a.n := by
    have h := Nat.add_le_add (Nat.mul_le_mul_left (2*a.n) hx) (Nat.mul_le_mul_left (2*a.n) hy)
    apply h.trans
    rw [Nat.add_mul]
    ring_nf
    omega
  cases q <;> simp only [Request.listsFit] at ls
  all_goals try obtain ⟨hx,hy⟩ := ls; have pair := twoLists _ _ hx hy
  all_goals simp only [Request.payload,gammaWords,gridWords,wordsQ,List.length_append,List.length_cons,
    List.length_nil,List.length_ofFn,listWords_length,wordsB_length,wordsV_length,Nat.mul_assoc]
  all_goals try simp only [Nat.mul_assoc] at pair
  all_goals omega

/-- The parent packet and one complete spill page lie below the child's first
cell. The child reuses the parent's high endpoint and width, so the actual
instruction price, placement limit and prefix envelope agree definitionally. -/
def Window.atOffset (w : Window) (len spill stride : ℕ) : Window :=
  ⟨w.ptr+len+1+spill*stride,w.hi,w.width,by have := w.above; omega⟩

def childWindow {a : Input} {i} (q : Request a i) (w : Window) (spill : ℕ) : Window :=
  w.atOffset q.payload.length spill (page a.n a.S)

private theorem nested_arithmetic (base old new stride k j parked hi : ℕ)
    (parent : base+old+1+k*stride ≤ hi) (room : new+1 ≤ stride) (levels : j+parked+1 ≤ k) :
    base+old+1+parked*stride+new+1+j*stride ≤ hi := by
  have h := Nat.mul_le_mul_right stride levels
  simp only [Nat.add_mul,Nat.one_mul] at h
  omega

private theorem Window.fits_offset (w : Window) (old new stride depth sub spill width : ℕ)
    (h : w.fits old depth stride width) (room : new+1 ≤ stride) (levels : sub+spill+1 ≤ depth) :
    (w.atOffset old spill stride).fits new sub stride width :=
  ⟨nested_arithmetic _ _ _ _ _ _ _ _ h.1 room levels,h.2⟩

theorem nested_sized {a : Input} {i j} (parent : Request a i) (child : Request a j) (w : Window)
    (hs : sized w a parent.levels parent.payload) (ls : child.listsFit)
    (spill : ℕ) (levels : child.levels+spill+1 ≤ parent.levels) :
    sized (childWindow parent w spill) a child.levels child.payload :=
  w.fits_offset parent.payload.length child.payload.length (page a.n a.S) parent.levels child.levels
    spill (stdWidth a) hs (child.room ls) levels

def Protocol.entry (p : Protocol) (m : Memory) := ∃ x, holds (p.pre x) m

structure Certificate (t : Text) (p : Protocol) where
  exec : Returning ctl (lowered t) p.entry
  ceiling : ℕ
  bounded : ∀ s, p.entry s.mem → exec.bound s ≤ ceiling

def Contract {t : Text} {p : Protocol} (c : Certificate t p) (w : Window) (L : ℕ) :=
  Refines c.exec p.pre p.post p.decode p.model (w.unit L) L (w.env L)

structure Component (t : Text) (p : Protocol) (w : Window) (L : ℕ) where
  certificate : Certificate t p
  refines : Contract certificate w L

end LinftySVP.Layered.Main
