import LinftySVP.Layered.Enumeration.Impl.Collect.CompareColumn
import LinftySVP.Layered.Enumeration.Impl.Collect.Parent

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open Implementation.MatrixParsing (matrixValues)
open scoped Classical
open private Candidate.basis_fraction Candidate.fractionWords Candidate.matrix_index Candidate.matrix_fraction_words
  Candidate.fractionWords_length Candidate.IntegerPreimage.counted
  from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

def seedVec (a : Input) : Vec a.n := (initial a.B a.valid).val

theorem columnWords_of_basis {a : Input} {m : Memory} {b : ℕ}
    (data : Stored m b (wordsB a.B)) (j : Fin a.n) :
    ColumnWords m (b+1+2*j.val) (2*a.n) ((column a.B a.valid j).val) := by
  rw [Candidate.basis_fraction] at data
  have rest := stored_right (xs := [(a.n : ℤ)]) data
  intro i
  let k := i.val*a.n+j.val
  have len : (Candidate.fractionWords (matrixValues a.B)).length = 2*(a.n*a.n) := by simp [Candidate.fractionWords_length]
  have hen : k < a.n*a.n := Candidate.matrix_index i j
  obtain ⟨hn,hd⟩ := Candidate.matrix_fraction_words a.B i j
  have n1 : b+1+2*j.val+i.val*(2*a.n) = b+1+2*k := by unfold k; ring
  exact ⟨n1.symm ▸ (rest (2*k) (by change 2*k < (Candidate.fractionWords _).length; rw [len]; omega)).trans hn,
    (show b+1+2*j.val+i.val*(2*a.n)+1 = b+1+(2*k+1) by omega).symm ▸
      (rest (2*k+1) (by change 2*k+1 < (Candidate.fractionWords _).length; rw [len]; omega)).trans hd⟩

theorem columnWidth_of_vector {a : Input} {x : Vec a.n} (h : WordBound a (wordsV x)) :
    ColumnWidth (payloadBits a) x := fun i =>
  have mem (z : ℤ) (hz : z ∈ wordsQ (x i)) : z ∈ wordsV x :=
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hz⟩
  ⟨h _ (mem _ (by simp [wordsQ])),h _ (mem _ (by simp [wordsQ]))⟩

theorem columnWidth_of_basis (a : Input) (j : Fin a.n) :
    ColumnWidth (payloadBits a) (column a.B a.valid j).val := fun i =>
  have source (z : ℤ) (hz : z ∈ wordsQ (a.B i j)) : z ∈ seeded a :=
    List.mem_append_left _ <| List.mem_append_left _ <| List.mem_cons_of_mem _ <|
      List.mem_flatten.mpr ⟨wordsV (a.B i), List.mem_ofFn.mpr ⟨i,rfl⟩,
        List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,hz⟩⟩
  ⟨seeded_bits a (source _ (by simp [wordsQ,column])),seeded_bits a (source _ (by simp [wordsQ,column]))⟩

def findWrites : Finset ℕ := Finset.Ico 126 137 ∪ {256}

private def FindState (a : Input) (b goal : ℕ) (m : Memory) (i : ℕ) (u : Memory) : Prop :=
  SameOutside findWrites m u ∧
  u 126 = (↑(b+2*i) : ℤ) ∧ u 127 = i ∧
  u 128 = (if goal < i then (goal : ℤ) else 0) ∧ u 129 = (↑(a.n-i) : ℤ)

private theorem chooseColumn_path {p : Prices} {a : Input} {m : Memory}
    {i goal : ℕ} {x y : Vec a.n} (matchCol : x = y ↔ i = goal)
    (pos : 0 < m 130 ↔ x ≠ y) (word : bits (m 130) ≤ ((p.window a).env 0).width)
    (lo : 257 < (p.window a).hi) (iw : i ≤ (p.window a).hi)
    (zero : m 5 = 0) (ci : m 127 = i) (saved : m 128 = (if goal < i then (goal : ℤ) else 0)) :
    Path (p.window a) ({128,256}:Finset ℕ) (.ifPos 130 .skip (.atom (.add 128 127 5))) m 4
      (fun u => u 128 = if goal < i+1 then (goal : ℤ) else 0) := by
  have ctrl : ctl < (p.window a).hi := by change 256 < _; omega
  by_cases hit : i = goal
  · have safe : safeOp (p.window a) m ((Named.Op.add (128 : Fin 256) 127 5).lower bank 0) := by
      collect_eval [ci,zero,(Nat.zero_le _ : bits (0 : ℤ) ≤ ((p.window a).env 0).width)]
    have step : Steps (p.window a) (.atom (.add 128 127 5)) m (m.update 128 i) 1 := by
      simpa [Named.Op.lower,regAddr,Op.eval,ci,zero] using
        Steps.atom (Named.Op.add (128 : Fin 256) 127 5) (by intro d h; cases h) safe
    exact ⟨_,4,Steps.ifFalse (r := 130) (fun h => (pos.mp h) (matchCol.mpr hit)) ctrl word step,le_rfl,
      ((SameOutside.refl ({128,256}:Finset ℕ) m).update (by decide) _).update (by decide) _,
      by simp [control_eq,← hit]⟩
  · exact ⟨m,1,Steps.ifTrue (r := 130) (pos.mpr fun h => hit (matchCol.mp h)) ctrl word (Steps.skip _ _),
      by decide,SameOutside.refl _ _,by simpa only [show goal < i+1 ↔ goal < i by omega] using saved⟩

private theorem advanceColumn {p : Prices} {a : Input} {m : Memory} {b i : ℕ}
    (hi : b+2*a.n ≤ (p.window a).hi) (lo : 257 < b) (lt : i < a.n)
    (one : m 4 = 1) (two : m 6 = 2)
    (ptr : m 126 = (↑(b+2*i) : ℤ)) (idx : m 127 = i) (count : m 129 = (↑(a.n-i) : ℤ)) :
    Path (p.window a) ({126,127,129}:Finset ℕ)
      (block [.add 126 126 6, .add 127 127 4, .sub 129 129 4]) m 3
      (fun u => u 126 = (↑(b+2*(i+1)) : ℤ) ∧ u 127 = (↑(i+1) : ℤ) ∧
        u 129 = (↑(a.n-(i+1)) : ℤ)) := by
  apply Path.block (paid := by decide)
  · collect_eval [ptr,idx,count,one,two]
  · collect_eval [ptr,idx,count,one,two]
  · collect_eval [ptr,idx,count,one,two,(by omega),(by omega)]

private theorem findItem_path {p : Prices} {a : Input} {m u : Memory} {b c i : ℕ}
    (col : Fin a.n) (hit : seedVec a = (column a.B a.valid col).val)
    (unique : ∀ j : Fin a.n, seedVec a = (column a.B a.valid j).val → j = col)
    (state : FindState a b col.val m i u) (lt : i < a.n)
    (lo : 257 < b ∧ 257 < c)
    (hi : b+2*a.n+a.n*(2*a.n) ≤ (p.window a).hi ∧ c+2*a.n ≤ (p.window a).hi)
    (one : m 4 = 1) (two : m 6 = 2) (zero : m 5 = 0) (stride : m 114 = (2*a.n : ℕ))
    (dim : m 112 = a.n) (src : m 116 = c)
    (readB : ∀ j : Fin a.n, ColumnWords m (b+2*j.val) (2*a.n) (column a.B a.valid j).val)
    (readV : ColumnWords m c 2 (seedVec a)) :
    Path (p.window a) findWrites compareColumn u (18*a.n+14)
      (FindState a b col.val m (i+1)) := by
  let j : Fin a.n := ⟨i,lt⟩
  obtain ⟨same,ptr,idx,saved,count⟩ := state
  have keep (r : ℕ) (h : r < 126) : u r = m r := same _ (by simp [findWrites]; omega)
  have words (base step : ℕ) (h : 257 < base) (v : Vec a.n) (read : ColumnWords m base step v) :
      ColumnWords u base step v := fun q => by
    rw [same _ (by simp [findWrites]; omega),same _ (by simp [findWrites]; omega)]; exact read q
  obtain ⟨t,k,scan,hk,ft,flag,word⟩ := compareColumn_loop (p := p)
    ⟨by omega,lo.2⟩ ⟨by omega,hi.2⟩ ((keep 4 (by decide)).trans one)
    ((keep 6 (by decide)).trans two) ((keep 5 (by decide)).trans zero)
    ((keep 114 (by decide)).trans stride) ((keep 112 (by decide)).trans dim) ptr
    ((keep 116 (by decide)).trans src) (words _ _ (by omega) _ (readB j)) (words _ _ lo.2 _ readV)
    (columnWidth_of_basis a j) (columnWidth_of_vector (fun _ h => seeded_bits a (List.mem_append_right _ h)))
  have eq : (column a.B a.valid j).val = seedVec a ↔ i = col.val :=
    ⟨fun h => congrArg Fin.val (unique j h.symm), fun e => (Fin.ext e : j = col) ▸ hit.symm⟩
  obtain ⟨v,l,pick,hl,fv,val⟩ := chooseColumn_path eq flag word (by omega : 257 < (p.window a).hi)
    (by omega) ((ft 5 (by decide)).trans ((keep 5 (by decide)).trans zero))
    ((ft 127 (by decide)).trans idx) ((ft 128 (by decide)).trans saved)
  have hold (r : ℕ) (h : r ∉ ({128,256}:Finset ℕ)) (h' : r ∉ compareWrites) : v r = u r := (fv r h).trans (ft r h')
  obtain ⟨z,f,step,hf,fz,out⟩ := advanceColumn (p := p) (a := a) (by omega) lo.1 lt
    ((hold 4 (by decide) (by decide)).trans ((keep 4 (by decide)).trans one))
    ((hold 6 (by decide) (by decide)).trans ((keep 6 (by decide)).trans two))
    ((hold 126 (by decide) (by decide)).trans ptr)
    ((hold 127 (by decide) (by decide)).trans idx)
    ((hold 129 (by decide) (by decide)).trans count)
  have frame := (ft.mono (by decide : compareWrites ⊆ findWrites)).trans ((fv.mono (by decide)).trans (fz.mono (by decide)))
  exact ⟨z,k+(l+f),scan.seq (pick.seq step),by omega,frame,same.trans frame,out.1,out.2.1,
    (fz 128 (by decide)).trans val,out.2.2⟩

theorem findSeedColumn_path {p : Prices} {a : Input} {m : Memory} {b c : ℕ}
    (lo : 257 < b ∧ 257 < c)
    (hi : b+2*a.n+a.n*(2*a.n) ≤ (p.window a).hi ∧ c+2*a.n ≤ (p.window a).hi)
    (one : m 4 = 1) (two : m 6 = 2) (zero : m 5 = 0) (stride : m 114 = (2*a.n : ℕ))
    (dim : m 112 = a.n) (src : m 116 = c) (mat : m 115 = b)
    (readB : ∀ j : Fin a.n, ColumnWords m (b+2*j.val) (2*a.n) (column a.B a.valid j).val)
    (readV : ColumnWords m c 2 (seedVec a)) :
    Path (p.window a) findWrites findSeedColumn m (a.n*(18*a.n+17)+7)
      (fun u => ∃ j : Fin a.n, seedVec a = (column a.B a.valid j).val ∧ u 128 = j.val) := by
  obtain ⟨col,hit,unique⟩ := initial_unique_column a
  have cn := col.isLt; obtain ⟨bl,cl⟩ := lo; obtain ⟨bh,ch⟩ := hi
  have ctrl : ctl < (p.window a).hi := by change 256 < _; omega
  have safe : safeBlock (p.window a) findColumnStart m := by
    collect_eval [findColumnStart,zero,mat,dim,(Nat.zero_le _ : bits (0 : ℤ) ≤ ((p.window a).env 0).width)]
  have wr : writesIn findWrites findColumnStart m := by collect_eval [findColumnStart,findWrites]
  let t := evalBlock findColumnStart m
  have initial : FindState a b col.val m 0 t := by
    refine ⟨evalBlock_frame wr,?_⟩; collect_eval [findColumnStart,t,zero,mat,dim]
  have transfer (i : ℕ) (_ : i ≤ a.n) (u : Memory) (h : FindState a b col.val m i u) :
      FindState a b col.val m i (u.update ctl 1) := by
    obtain ⟨f,d,c,b,g⟩ := h
    exact ⟨f.update (by decide) _,by simpa [control_eq] using d,by simpa [control_eq] using c,
      by simpa [control_eq] using b,by simpa [control_eq] using g⟩
  obtain ⟨u,k,loop,paid,_,out⟩ := Candidate.IntegerPreimage.counted (r := 129)
    ctrl (by decide : ctl ∈ findWrites) (show a.n ≤ (p.window a).hi by omega)
    (FindState a b col.val m) (fun _ _ _ h => h.2.2.2.2) transfer
    (fun _ lt _ st => findItem_path col hit unique st lt ⟨bl,cl⟩ ⟨bh,ch⟩ one two zero stride dim src readB readV)
    0 (Nat.zero_le _) t initial
  simp only [Nat.sub_zero,show 18*a.n+14+3 = 18*a.n+17 by omega] at paid
  exact ⟨u,4+k,(Steps.block _ safe).seq loop,by omega,out.1,col,hit,
    by simpa only [ite_eq_left cn] using out.2.2.2.1⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
