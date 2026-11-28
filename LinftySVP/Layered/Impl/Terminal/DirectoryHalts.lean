import LinftySVP.Layered.Impl.Terminal.DirectoryRecords
import LinftySVP.Layered.Impl.Terminal.RadixDirectory

/-! Uniform termination of the entire installed makeDirectory, with its
physically initialized records, stable order and masks indexed by original ID. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit Termination Search.Terminal
open private Termination.combine Termination.enlarge from LinftySVP.Layered.Impl.Terminal.RawPath

def compact {T p : ℕ} (key : Fin T → Fin p) :=
  List.ofFn fun i : Fin T => (⟨(key i).val,i.val,0⟩ : Radix.Record)

private theorem pairs_ofFn {m : Memory} (t : ℕ) (f : Fin t → Radix.Record) (src : ℕ)
    (read : ∀ i : Fin t, m (src+2*i.val)=(f i).key ∧ m (src+2*i.val+1)=(f i).id) :
    Sort.Pairs m src (List.ofFn f) := by
  induction t generalizing src with
  | zero => trivial
  | succ n ih =>
    rw [List.ofFn_succ]
    refine ⟨by simpa using (read 0).1,by simpa using (read 0).2,ih (fun i => f i.succ) (src+2) ?_⟩
    intro i
    simpa [Fin.val_succ,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using read i.succ

private theorem readback {p n src mask T : ℕ} {m : Memory} (init : Initialized p n src mask T m) :
    ∃ (keys : Fin T → Fin p) (bits : Fin T → Fin (2^n)), Sort.Pairs m src (compact keys) ∧
      ∀ i : Fin T, m (mask+i.val)=((bits i).val : ℤ) := by
  choose k b hk hb key id val using fun i : Fin T => init i.val i.isLt
  refine ⟨fun i => ⟨k i,hk i⟩,fun i => ⟨b i,hb i⟩,pairs_ofFn _ _ _ (fun i => ⟨key i,id i⟩),val⟩

def sorted (s a b mask n T p : ℕ) (m : Memory) : Prop :=
  ∃ (keys : Fin T → Fin p) (binary : Fin T → Fin (2^n)) (src dst : ℕ),
    Sort.Sides a b src dst ∧ m (s+14)=(src : ℤ) ∧ m (s+31)=(dst : ℤ) ∧
      Sort.Pairs m src (Radix.rounds p.size (compact keys)) ∧ ∀ i : Fin T, m (mask+i.val)=((binary i).val : ℤ)

def directoryWrites (s n l r : ℕ) :=
  let a := Layout.areas s n l r
  labelWrites s a.matrices n ∪ (recordWrites a.records a.masks (l+r) ∪ Sort.changed s a.records a.sortTemp (l+r))

def directoryFuel (a : Input) (T : ℕ) := inputFuel a+labelFuel a.n T+Sort.fuel T (primeBits a)

theorem make_directory {a : Input} {w : Window} {r : Reduction} {d : GridData a.n} {z xs ys b m}
    (pg : Page a w d z xs ys b m) (dom : (Request.terminal (a := a) d z xs ys b).domain r)
    (size : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (width : bits (d.gamma.p : ℤ) ≤ (w.env 0).width) :
    let s := Frame.spill (.terminal (a := a) d z xs ys b) w
    let A := Layout.areas s a.n xs.length ys.length
    Bootstrap.Restored s m →
    ∃ (u : Memory) (k : ℕ) (env : Window), Steps env Machine.makeDirectory m u k ∧
      k ≤ directoryFuel a (xs.length+ys.length) ∧ SameOutside (directoryWrites s a.n xs.length ys.length) m u ∧
      sorted s A.records A.sortTemp A.masks a.n (xs.length+ys.length) d.gamma.p u := by
  intro s A R
  let T := xs.length+ys.length
  have high := w.above
  have low : 257<s := by dsimp [s,Frame.spill]; omega
  obtain ⟨gap,tmp,mask,mat⟩ := buffer_bounds s a.n xs.length ys.length
  change s+44 ≤ A.records at gap
  change A.records+2*T=A.sortTemp at tmp
  change A.sortTemp+2*T=A.masks at mask
  obtain ⟨j,v,k₁,prep,b₁,f,_⟩ := prepare_path pg dom size width R
  obtain ⟨ready,zero,other⟩ := label_inputs pg R f
  change LabelInput s a.n d.gamma.p A.records A.masks T v at ready
  obtain ⟨hp,_,_⟩ := Label.terminal_pivot dom.1
  obtain ⟨x,k₂,labels,b₂,g,data⟩ := label_records_path ready low gap (by omega) (by omega)
  obtain ⟨atX,zero',aux⟩ := record_preserved ready low gap (by omega) g
  obtain ⟨keys,binary,pairs,cats⟩ := readback data
  have len : (compact keys).length=T := List.length_ofFn
  have sep : Sort.Separate A.records A.sortTemp (compact keys).length := Or.inl (len.symm ▸ tmp.le)
  obtain ⟨u,k₃,src,dst,sort,b₃,h,side,front,back,content⟩ := Sort.sort_records (compact keys) low gap
    (by omega) sep pairs atX.spill atX.source (aux.trans other) (len.symm ▸ atX.count) atX.modulus (zero'.trans zero) atX.one atX.two
  have tail := labels.seq (sort.seq (.skip u))
  obtain ⟨env,checked⟩ := tail.realize
  obtain ⟨hi,hi',wd,wd'⟩ := Termination.combine w env
  have full := (Termination.enlarge prep hi wd).seq (Termination.enlarge checked hi' wd')
  have fee := prep_fuel_input dom.1
  have bits := modulus_size dom.1
  have lower := Nat.mul_le_mul_left (29*T+22) bits
  rw [len] at b₃ h
  refine ⟨u,_,_,full,?_,f.union_trans (g.union_trans h),keys,binary,src,dst,side,front,back,content,?_⟩
  · unfold directoryFuel Sort.fuel at *; dsimp only [T] at *; omega
  · intro i
    have regBound : Sort.headerRegs ∪ Sort.roundRegs ⊆ Finset.range 257 := by decide
    have large : 256 < A.masks+i.val := by omega
    have nr : A.masks+i.val ∉ Sort.headerRegs ∪ Sort.roundRegs := fun hit => by
      have := Finset.mem_range.mp (regBound hit); omega
    exact (h _ (by
      simp only [Sort.changed,Sort.buffers,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,not_or] at nr ⊢
      exact ⟨⟨nr.1,nr.2,by omega,by omega⟩,by omega,by omega,by omega⟩)).trans (cats i)

end LinftySVP.Layered.Main.Impl.Terminal.Directory
