import LinftySVP.Layered.Impl.Terminal.RadixPricedDigit

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Kit Termination Merge Search.Terminal
open private Sort.read from LinftySVP.Layered.Impl.Terminal.RadixWrite

private theorem read_pair {w : Window} {p : ℕ} {D : ℤ} {x : Radix.Record} {m : Memory} (src : m 152=p)
    (div : m 151=D) (one : m 241=1) (two : m 242=2) (key : m p=x.key) (id : m (p+1)=x.id) (lo : 257 < p)
    (end_ : p+1 < w.hi) (kw : bits x.key ≤ (w.env 0).width) (iw : bits x.id ≤ (w.env 0).width) (dw : bits D ≤ (w.env 0).width) :
    Steps w (block readRecord) m (evalBlock readRecord m) 6 := by
  let tr : List Signed.Line := [.load 155 152 p x.key,.add 152 152 241 p 1,.load 159 152 (p+1) x.id,
    .add 152 152 241 (p+1) 1,.div 156 155 151 x.key D,.mod 156 156 242 (x.key/D) 2]
  have aw : addressBits p ≤ (w.env 0).width := Rank.address_word w (by omega)
  have nw : bits ((p : ℤ)+1) ≤ (w.env 0).width := by simpa using Rank.address_word w end_.le
  have s₁ : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have s₂ : bits (2 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have q := (Implementation.bits_ediv_le x.key D).trans kw
  have legal : Signed.valid w readRegs tr m := by
    simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,readRegs,src,div,one,two,key,id,kw,iw,dw,aw,nw,s₁,s₂,q] <;> omega
  exact Steps.block _ (Signed.trace (by omega) legal).1

private theorem write_pair {w : Window} {m : Memory} (dst : Fin 256) (p : ℕ) (x : Radix.Record) (r : dst=157 ∨ dst=158)
    (ptr : m dst.val=p) (key : m 155=x.key) (id : m 159=x.id) (one : m 241=1) (lo : 257 < p) (room : p+1 < w.hi)
    (kw : bits x.key ≤ (w.env 0).width) (iw : bits x.id ≤ (w.env 0).width) :
    Steps w (block (writeRecord dst)) m (evalBlock (writeRecord dst) m) 4 := by
  let tr : List Signed.Line := [.store dst 155 p x.key,.add dst dst 241 p 1,.store dst 159 (p+1) x.id,.add dst dst 241 (p+1) 1]
  have aw : addressBits p ≤ (w.env 0).width := Rank.address_word w (by omega)
  have nw : bits ((p : ℤ)+1) ≤ (w.env 0).width := by simpa using Rank.address_word w room.le
  have s₁ : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have legal : Signed.valid w {p,p+1,dst.val} tr m := by
    rcases r with rfl|rfl
    all_goals first | change m 157=(p : ℤ) at ptr | change m 158=(p : ℤ) at ptr
    all_goals simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Layered.Refines.Arithmetic.eval,Finsupp.update_apply,ptr,key,id,one,kw,iw,aw,nw,s₁] <;> omega
  exact Steps.block _ (Signed.trace (by omega) legal).1

theorem scatter_cell {w : Window} {p z o : ℕ} {D : ℤ} {m : Memory} (x : Radix.Record) (src : m 152=p) (left : m 157=z)
    (right : m 158=o) (div : m 151=D) (one : m 241=1) (two : m 242=2)
    (key : m p=x.key) (id : m (p+1)=x.id) (lo : 257 < p) (zl : 257 < z) (ol : 257 < o)
    (room : p+1 < w.hi) (out : target D x z o+2 ≤ w.hi) (kw : bits x.key ≤ (w.env 0).width)
    (iw : bits x.id ≤ (w.env 0).width) (dw : bits D ≤ (w.env 0).width) :
    let dest := target D x z o
    ∃ u k, Steps w scatterBody m u k ∧ k ≤ 13 ∧ SameOutside (scatterRegs ∪ {dest,dest+1}) m u ∧
      u dest=x.key ∧ u (dest+1)=x.id ∧ u 152=((p+2 : ℕ):ℤ) ∧ u 157=(nextZero D x z : ℤ) ∧ u 158=(nextOne D x o : ℤ) := by
  intro dest
  have read := read_pair (w := w) src div one two key id lo room kw iw dw
  obtain ⟨_,f,_,kval,ival,bit⟩ := Sort.read src div one two key id lo
  let t := evalBlock readRecord m
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have possible : ∃ u k, Steps w scatterBody m u k ∧ k ≤ 13 := by
    rcases Radix.digit_cases D x with a|a
    · have fit : z+2 ≤ w.hi := by simpa [target,a] using out
      have wr := write_pair (w := w) 157 z x (.inl rfl) ((f 157 (by decide)).trans left) kval ival
        ((f 241 (by decide)).trans one) zl (by omega) kw iw
      have flag : t 156=0 := bit.trans a
      have pick := Steps.ifFalse (r := (156 : Fin 256)) (a := block (writeRecord 158)) (by change ¬0 < t 156; omega) top
        (show bits (t 156) ≤ _ from flag ▸ Nat.zero_le _) wr
      exact ⟨_,_,read.seq (pick.seq (Steps.skip w _)),by decide⟩
    · have fit : o+2 ≤ w.hi := by simpa [target,a] using out
      have wr := write_pair (w := w) 158 o x (Or.inr rfl) ((f 158 (by decide)).trans right) kval ival
        ((f 241 (by decide)).trans one) ol (by omega) kw iw
      have flag : t 156=1 := bit.trans a
      have pick := Steps.ifTrue (r := (156 : Fin 256)) (b := block (writeRecord 157)) (by change 0 < t 156; omega) top
        (show bits (t 156) ≤ _ from flag ▸ Rank.address_word w (by omega : 1 ≤ w.hi)) wr
      exact ⟨_,_,read.seq (pick.seq (Steps.skip w _)),by decide⟩
  obtain ⟨u,k,run,price⟩ := possible
  obtain ⟨v,j,old,_,rest⟩ := Sort.scatter_one x src left right div one two key id lo zl ol
  obtain ⟨_,physical⟩ := old.realize
  obtain rfl := ReduceBasis.ArrayKernel.uniqueMemory run physical
  exact ⟨u,k,run,price,rest⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
