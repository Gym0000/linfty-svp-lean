import LinftySVP.Layered.Impl.Terminal.RadixCount

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
open Algorithm Structured Kit Termination Search.Terminal

def readRecord : Ops := [.load 155 152,.add 152 152 Machine.one,.load 159 152,.add 152 152 Machine.one,
  .ediv 156 155 151,.emod 156 156 Machine.two]
def writeRecord (r : Fin 256) : Ops := [.store r 155,.add r r Machine.one,.store r 159,.add r r Machine.one]
def scatterBody := Machine.seqs [block readRecord,.ifPos 156 (block (writeRecord 158)) (block (writeRecord 157))]
def readRegs : Finset ℕ := {152,155,156,159}
def scatterRegs : Finset ℕ := readRegs ∪ {157,158,ctl}

private theorem read {p : ℕ} {D : ℤ} {x : Radix.Record} {m : Memory} (src : m 152=p)
    (div : m 151=D) (one : m 241=1) (two : m 242=2) (key : m p=x.key) (id : m (p+1)=x.id) (low : 257 < p) :
    let u := evalBlock readRecord m
    RawPath (block readRecord) m u 6 ∧ SameOutside readRegs m u ∧ u 152=((p+2 : ℕ) : ℤ) ∧
      u 155=x.key ∧ u 159=x.id ∧ u 156=Radix.digit D x := by
  refine ⟨raw_block _ _ (by decide),block_frame _ _ (by decide),?_⟩
  simp (disch := omega) [readRecord,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,src,one,two,div,
    key,id,Radix.digit,show ((p : ℤ)+1).toNat=p+1 by omega,show p+1≠152 by omega,show p+1≠155 by omega]
  omega

private theorem write (r : Fin 256) (p : ℕ) (x : Radix.Record) (m : Memory) (choice : r=157 ∨ r=158)
    (src : m r.val=p) (key : m 155=x.key) (id : m 159=x.id) (one : m 241=1) (low : 257 < p) :
    let u := evalBlock (writeRecord r) m
    RawPath (block (writeRecord r)) m u 4 ∧ SameOutside {r.val,p,p+1} m u ∧
      u p=x.key ∧ u (p+1)=x.id ∧ u r.val=((p+2 : ℕ) : ℤ) := by
  have far (i : ℕ) (hi : i≤256) : i ≠ p := by omega
  have far' (i : ℕ) (hi : i≤256) : i ≠ p+1 := by omega
  have pf (i : ℕ) (hi : i≤256) : p ≠ i := by omega
  have pf' (i : ℕ) (hi : i≤256) : p+1 ≠ i := by omega
  rcases choice with rfl|rfl
  all_goals first | change m 157=(p : ℤ) at src | change m 158=(p : ℤ) at src
  all_goals refine ⟨raw_block _ _ (by decide),evalBlock_frame ?_,?_⟩
  all_goals simp (disch := omega) [writeRecord,evalBlock,writesIn,Named.Op.lower,bank,Op.eval,Op.writeAddress,Finsupp.update_apply,
    src,key,id,one,(by omega),far,far',pf,pf'] <;> omega

def target (D : ℤ) (x : Radix.Record) (z o : ℕ) := if Radix.digit D x=0 then z else o
def nextZero (D : ℤ) (x : Radix.Record) (z : ℕ) := if Radix.digit D x=0 then z+2 else z
def nextOne (D : ℤ) (x : Radix.Record) (o : ℕ) := if Radix.digit D x=0 then o else o+2

theorem scatter_one {p z o : ℕ} {D : ℤ} {m : Memory} (x : Radix.Record) (src : m 152=p) (left : m 157=z)
    (right : m 158=o) (div : m 151=D) (one : m 241=1) (two : m 242=2)
    (key : m p=x.key) (id : m (p+1)=x.id) (lo : 257 < p) (zl : 257 < z) (ol : 257 < o) :
    let dest := target D x z o
    ∃ u k, RawPath scatterBody m u k ∧ k ≤ 13 ∧ SameOutside (scatterRegs ∪ {dest,dest+1}) m u ∧
      u dest=x.key ∧ u (dest+1)=x.id ∧ u 152=((p+2 : ℕ) : ℤ) ∧
      u 157=(nextZero D x z : ℤ) ∧ u 158=(nextOne D x o : ℤ) := by
  intro dst
  obtain ⟨load,f,next,kval,ival,bit⟩ := read src div one two key id lo
  let v := evalBlock readRecord m
  have left' := (f 157 (by decide)).trans left
  have right' := (f 158 (by decide)).trans right
  have one' := (f 241 (by decide)).trans one
  rcases Radix.digit_cases D x with h0|h1
  · obtain ⟨save,g,a,b,n⟩ := write 157 z x v (.inl rfl) left' kval ival one' zl
    change evalBlock (writeRecord 157) v 157=((z+2 : ℕ) : ℤ) at n
    have off : ¬0 < v 156 := by change ¬0 < evalBlock readRecord m 156; rw [bit,h0]; omega
    have arm := RawPath.no (r := (156 : Fin 256)) (a := block (writeRecord 158)) off save
    have stop := load.seq (arm.seq (.skip _))
    have ds : dst=z := by simp [dst,target,h0]
    rw [ds]
    refine ⟨_,_,stop,by decide,((f.union_trans g).mono ?_).update (by simp [scatterRegs]) 1,?_,?_,?_,?_,?_⟩
    · intro i hi; simp [scatterRegs] at hi ⊢; tauto
    all_goals simp [Finsupp.update_apply,show ctl=256 by rfl,show z≠256 by omega,show z+1≠256 by omega,
      a,b,n,nextZero,nextOne,h0,(g 152 (by simp; omega)).trans next,(g 158 (by simp; omega)).trans right']
  · obtain ⟨save,g,a,b,n⟩ := write 158 o x v (.inr rfl) right' kval ival one' ol
    have pos : 0 < v 156 := by change 0 < evalBlock readRecord m 156; rw [bit,h1]; decide
    have ds : dst=o := by simp [dst,target,h1]
    rw [ds]; refine ⟨_,_,load.seq ((RawPath.yes (r := (156 : Fin 256)) pos save).seq (.skip _)),by decide,
      (f.union_trans g).mono ?_,a,b,(g 152 (by simp; omega)).trans next,?_,?_⟩
    · intro i hi; simp [scatterRegs] at hi ⊢; tauto
    · simpa [nextZero,h1] using (g 157 (by simp; omega)).trans left'
    · simpa [nextOne,h1] using n

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
