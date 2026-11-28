import LinftySVP.Layered.Impl.Terminal.QuotientWord

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Kit Termination Merge

def outputRegs : Finset ℕ := {130,131,138,139}
def outputWrites (out mask : ℕ) := outputRegs ∪ {out,out+1,mask}

theorem publish {w : Window} {m : Memory} (out mask id row stride code : ℕ) (key : ℤ)
    (keyReg : m 113=key) (idReg : m 130=id) (address : m 131=row) (distance : m 129=stride) (codeReg : m 127=code)
    (recPtr : m 138=out) (maskPtr : m 139=mask) (one : m 241=1) (lo : 257 < out) (apart : out+1 < mask)
    (room : mask < w.hi) (ib : id ≤ w.hi) (rb : row ≤ w.hi) (sb : stride ≤ w.hi)
    (kw : bits key ≤ (w.env 0).width) (mw : bits (code : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock publishOps m
    Steps w (block publishOps) m u 8 ∧ SameOutside (outputWrites out mask) m u ∧ u out=key ∧ u (out+1)=(id : ℤ) ∧
      u mask=(code : ℤ) ∧ u 138=((out+2 : ℕ):ℤ) ∧ u 139=((mask+1 : ℕ):ℤ) ∧ u 130=((id+1 : ℕ):ℤ) ∧ u 131=((row+stride : ℕ):ℤ) := by
  let tr : List Signed.Line := [.store 138 113 out key,.add 138 138 241 out 1,.store 138 130 (out+1) id,
    .add 138 138 241 (out+1) 1,.store 139 127 mask code,.add 139 139 241 mask 1,.add 131 131 129 row stride,.add 130 130 241 id 1]
  have word (a : ℕ) (h : a ≤ w.hi) : addressBits a ≤ (w.env 0).width := Rank.address_word w h
  have on : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have out_ := word out (by omega); have next_ := word (out+1) (by omega)
  have loc := word mask room.le; have rank := word id ib; have r := word row rb; have s := word stride sb
  have nextWord : bits ((out : ℤ)+1) ≤ (w.env 0).width := by simpa using Rank.address_word w (show out+1 ≤ w.hi by omega)
  change addressBits code ≤ _ at mw
  have ok : Signed.valid w (outputWrites out mask) tr m := by
    simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Layered.Refines.Arithmetic.eval,Finsupp.update_apply,outputWrites,outputRegs,keyReg,idReg,address,distance,codeReg,recPtr,maskPtr,one,
      kw,mw,on,out_,nextWord,loc,rank,r,s] <;> omega
  obtain ⟨safe,fr,eqn⟩ := Signed.trace (by omega) ok
  change safeBlock w publishOps m at safe; change writesIn (outputWrites out mask) publishOps m at fr; change evalBlock publishOps m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩; rw [eqn]
  simp (disch := omega) [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply] <;>
    (repeat' split) <;> omega

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
