import LinftySVP.Layered.Impl.ReduceBasis.MVPacked
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def appendText := seqs [block [.add 151 150 one,.mul 195 length rank,.add 195 output 195],
  copyZ 195 151,op (inc length)]
def appendRegs : Finset ℕ := vecTemps ∪ {151,195,199}

theorem append_path_parts {d} (p out : ℕ) (z : Coeff d) (L : List (Coeff d)) (v : Memory)
    (high : 257<p) (sep : p+1+d≤out) (src : CoeffAt v (p+1) z) (prefixData : Packed v out L)
    (ptr : v 150=(p : ℤ)) (dest : v output.val=(out : ℤ)) (size : v length.val=(L.length : ℤ))
    (r : v rank.val=(d : ℤ)) (lit : Literals v) :
    ∃ a b u,
      Physical (block [.add 151 150 one,.mul 195 length rank,.add 195 output 195]) v a ∧
      Physical (copyZ 195 151) a b ∧ Physical (op (inc length)) b u ∧
      a 195=((out+L.length*d : ℕ) : ℤ) ∧ a 151=((p+1 : ℕ) : ℤ) ∧
      a rank.val=(d : ℤ) ∧ Literals a ∧
      SameOutside (appendRegs ∪ words (out+L.length*d) d) v u ∧
      u length.val=((L.length+1 : ℕ) : ℤ) ∧ Packed u out (L++[z]) := by
  let k := out+L.length*d
  let os : Ops := [.add 151 150 one,.mul 195 length rank,.add 195 output 195]
  let a := evalBlock os v
  have st := Physical.blockRun os v (by simp [os,Named.Op.lower])
  have va := evalBlock_frame (ops := os) (m := v) (d := ({151,195} : Finset ℕ)) (by
    simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have n : v 199=(L.length : ℤ) := size
  have o : v 198=(out : ℤ) := dest
  have dim : v 161=(d : ℤ) := r
  have old : a 151=((p+1 : ℕ) : ℤ) := by
    simp [a,os,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,lit.2.1]
  have arr : a 195=(k : ℤ) := by
    simp [a,os,k,length,rank,output,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,n,o,dim]
  have hi : 257<k := by dsimp [k]; omega
  have rankA := (va _ (by decide : rank.val∉({151,195} : Finset ℕ))).trans r
  have litA := local_literals (va.mono (by decide : ({151,195} : Finset ℕ)⊆locals 196)) lit
  obtain ⟨b,write,ab,zb⟩ := copyZ_path 195 151 k (p+1) z a hi (by decide) (by decide)
    arr old rankA litA (src.bank va (by decide)) (ReadableDuring.left (by dsimp [k]; omega))
  have lv := (outside_cursor hi ab length (by decide)).trans ((va _ (by decide)).trans size)
  change b 199=(L.length : ℤ) at lv
  let u := b.update 199 ((L.length+1 : ℕ) : ℤ)
  have oneB := (vector_literals hi ab litA).2.1
  have tick : Physical (op (inc length)) b u := by
    simpa [u,op,inc,length,one,Named.Op.lower,bank,Op.eval,lv,oneB] using Physical.instruction (inc length) b (by simp [inc,Named.Op.lower])
  have bu : SameOutside {199} b u := (SameOutside.refl _ _).update (by decide : 199∈({199} : Finset ℕ)) _
  let D := appendRegs ∪ words k d
  have vu : SameOutside D v u := ((va.mono ((show ({151,195} : Finset ℕ)⊆appendRegs by decide).trans Finset.subset_union_left)).trans
    (ab.mono (Finset.union_subset_union (by decide : vecTemps⊆appendRegs) (by rfl)))).trans
    (bu.mono ((show ({199} : Finset ℕ)⊆appendRegs by decide).trans Finset.subset_union_left))
  have prev : Packed u out L := prefixData.keep vu (by
    intro j hj
    have lo := (Finset.mem_Ico.mp hj).1
    have stop := (Finset.mem_Ico.mp hj).2
    have no : j∉appendRegs := fun h => by have hit := (show appendRegs⊆Face.bankArea by decide) h; simp [Face.bankArea] at hit; omega
    exact Finset.notMem_union.mpr ⟨no,fun h => by have low := (Finset.mem_Ico.mp h).1; dsimp [k] at low; omega⟩)
  exact ⟨a,b,u,st,write,tick,arr,old,rankA,litA,vu,by simp [u,length],prev.snoc (zb.bank bu (by decide))⟩

theorem append_path {d} (p out : ℕ) (z : Coeff d) (L : List (Coeff d)) (v : Memory)
    (high : 257<p) (sep : p+1+d≤out) (src : CoeffAt v (p+1) z) (prefixData : Packed v out L)
    (ptr : v 150=(p : ℤ)) (dest : v output.val=(out : ℤ)) (size : v length.val=(L.length : ℤ))
    (r : v rank.val=(d : ℤ)) (lit : Literals v) :
    ∃ u, Physical appendText v u ∧ SameOutside (appendRegs ∪ words (out+L.length*d) d) v u ∧
      u length.val=((L.length+1 : ℕ) : ℤ) ∧ Packed u out (L++[z]) := by
  obtain ⟨_,_,u,head,write,tick,_,_,_,_,frame,sizeU,pack⟩ :=
    append_path_parts p out z L v high sep src prefixData ptr dest size r lit
  exact ⟨u,head.seq (write.seq (tick.seq (Physical.skip _))),frame,sizeU,pack⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
