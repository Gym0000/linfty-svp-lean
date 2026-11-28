import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKey

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def refs {m d} (B : Mat m d) (a : ℕ) (L : List (Coeff d)) : List Sort.Key := L.mapIdx fun i z => (C5.score B 0 z,(a+i*d : ℕ))
def cost {m d} (B : Mat m d) (xs : List (Coeff d)) := ((widths B xs).map arithmeticFee).sum
def peakWidth {m d} (B : Mat m d) (xs : List (Coeff d)) := (widths B xs).foldr max 0
def keyBits {m d} (B : Mat m d) (xs : List (Coeff d)) := maxBits (xs.map (keyed B))
@[simp] theorem refs_length {m d} (B : Mat m d) (a : ℕ) (xs : List (Coeff d)) : (refs B a xs).length=xs.length := by simp [refs]
theorem refs_append {m d} (B : Mat m d) (a : ℕ) (xs : List (Coeff d)) (z : Coeff d) :
    refs B a (xs++[z])=refs B a xs++[(C5.score B 0 z,((a+xs.length*d : ℕ) : ℤ))] := by simp [refs,List.mapIdx_append]
theorem cost_append {m d} (B : Mat m d) (xs : List (Coeff d)) (z : Coeff d) : cost B (xs++[z])=cost B xs+arithmeticFee (width B+zwidth z) := by simp [cost,widths]
private theorem fold_max (ls : List ℕ) (x : ℕ) : ls.foldr max x=max (ls.foldr max 0) x := by
  induction ls with
  | nil => simp
  | cons a xs ih => simp [ih,max_assoc]
theorem peak_append {m d} (B : Mat m d) (xs : List (Coeff d)) (z : Coeff d) : peakWidth B (xs++[z])=max (peakWidth B xs) (width B+zwidth z) := by
  simp only [peakWidth,widths,List.map_append,List.map_cons,List.map_nil,List.foldr_append,List.foldr_cons,List.foldr_nil,Nat.max_zero]
  apply fold_max
theorem bits_append {m d} (B : Mat m d) (xs : List (Coeff d)) (z : Coeff d) :
    keyBits B (xs++[z])=max (keyBits B xs) (numBits (C5.score B 0 z)) := by simp [keyBits,maxBits,keyed,numBits,List.foldl_append]

structure Prefix {m d} (B : Mat m d) (a kp ops pk : ℕ) (xs : List (Coeff d)) (v : Memory) : Prop where
  words : Packed v a xs
  records : Sort.Buffer v kp (refs B a xs)
  cursor : v 227=(xs.length : ℤ)
  bits : v bitsMax.val=(keyBits B xs : ℤ)
  paid : Ledger v (ops+cost B xs) (max pk (peakWidth B xs))

theorem Prefix.keepBank {m d B a kp ops pk xs v u D} (h : @Prefix m d B a kp ops pk xs v) (fr : SameOutside D v u)
    (ah : 257<a) (kh : 257<kp) (bank : D⊆Face.bankArea) (cursor : 227∉D) (w : 207∉D) (c : 216∉D) (k : 217∉D) :
    Prefix B a kp ops pk xs u := by
  have high (i : ℕ) (good : 257 < i) : i∉D := fun x => by have := (Finset.mem_Ico.mp (bank x)).2; omega
  exact ⟨h.words.keep fr (fun i hi => high i (ah.trans_le (Finset.mem_Ico.mp hi).1)),
    h.records.keep fr (fun i hi => high i (kh.trans_le (Finset.mem_Ico.mp hi).1)),(fr _ cursor).trans h.cursor,(fr _ w).trans h.bits,h.paid.keep fr c k⟩

theorem Prefix.push {m d B a kp ops pk xs v u} (h : @Prefix m d B a kp ops pk xs v) (z : Coeff d)
    (ah : 257<a) (room : a+(xs.length+1)*d≤kp)
    (f : SameOutside (keyWrites (a+xs.length*d) d (Sort.atRecord kp xs.length)) v u)
    (data : CoeffAt u (a+xs.length*d) z) (k : Sort.Record u (Sort.atRecord kp xs.length) (C5.score B 0 z,(a+xs.length*d : ℕ)))
    (paid : Ledger u (ops+cost B xs+arithmeticFee (width B+zwidth z)) (max (max pk (peakWidth B xs)) (width B+zwidth z)))
    (next : u 227=((xs.length+1 : ℕ) : ℤ)) (bits : u 207=(max (keyBits B xs) (numBits (C5.score B 0 z)) : ℕ)) :
    Prefix B a kp ops pk (xs++[z]) u := by
  rw [Nat.add_mul,Nat.one_mul] at room
  have low (i : ℕ) (hi : 257 < i) : i∉keyRegs := fun hit => by have := (Finset.mem_Ico.mp ((show keyRegs⊆Face.bankArea by decide) hit)).2; omega
  have p := h.words.keep f (by
    intro i hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit
    exact Finset.notMem_union.mpr ⟨low i (by omega),Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp x).1; omega,
      fun x => by have u := (Finset.mem_Ico.mp x).1; dsimp [Sort.atRecord] at u; omega⟩⟩)
  have buf := h.records.keep f (by
    intro i hit; obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hit; rw [refs_length] at up
    exact Finset.notMem_union.mpr ⟨low i (by omega),Finset.notMem_union.mpr ⟨fun x => by have := (Finset.mem_Ico.mp x).2; omega,
      fun x => by have u := (Finset.mem_Ico.mp x).1; dsimp [Sort.atRecord] at u; omega⟩⟩)
  refine ⟨p.snoc data,?_,by simpa using next,by simpa [bitsMax,bits_append] using bits,by simpa [cost_append,peak_append,Nat.add_assoc,max_assoc] using paid⟩
  rw [refs_append]; apply buf.append
  rw [refs_length]
  apply Sort.Buffer.cons k
  exact fun j => Fin.elim0 j

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
