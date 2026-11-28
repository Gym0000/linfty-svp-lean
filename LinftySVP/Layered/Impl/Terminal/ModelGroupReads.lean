import LinftySVP.Layered.Impl.Terminal.GroupModelRows

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
open Algorithm Structured Model Kit Termination Search.Terminal Moments

theorem member_count (x : ScanPacket) {gr : Gr x} (hg : gr ∈ groupsOf x) :
    (items x gr).length=(leftIds gr).length+(rightIds gr).length := by
  have h := congrArg List.length (ids x hg); simpa using h

structure Reads (x : ScanPacket) (gr : Gr x) (first src : ℕ) (m : Memory) : Prop where
  left : ∀ i : Fin (leftIds gr).length, m (src+2*(first+i.val)+1)=((leftIds gr)[i.val].val : ℤ)
  right : ∀ j : Fin (rightIds gr).length, m (src+2*(first+(leftIds gr).length+j.val)+1)=((x.left.length+(rightIds gr)[j.val].val : ℕ):ℤ)

theorem slice_reads (x : ScanPacket) {d : x.Catalog} {m : Memory} (st : ScanPacket.Backing d m)
    (gr : Gr x) (hg : gr ∈ groupsOf x) (first : ℕ) (tail : List Radix.Record) (eq : d.stream.drop first=items x gr++tail) :
    Reads x gr first d.src m := by
  let ls := leftIds gr
  let rs := rightIds gr
  let group_ := items x gr
  have len : group_.length=ls.length+rs.length := member_count x hg
  have cat := ids x hg
  change group_.map Radix.Record.id=ls.map (fun i => (i.val : ℤ))++rs.map (fun j => ((x.left.length+j.val : ℕ):ℤ)) at cat
  have data := Sort.Pairs.prefix (eq ▸ st.sorted.drop first)
  change Sort.Pairs m (d.src+2*first) group_ at data
  constructor
  · intro i
    have inside : i.val < group_.length := by rw [len]; have : i.val < ls.length := i.isLt; omega
    have a := (data.atIndex ⟨i.val,inside⟩).2
    have e := congrArg (fun ws : List ℤ => ws[i.val]?) cat
    rw [List.getElem?_append_left (by simpa only [List.length_map] using i.isLt)] at e
    have il : i.val < ls.length := i.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_eq_getElem il,Option.map_some,Option.some.injEq] at e
    change m ((d.src+2*first)+2*i.val+1)=group_[i.val].id at a
    rw [show d.src+2*(first+i.val)+1=d.src+2*first+2*i.val+1 by omega,a]; exact e
  · intro j
    have inside : ls.length+j.val < group_.length := by rw [len]; have : j.val < rs.length := j.isLt; omega
    have get := (data.atIndex ⟨ls.length+j.val,inside⟩).2.trans (Directory.right_at group_ ls rs cat len j)
    change m (d.src+2*(first+ls.length+j.val)+1)=_
    rw [show d.src+2*(first+ls.length+j.val)+1=(d.src+2*first)+2*(ls.length+j.val)+1 by omega]; exact get

theorem represented (x : ScanPacket) {d : x.Catalog} {m : Memory} (st : ScanPacket.Backing d m)
    (truth : ∀ i, (d.masks i).val=Occurrences.mask x i) (gr : Gr x) (hg : gr ∈ groupsOf x) (first : ℕ)
    (read : Reads x gr first d.src m) (g : ScanPacket.View x) (a : ScanPacket.Attached d g) (h : g.Inputs m)
    (desc : GroupCount.Group x.s first (items x gr).length (leftIds gr).length m)
    (mode : g.light=decide (gr.members.length ≤ threshold x.a.n)) : Represents x g gr := by
  have amount := member_count x hg
  have match_ (stale saved : ℕ) (i : ℕ) (v : m (x.s+i)=(stale : ℤ)) (v' : m (x.s+i)=(saved : ℤ)) : stale=saved :=
    Int.ofNat_inj.mp (v.symm.trans v')
  have start : g.first=first := match_ _ _ 21 (a.spill ▸ h.start) desc.start
  have srow := h.slots (22,g.first+g.lefts.length) (by simp [Heavy.Builder.Page.bindings])
  have erow := h.slots (23,g.first+g.lefts.length+g.rights.length) (by simp [Heavy.Builder.Page.bindings])
  have leftSize := match_ _ _ 22 (a.spill ▸ srow) desc.leftEnd
  have endSize := match_ _ _ 23 (a.spill ▸ erow) desc.exit_
  have l : g.lefts.length=(leftIds gr).length := by omega
  have r : g.rights.length=(rightIds gr).length := by omega
  have leftCount := g.leftCount
  have target : g.storage.masks=x.areas.masks := match_ _ _ 15
    (a.spill ▸ h.slots (15,g.storage.masks) (by simp [Heavy.Builder.Page.bindings])) (st.slots (15,x.areas.masks) (by simp [ScanPacket.Catalog.fields]))
  refine ⟨List.ext_getElem l ?_,List.ext_getElem r ?_,mode,?_,?_⟩
  · intro k ka kb; apply Fin.ext; apply Int.ofNat_inj.mp
    have get := h.ids ⟨k,ka⟩
    rw [a.records,start] at get; exact get.symm.trans (read.left ⟨k,kb⟩)
  · intro k ka kb; apply Fin.ext
    have hi := h.right.ids ⟨k,ka⟩
    change m (g.storage.records+(g.first+g.lefts.length+k)*2+1)=((g.storage.leftSize+g.rights[k].val : ℕ):ℤ) at hi
    have address : (g.first+g.lefts.length+k)*2=2*(first+(leftIds gr).length+k) := by omega
    rw [a.records,address,leftCount] at hi
    have num := Int.ofNat_inj.mp (hi.symm.trans (read.right ⟨k,kb⟩)); exact Nat.add_left_cancel num
  · intro i
    let index : Fin x.total := ⟨i.val,i.isLt.trans_le (Nat.le_add_right ..)⟩
    have num := h.masks i
    rw [target] at num
    have eq := Int.ofNat_inj.mp (num.symm.trans (st.masks index))
    rw [eq,truth]; change Masks.encode (category (inside x.grid.ell) (Occurrences.value x index))=_
    exact congrArg (fun v => Masks.encode (category (inside x.grid.ell) v)) (Occurrences.left_value x i)
  · intro j
    let index : Fin x.total := ⟨x.left.length+j.val,Nat.add_lt_add_left j.isLt _⟩
    have num := h.right.masks j
    change m (g.storage.masks+(g.storage.leftSize+j.val))=((g.rightMask j).val : ℤ) at num
    rw [target,leftCount] at num
    have eq := Int.ofNat_inj.mp (num.symm.trans (st.masks index))
    rw [eq,truth]; change Masks.encode (category (inside x.grid.ell) (Occurrences.value x index))=_
    exact congrArg (fun v => Masks.encode (category (inside x.grid.ell) v)) (Occurrences.right_value x j)

end LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
