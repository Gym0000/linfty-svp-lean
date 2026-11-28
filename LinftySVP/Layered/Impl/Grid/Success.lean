import LinftySVP.Layered.Impl.Grid.SuccessBounds
import LinftySVP.Layered.Impl.Grid.Vectors

/-! A complete successful continuation for either mode, starting with the
one-based tag returned by this draw. The stopped memory contains the
canonical wire packet and preserves any disjoint caller frame. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Success
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

structure Entry {a : Input} {mode d} (f : @IntegerForm a.n d) (v : Vectors.Bases) (w : Window) (m : Memory) : Prop where
  packet : PublishPrefix.Header (a := a) w mode d m
  header : Vectors.Header f v m
  one : m 9=1
  zero : m 10=0
  radix : m 6=period d
  scale : m 188=f.scale
  basis : Products.matrixAt m v.basis f.basis
  coeff : Products.matrixAt m v.coeff f.coeff

def cells (v : Vectors.Bases) (n : ℕ) :=
  ({5,7,15}:Finset ℕ) ∪ (Gamma.Digits.writes v.digits n ∪ Vectors.writes v.floors v.sums n)

private theorem small {n i : ℕ} {w : Window} {v : Vectors.Bases} (r : Vectors.Room w n v)
    (low : i ≤ 199) (free : i ∉ ({4,5,6,7,15,48,49,50,51,60,61,62}:Finset ℕ))
    (hi : 90 < i ∨ i < 70) : i ∉ cells v n := by
  obtain ⟨b,c,d,e,f,g⟩ := r
  simp [cells,Gamma.Digits.writes,Vectors.writes,Products.writes,Floor.writes,Floor.regs,
    show ctl=256 from rfl] at free ⊢
  omega

private theorem outside {n p} {w : Window} {v : Vectors.Bases} (r : Vectors.Room w n v)
    (hi : 256 < p) (lo : p < v.digits) : p ∉ cells v n := by
  obtain ⟨b,c,d,e,f,g⟩ := r
  simp [cells,Gamma.Digits.writes,Vectors.writes,Products.writes,Floor.writes,Floor.regs,show ctl=256 from rfl]
  omega

private theorem header_copy {w : Window} {m : Memory} {n p k : ℕ}
    (low : 256<p) (cap : p+n ≤ w.hi) (dim : m 178=n) (tag : m 239=((k+1:ℕ):ℤ))
    (one : m 176=1) (zero : m 175=0) (ptr : m 193=p) (kw : (k+1).size ≤ (w.env 0).width) :
    let u := evalBlock Machine.digitInput m
    Steps w (block Machine.digitInput) m u 3 ∧ SameOutside {5,7,15} m u ∧
      u 5=n ∧ u 7=k ∧ u 15=p := by
  have addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
  have nw : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have pw : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have kW : bits ((k:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact kw
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_,?_,?_⟩
  all_goals simp [Machine.digitInput,Machine.move,safeBlock,safeOp,writesIn,evalBlock,Named.Op.lower,addr,
    Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,dim,tag,one,zero,ptr,
    nw,pw,ow,kW,show bits (0:ℤ)=0 from rfl] <;> omega

private theorem grouping : Link.Equiv (.seq (block Machine.digitInput) (.seq Gamma.Digits.code
    (.seq Vectors.code Machine.publish))) Machine.success := by
  intro pc
  simp only [Machine.success,Machine.sequence,List.foldr_cons,List.foldr_nil,Vectors.code,Link.fragment_seq,
    Link.fragment_skip,Link.size_seq,Link.size_skip,List.append_nil,Nat.add_zero,List.append_assoc,Nat.add_assoc]
  rfl

def fuel {n} (d : GridData n) (B : ℕ) := 3+(8*n+6)+(Vectors.fuel n+Publish.fuel d (SuccessBounds.K n B))

theorem run {a : Input} {mode : Mode} {d : GridData a.n} {w : Window} {m : Memory} (nz : d.gamma.basis.det≠0) (v : Vectors.Bases) (k T : ℕ)
    (rank : k<(period d)^a.n) (tag : m 239=((k+1:ℕ):ℤ))
    (bounds : Bounds.Inputs d T) (room : Vectors.Room w a.n v)
    (alloc : Layout.scratch w a.B mode d ≤ v.basis)
    (space : w.ptr+2+(PublishPrefix.headWords mode d).length+2*a.n ≤ v.digits)
    (width : ∀ z ∈ PublishPrefix.headWords mode d, bits z ≤ (w.env 0).width)
    (input : Entry (a := a) (mode := mode) (Gram.form d a.valid.1 nz) v w m)
    (fit : 2*(2*Bounds.budget a.n T+a.n)+a.n+1 ≤ (w.env 0).width)
    (canonical : (SuccessBounds.K a.n (Bounds.budget a.n T)).size ≤ (w.env 0).width) :
    ∃ u g, Steps w Machine.success m u g ∧ g ≤ fuel d (Bounds.budget a.n T) ∧
      SameOutside (footprint w) m u ∧ PacketData w (resultWords mode d (point d k)) u := by
  let f := Gram.form d a.valid.1 nz
  let b := Bounds.budget a.n T
  let x := residues (n := a.n) (period d) k
  obtain ⟨bs,cs,dx,raw⟩ := SuccessBounds.inputs a.valid.1 nz bounds k
  obtain ⟨ds,_,rk⟩ := Bounds.data_fits a.valid.1 nz bounds
  have rSmall : (period d).size ≤ b := by rw [period_eq f]; exact (Nat.size_le_size (Nat.div_le_self ..)).trans ds
  change 2*(2*b+a.n)+a.n+1 ≤ _ at fit
  have bw : b ≤ (w.env 0).width := by omega
  obtain ⟨hi,bc,cd,df,fs,cap⟩ := room
  have room' : Vectors.Room w a.n v := ⟨hi,bc,cd,df,fs,cap⟩
  obtain ⟨start,fi,dim,sample,dest⟩ := header_copy (by omega : 256<v.digits) (by omega)
    input.header.dim tag input.header.one input.header.zero input.header.digits
    ((Nat.size_le_size (Nat.succ_le_of_lt rank)).trans (rk.trans bw))
  let z := evalBlock Machine.digitInput m
  obtain ⟨t,digits,fd,seen⟩ := Gamma.Digits.run f.radix_pos (by omega : 256<v.digits) (by omega)
    (rSmall.trans bw) ((Nat.size_le_size rank.le).trans (rk.trans bw)) dim ((fi 6 (by decide)).trans input.radix)
    sample ((fi 9 (by decide)).trans input.one) ((fi 10 (by decide)).trans input.zero) dest
  let D := ({5,7,15}:Finset ℕ) ∪ Gamma.Digits.writes v.digits a.n
  have data : SameOutside D m t := (fi.mono Finset.subset_union_left).trans (fd.mono Finset.subset_union_right)
  have Dsub : D ⊆ cells v a.n := Finset.union_subset_union le_rfl Finset.subset_union_left
  have pass (j : ℕ) (jl : 90<j) (jh : j≤199) : t j=m j := data j (by
    simp [D,Gamma.Digits.writes,show ctl=256 from rfl]; omega)
  have header : Vectors.Header f v t :=
    ⟨(pass 176 (by decide) (by decide)).trans input.header.one,(pass 175 (by decide) (by decide)).trans input.header.zero,
     (pass 178 (by decide) (by decide)).trans input.header.dim,(pass 191 (by decide) (by decide)).trans input.header.value,
     (pass 193 (by decide) (by decide)).trans input.header.digits,(pass 194 (by decide) (by decide)).trans input.header.floors,
     (pass 195 (by decide) (by decide)).trans input.header.sums,(pass 196 (by decide) (by decide)).trans input.header.basis,
     (pass 199 (by decide) (by decide)).trans input.header.coeff⟩
  have saved {p : ℕ} {A : ZMat a.n} (lo : 257 ≤ p) (endp : p+a.n*a.n ≤ v.digits)
      (h : Products.matrixAt m p A) : Products.matrixAt t p A := by
    intro i j
    have b := Nat.mul_le_mul_right a.n (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at b
    have jj := j.isLt
    exact (data _ (fun h => outside room' (by omega) (by omega) (Dsub h))).trans (h i j)
  obtain ⟨y,j,vec,fee,fv,_,sum⟩ := Vectors.run f v x a.valid.1 room' header (saved (by omega) cd input.coeff)
    (saved hi (by omega) input.basis) seen cs bs dx (ds.trans bw) fit
  have all : SameOutside (cells v a.n) m y :=
    (data.mono Dsub).trans (fv.mono (Finset.subset_union_right.trans Finset.subset_union_right))
  let rs := SuccessBounds.items f k
  have len : rs.length=a.n := List.length_ofFn
  have fixed (i : ℕ) (ih : i<200) (h : i∉({4,5,6,7,15,48,49,50,51,60,61,62}:Finset ℕ))
      (ss : 90 < i ∨ i < 70) := all i (small room' (by omega) h ss)
  have p := input.packet.packet
  have endp : w.ptr+(Layout.payload a.B mode d).length+1 ≤ v.basis := alloc
  have above := w.above
  have protect (i : ℕ) (lo : 256 < i) (hj : i < v.digits) := all i (outside room' lo hj)
  have packet : PacketData w (Layout.payload a.B mode d) y :=
    ⟨(fixed 0 (by decide) (by decide) (by decide)).trans p.base,(fixed 1 (by decide) (by decide) (by decide)).trans p.brkReg,
     (fixed 2 (by decide) (by decide) (by decide)).trans p.top,(protect 257 (by decide) (by omega)).trans p.brk,
     p.room,(protect w.ptr (by omega) (by omega)).trans p.head,fun i il => (protect _ (by omega) (by omega)).trans (p.word i il)⟩
  have hdr : PublishPrefix.Header (a := a) w mode d y :=
    ⟨packet,(fixed 180 (by decide) (by decide) (by decide)).trans input.packet.modeWord,
     (fixed 182 (by decide) (by decide) (by decide)).trans input.packet.root,
     (fixed 184 (by decide) (by decide) (by decide)).trans input.packet.scale,
     (fixed 175 (by decide) (by decide) (by decide)).trans input.packet.zero,
     (fixed 176 (by decide) (by decide) (by decide)).trans input.packet.one,
     (fixed 177 (by decide) (by decide) (by decide)).trans input.packet.two,
     (fixed 186 (by decide) (by decide) (by decide)).trans input.packet.num,
     (fixed 185 (by decide) (by decide) (by decide)).trans input.packet.den⟩
  have output : Publish.Data (a := a) (w := w) (mode := mode) (d := d) f.scale v.digits v.sums rs y := by
    refine ⟨hdr,(fixed 178 (by decide) (by decide) (by decide)).trans input.header.dim,
      (fixed 188 (by decide) (by decide) (by decide)).trans input.scale,
      (fixed 193 (by decide) (by decide) (by decide)).trans input.header.digits,
      (fixed 195 (by decide) (by decide) (by decide)).trans input.header.sums,?_,?_⟩
    · intro i il
      have ix : i<a.n := len ▸ il
      have keep := fv (v.digits+i) (by
        simp [Vectors.writes,Products.writes,Floor.writes,Floor.regs,show ctl=256 from rfl]; omega)
      simpa only [rs,SuccessBounds.items,List.getElem_ofFn,residues,Gamma.digits] using keep.trans (seen ⟨i,ix⟩)
    · intro i il
      simpa only [rs,SuccessBounds.items,List.getElem_ofFn,x] using sum ⟨i,(len ▸ il)⟩
  obtain ⟨u,l,write,bill,fw,answer⟩ := Publish.run rs len y output width (Nat.mul_pos d.delta.den_pos f.scale_pos)
    canonical raw space (by omega) (by omega) cap
  have own : cells v a.n ⊆ footprint w := by
    intro q hq
    simp [cells,Gamma.Digits.writes,Vectors.writes,Products.writes,Floor.writes,Floor.regs,footprint,show ctl=256 from rfl] at hq ⊢
    omega
  rw [SuccessBounds.output] at answer
  exact ⟨u,_,Link.steps grouping (start.seq (digits.seq (vec.seq write))),by unfold fuel; omega,
    (all.mono own).trans fw,answer⟩

end LinftySVP.Layered.Main.Impl.Grid.Success
