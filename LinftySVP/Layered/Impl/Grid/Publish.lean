import LinftySVP.Layered.Impl.Grid.PublishPrefix
import LinftySVP.Layered.Impl.Grid.Rows
import LinftySVP.Layered.Impl.Grid.Link

namespace LinftySVP.Layered.Main.Impl.Grid.Publish
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def init : Ops := [Machine.move 200 193,Machine.move 201 195,Machine.move 202 178]
def finish : Ops := [.sub 202 205 0,.sub 202 202 176,.store 0 202,.store 1 205]
def payload {n} (mode : Mode) (d : GridData n) (S : ℕ) (rs : List Rows.Item) :=
  (0::PublishPrefix.headWords mode d) ++ Rows.encoded d.delta.num d.delta.den S rs
def fuel {n} (d : GridData n) (K : ℕ) :=
  8*(PublishPrefix.copied d).length+26+n*(41+30*K.size)

private theorem encoded_length (N : ℤ) (D S : ℕ) (rs : List Rows.Item) :
    (Rows.encoded N D S rs).length=2*rs.length := by
  induction rs with
  | nil => rfl
  | cons u rs ih =>
    change (wordsQ _ ++ Rows.encoded N D S rs).length=_
    simp [wordsQ,ih]; omega

private theorem addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
local macro "put_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [Machine.move,safeBlock,safeOp,writesIn,
    evalBlock,Named.Op.lower,addr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,ite_eq_right,Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem close {w : Window} {m : Memory} (xs : List ℤ) (read : Layout.Read m (w.ptr+1) xs)
    (base : m 0=w.ptr) (linkReg : m 1=257) (top : m 2=w.hi) (one : m 176=1)
    (endp : m 205=(w.ptr+xs.length+1:ℕ)) (room : w.ptr+xs.length+1 ≤ w.hi) :
    let u := evalBlock finish m
    Steps w (block finish) m u 4 ∧ SameOutside (footprint w) m u ∧ PacketData w xs u := by
  have above := w.above
  have wb : addressBits w.ptr ≤ (w.env 0).width := addressWidth (by omega)
  have lenW : addressBits xs.length ≤ (w.env 0).width := addressWidth (by omega)
  have endW : bits ((w.ptr:ℤ)+xs.length+1) ≤ (w.env 0).width := by
    rw [show (w.ptr:ℤ)+xs.length+1=((w.ptr+xs.length+1:ℕ):ℤ) by simp]; exact addressWidth room
  have diff : (w.ptr:ℤ)+xs.length+1-w.ptr=(xs.length:ℤ)+1 := by ring
  have len1 : bits ((xs.length:ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_succ]; exact addressWidth (by omega)
  have b1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1≤w.hi by omega)
  have lk : bits 257 ≤ (w.env 0).width := addressWidth (show 257≤w.hi by omega)
  have ne (i : ℕ) (h : i ≤ 257) : i ≠ w.ptr := by omega
  have far (i : ℕ) (h : i ≤ 257) : w.ptr ≠ i := by omega
  let E : Finset ℕ := {202,w.ptr,257}
  have safe : safeBlock w finish m := by unfold finish; put_step
  have fr : SameOutside E m (evalBlock finish m) := evalBlock_frame (ops := finish) (by unfold finish E; put_step)
  have sub : E ⊆ footprint w := by
    intro j hj; simp [E,footprint] at hj ⊢; omega
  refine ⟨Steps.block _ safe,fr.mono sub,(fr 0 (by simp [E]; omega)).trans base,
    (fr 1 (by simp [E]; omega)).trans linkReg,(fr 2 (by simp [E]; omega)).trans top,?_,room,?_,?_⟩
  · unfold finish; push_cast; put_step
  · unfold finish; put_step
  · intro j hj
    exact (fr _ (by simp [E]; omega)).trans (read j hj)

structure Data {a : Input} {w : Window} {mode d} (S x y : ℕ) (rs : List Rows.Item) (m : Memory) : Prop
    extends PublishPrefix.Header (a := a) w mode d m where
  dimension : m 178=a.n
  scaleInt : m 188=S
  digits : m 193=x
  products : m 195=y
  readDigits : ∀ i (hi : i<rs.length), m (x+i)=rs[i].1
  readProducts : ∀ i (hi : i<rs.length), m (y+i)=rs[i].2

private theorem start_rows {w : Window} {m : Memory} {n x y : ℕ} (zero : m 175=0)
    (dim : m 178=n) (digits : m 193=x) (products : m 195=y) (lo : 256<x)
    (xcap : x+n ≤ w.hi) (ycap : y+n ≤ w.hi) :
    let u := evalBlock init m
    Steps w (block init) m u 3 ∧ SameOutside {200,201,202} m u ∧ u 200=x ∧ u 201=y ∧ u 202=n := by
  have wx : addressBits x ≤ (w.env 0).width := addressWidth (by omega)
  have wy : addressBits y ≤ (w.env 0).width := addressWidth (by omega)
  have wn : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_,?_,?_⟩ <;> unfold init <;> put_step

private theorem grouping : Link.Equiv (.seq PublishPrefix.code (.seq (block init)
    (.seq (.whilePos 202 Machine.canonicalRow) (.seq (block finish) .skip)))) Machine.publish := by
  intro pc
  simp only [Machine.publish,Machine.sequence,List.foldr_cons,List.foldr_nil,PublishPrefix.code,
    Link.fragment_seq,Link.size_seq,List.append_assoc,Nat.add_assoc]
  rfl

theorem run {a : Input} {w : Window} {mode d} {S x y K : ℕ} (rs : List Rows.Item) (n : rs.length=a.n)
    (m : Memory) (data : Data (a := a) (w := w) (mode := mode) (d := d) S x y rs m)
    (width : ∀ z ∈ PublishPrefix.headWords mode d, bits z ≤ (w.env 0).width)
    (den : 0 < d.delta.den*S) (word : K.size ≤ (w.env 0).width)
    (small : ∀ r ∈ rs, ∀ z ∈ Rows.words d.delta.num d.delta.den S r, z.natAbs ≤ K)
    (src : w.ptr+2+(PublishPrefix.headWords mode d).length+2*a.n ≤ x)
    (rhs : w.ptr+2+(PublishPrefix.headWords mode d).length+2*a.n ≤ y)
    (xe : x+a.n ≤ w.hi) (ye : y+a.n ≤ w.hi) :
    ∃ u k, Steps w Machine.publish m u k ∧ k ≤ fuel d K ∧ SameOutside (footprint w) m u ∧
      PacketData w (payload mode d S rs) u := by
  let hd := PublishPrefix.headWords mode d
  let p := w.ptr+2+hd.length
  have high := w.above
  change p+2*a.n ≤ x at src
  change p+2*a.n ≤ y at rhs
  have pdef : p=w.ptr+2+hd.length := rfl
  have isHigh : 256 < p := by omega
  obtain ⟨v,i,first,ifuel,fr,tag,endp⟩ := PublishPrefix.run data.toHeader width (by change p ≤ w.hi; omega)
  have reg (j : ℕ) (jl : j<200) := fr j (by simp [PublishPrefix.writes,Copy.regs,show ctl=256 from rfl]; omega)
  obtain ⟨ini,ff,px,py,left⟩ := start_rows (w := w) ((reg 175 (by decide)).trans data.zero)
    ((reg 178 (by decide)).trans data.dimension) ((reg 193 (by decide)).trans data.digits)
    ((reg 195 (by decide)).trans data.products) (by omega) xe ye
  let t := evalBlock init v
  let pre := PublishPrefix.writes w hd.length ∪ {200,201,202}
  have f : SameOutside pre m t := (fr.mono Finset.subset_union_left).trans (ff.mono Finset.subset_union_right)
  have low (j : ℕ) (lj : j<200) := f j (by simp [pre,PublishPrefix.writes,Copy.regs,show ctl=256 from rfl]; omega)
  have state : Canonical.State t x y p rs.length d.delta.num d.delta.den S :=
    ⟨(low 176 (by decide)).trans data.one,(low 186 (by decide)).trans data.num,(low 185 (by decide)).trans data.den,
     (low 188 (by decide)).trans data.scaleInt,px,py,n ▸ left,(ff _ (by decide)).trans endp⟩
  have live (j : ℕ) (lo : p ≤ j) : t j=m j := by
    apply f; simp [pre,PublishPrefix.writes,Copy.regs,show ctl=256 from rfl]; omega
  obtain ⟨b,k,loop,cost,frame,out,pos⟩ := Rows.run rs word den x y p t (by rwa [n]) (by rwa [n])
    isHigh (by rwa [n]) (by rwa [n]) state (fun j hj => (live _ (by omega)).trans (data.readDigits j hj))
    (fun j hj => (live _ (by omega)).trans (data.readProducts j hj)) small
  let xs := payload mode d S rs
  have count : xs.length=1+hd.length+2*a.n := by simp [xs,payload,hd,encoded_length,n]; omega
  have ptr : b 205=(w.ptr+xs.length+1:ℕ) := pos.trans (congrArg (fun j : ℕ => (j:ℤ)) (by rw [n,count]; omega))
  have R : Canonical.regs ⊆ Finset.range 257 := by decide
  have get (j : ℕ) (lo : j<p) (outside : j∉Canonical.regs) := frame j (by simp [Rows.writes,outside]; omega)
  have read : Layout.Read b (w.ptr+1) xs := by
    intro j hj
    change j < ((0::hd)++Rows.encoded d.delta.num d.delta.den S rs).length at hj
    by_cases h : j<(0::hd).length
    · change _ = ((0::hd)++Rows.encoded d.delta.num d.delta.den S rs)[j]
      rw [List.getElem_append_left h]
      exact ((get _ (by simp at h; omega) (fun hit => by have := Finset.mem_range.mp (R hit); omega)).trans
        (ff _ (by simp; omega))).trans (tag j h)
    · have l : (0::hd).length=hd.length+1 := rfl
      have hit := out (j-(0::hd).length) (by (simp only [List.length_append] at hj; omega))
      have eq : p+(j-(0::hd).length)=w.ptr+1+j := by omega
      rw [eq] at hit
      change _ = ((0::hd)++Rows.encoded d.delta.num d.delta.den S rs)[j]
      rw [List.getElem_append_right (by omega : (0::hd).length≤j)]
      exact hit
  have f0 (j : ℕ) (hj : j<200) (nc : j∉Canonical.regs) := (get j (by omega) nc).trans (low j hj)
  obtain ⟨done,fc,packet⟩ := close xs read ((f0 0 (by decide) (by decide)).trans data.packet.base)
    ((f0 1 (by decide) (by decide)).trans data.packet.brkReg) ((f0 2 (by decide) (by decide)).trans data.packet.top)
    ((f0 176 (by decide) (by decide)).trans data.one) ptr (by rw [count]; omega)
  have preOwn : pre ⊆ footprint w := by
    intro j hj; simp [pre,footprint,PublishPrefix.writes,Copy.regs,show ctl=256 from rfl] at hj ⊢; omega
  have restOwn : Rows.writes p rs.length ⊆ footprint w := by
    intro j hj
    rcases Finset.mem_union.mp hj with g | high
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by have := Finset.mem_range.mp (R g); omega))
    · obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp high
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  refine ⟨_,_,Link.steps grouping (first.seq (ini.seq (loop.seq (done.seq (Steps.skip _ _))))),?_,
    ((f.mono preOwn).trans (frame.mono restOwn)).trans fc,packet⟩
  unfold fuel; rw [n] at cost; omega

end LinftySVP.Layered.Main.Impl.Grid.Publish
