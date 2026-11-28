import LinftySVP.Layered.Impl.Terminal.HeavyCursor
import LinftySVP.Layered.Impl.Terminal.HeavyBuildRun
import LinftySVP.Layered.Impl.Terminal.SeekPending

/-! A live heavy rank reads the count for the complement of the left
mask, descends the parked tree and schedules the selected original ID. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Seek
open Algorithm Structured Model Kit Termination Heavy.Builder Search
open private Machine.heavyRow Machine.pending Machine.nextRow from LinftySVP.Layered.Impl.Terminal.Next

def upperClass {n : ℕ} (x : Fin (2^n)) : ClassVector 2 n := ofCode ⟨2^n-1-x.val,by have := x.isLt; omega⟩
theorem upper_code {n : ℕ} (x : Fin (2^n)) : (upperClass x).code.val=2^n-1-x.val :=
  congrArg Fin.val (read_code _)

def heavyWrites (s : ℕ) := heavyProbeRegs ∪ rankRegs ∪ Heavy.scratch ∪ {155} ∪ pendingWrites s

theorem heavy_found {w : Window} {N n start : ℕ} {ids : List (Fin N)} {a : Stable.Arena w N (2^n) start ids.length}
    (p : Page a) (key : Fin N → Fin (2^n)) (unique : ids.Nodup) (depth : p.depth=n) {old m : Memory}
    (roots : Built p key old) (same : Heavy.TableSame (arena p) old m) (fields : Fields p m)
    (x : Fin (2^n)) (left rank lbase rbase stride : ℕ)
    (mask : m 157=x.val) (index : m 154=left) (pos : m 141=rank)
    (lp : m (p.spill+12)=lbase) (rp : m (p.spill+13)=rbase) (word : m (p.spill+2)=stride)
    (leftOK : left ≤ w.hi) (rankOK : rank ≤ w.hi) (strideOK : stride ≤ w.hi)
    (leftFit : lbase+left*stride ≤ w.hi) (rightFit : rbase+N*stride ≤ w.hi) :
    let q := upperClass x
    let tree := buildPackedRecordQueryTree (records key ids)
    let rs := tree.query q
    ∀ live : rank < rs.length, ∃ v k, Steps w Machine.heavyRow m v k ∧ k ≤ 12*n+57 ∧
      SameOutside (heavyWrites p.spill) m v ∧ Addresses p.spill (lbase+left*stride) (rbase+rs[rank].val*stride) v := by
  intro q tree rs live
  let ix := n*2^n+(2^n-1-x.val)
  let j : Fin N := rs[rank]
  have low := p.low; have before := p.before; have recs := a.recordEnd; have masks := p.afterMasks
  have counts := p.countEnd; have offsets := a.offsetEnd; have after := p.idSpace; have links := p.linkEnd
  rw [depth,Nat.add_mul,Nat.one_mul] at counts links
  have qv : q.code.val=2^n-1-x.val := upper_code x
  have inner := q.code.isLt
  rw [qv] at inner
  have ncap := p.room.2.2.2.2
  rw [depth] at ncap
  have Ccap : 2^n ≤ w.hi := by omega
  have rcap : N ≤ w.hi := by omega
  have simple : rs.length ≤ N := by
    have cert := (query_nodup (records key ids) q (ids_nodup key unique)).length_le_card
    simpa only [rs,tree,packedQuery_eq_query,Fintype.card_fin] using cert
  have count := (roots m same q).2
  change m (p.counts+n*2^n+q.code.val)=(rs.length : ℤ) at count
  rw [qv,Nat.add_assoc] at count
  have val (slot v : ℕ) (h : (slot,v) ∈ p.bindings) := fields.slots _ h
  have get := heavy_probe (w := w) p.spill n (2^n) x.val p.counts rank rs.length fields.constants.spill fields.constants.one mask pos
    (val 9 _ (by simp [Page.bindings])) ((val 37 _ (by simp [Page.bindings])).trans (congrArg Nat.cast depth)) (val 16 _ (by simp [Page.bindings]))
    low (by omega) x.isLt Ccap ncap rankOK (simple.trans rcap) (by omega) count
  let t := evalBlock heavyProbe m
  obtain ⟨head,f,ad,nreg,test,width⟩ := get
  have high (i : ℕ) (hi : 256 < i) : t i=m i := f i (by simp [heavyProbeRegs]; omega)
  have link : t (p.spill+19)=p.links := (high _ (by omega)).trans (val 19 _ (by simp [Page.bindings]))
  obtain ⟨enter,g,cursor⟩ := enter_rank (w := w) ((f 244 (by decide)).trans fields.constants.spill) link nreg ad
    ((f 240 (by decide)).trans fields.constants.zero) ((f 243 (by decide)).trans fields.constants.three) ((f 141 (by decide)).trans pos)
    low (by omega) (by dsimp only [ix] at *; omega) rankOK
  let y := evalBlock enterRank t
  have fg := f.union_trans g
  have parked : Heavy.TableSame (arena p) old y := fun i lo hi => (fg i (by
    change p.counts ≤ i at lo; simp [heavyProbeRegs,rankRegs]; omega)).trans (same i lo hi)
  have store := (roots y parked q).1
  have hit : Retrieval.select tree q rank=some j := by
    simpa only [rs,j,tree,buildPackedRecordQueryTree,query_buildPackedQueryTree,Retrieval.select_build] using
      (List.getElem?_eq_getElem live : rs[rank]?=some rs[rank])
  have rootPtr : (arena p).linkAt n q.code.val=p.links+3*ix := by change p.links+3*(n*2^n+q.code.val)=_; rw [qv]
  rw [rootPtr] at store
  obtain ⟨z,k,walk,cost,h,out⟩ := Heavy.select_path q j store hit cursor rankOK ncap rcap (by change 256 < w.hi; omega)
  have fgh := fg.union_trans h
  have moved := select_id (w := w) out ((fgh 240 (by decide)).trans fields.constants.zero) (j.isLt.le.trans rcap) (by omega)
  let z' := z.update 155 j.val
  have moveFrame : SameOutside {155} z z' := (SameOutside.refl _ _).update (by simp) _
  have all := fgh.union_trans moveFrame
  have heap (i : ℕ) (hi : 256 < i) := all i (by simp [heavyProbeRegs,rankRegs,Heavy.scratch,show ctl=256 by rfl]; omega)
  have jfit := Nat.mul_le_mul_right stride j.isLt.le
  obtain ⟨v,send,fr,pair⟩ := pending_path (w := w) ((all 244 (by decide)).trans fields.constants.spill)
    ((all 242 (by decide)).trans fields.constants.two) ((heap _ (by omega)).trans lp) ((heap _ (by omega)).trans rp)
    ((heap _ (by omega)).trans word) ((all 154 (by decide)).trans index) (show z' 155=(j.val : ℤ) by simp [z'])
    low (by omega) leftOK (j.isLt.le.trans rcap) strideOK leftFit (by omega)
  have selected := enter.seq (walk.seq (moved.seq (send.seq (Steps.skip w v))))
  have yes := Steps.ifTrue (r := (162 : Fin 256)) (b := Machine.nextRow)
    (by change 0 < t 162; change t 162=(rs.length : ℤ)-rank at test; omega) (by change 256 < w.hi; omega) width selected
  exact ⟨v,_,head.seq (yes.seq (Steps.skip w v)),by omega,all.union_trans fr,pair⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek
