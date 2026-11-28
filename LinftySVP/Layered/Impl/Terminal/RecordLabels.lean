import LinftySVP.Layered.Impl.Terminal.RecordLoop
import LinftySVP.Layered.Impl.Terminal.RawSlots

/-! A dimension-and-list-length bound for the complete installed labelRecords
pass. All residue, ID and mask words are initialized on that same trace. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit
open private Machine.occurrence from LinftySVP.Layered.Impl.Terminal.Index

def headerReads : List Load := [(129,2),(131,12),(132,10),(133,13),(134,33),(135,42),(136,43),(137,41),
  (138,14),(139,15),(140,30)]
def scaleOps := Machine.loadSlot 110 Machine.Slot.ell ++ [.load 125 110,.add 110 110 Machine.one,.load 126 110]
def labelHead := scaleOps++loads headerReads++[Named.Op.const (130 : Fin 256) 0]
def headRegs := ({110,125,126,130,245}:Finset ℕ) ∪ loadWrites headerReads
def labelArea (out loc T : ℕ) := occurrenceBank ∪ (Finset.Ico out (out+2*T) ∪ Finset.Ico loc (loc+T))
def recordWrites (out loc T : ℕ) := headRegs ∪ insert 140 (insert ctl (labelArea out loc T))
def labelFuel (n T : ℕ) := 40+((37*n+49)*T+3)

structure LabelInput (s n p out loc T : ℕ) (m : Memory) : Prop where
  spill : m 244=s
  one : m 241=1
  two : m 242=2
  dim : m (s+37)=n
  modulus : m (s+33)=p
  source : m (s+14)=out
  masks : m (s+15)=loc
  count : m (s+30)=T

def Initialized (p n out loc i : ℕ) (m : Memory) : Prop :=
  ∀ j < i, ∃ (key mask : ℕ), key<p ∧ mask<2^n ∧ m (out+2*j)=(key : ℤ) ∧
    m (out+2*j+1)=(j : ℤ) ∧ m (loc+j)=(mask : ℤ)

private theorem header {m : Memory} {s n p out loc T : ℕ} (inp : LabelInput s n p out loc T m) (lo : 257 < s) :
    let u := evalBlock labelHead m
    RawPath (block labelHead) m u 40 ∧ SameOutside headRegs m u ∧ Cursor s n p out loc 0 u ∧ u 140=(T : ℤ) := by
  let v := evalBlock scaleOps m
  let x := evalBlock (loads headerReads) v
  let u := evalBlock [Named.Op.const (130 : Fin 256) 0] x
  have f := block_frame (D := {110,125,126,245}) scaleOps m (by decide)
  have legal : ∀ e ∈ headerReads, e.1.val≠244 ∧ e.1.val≠245 := by
    intro e h; simp only [headerReads,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨g,words⟩ := loaded headerReads v ((f 244 (by decide)).trans inp.spill) lo legal (by decide)
  have h := block_frame (D := {130}) [Named.Op.const (130 : Fin 256) 0] x (by decide)
  have all : SameOutside headRegs m u := ((f.union_trans g).union_trans h).mono (by decide)
  have bank (i : ℕ) (hi : i ∉ headRegs) : u i=m i := all i hi
  have data (i : ℕ) (hi : 256 < i) : v i=m i := f i (by simp; omega)
  have val (r : Fin 256) (slot : ℕ) (ne : r.val≠130) (mem : (r,slot) ∈ headerReads) :
      u r.val=m (s+slot) := (h _ (by simp [ne])).trans ((words (r,slot) mem).trans (data _ (by omega)))
  have eqn : evalBlock labelHead m=u := by rw [labelHead,Merge.Signed.eval_append,Merge.Signed.eval_append]
  refine ⟨raw_block _ _ (by decide),eqn.symm ▸ all,?_,eqn.symm ▸ (val 140 30 (by decide) (by decide)).trans inp.count⟩
  rw [eqn]
  exact ⟨(bank 244 (by decide)).trans inp.spill,(bank 241 (by decide)).trans inp.one,(bank 242 (by decide)).trans inp.two,
    (bank _ (fun h => by have := Finset.mem_range.mp ((by decide : headRegs ⊆ Finset.range 257) h); omega)).trans inp.dim,
    (val 134 33 (by decide) (by decide)).trans inp.modulus,by simp [u,evalBlock,Named.Op.lower,Main.bank,Op.eval],
    by simpa using (val 138 14 (by decide) (by decide)).trans inp.source,
    by simpa using (val 139 15 (by decide) (by decide)).trans inp.masks⟩

theorem label_records_path {s n p out loc T : ℕ} {m : Memory} (inp : LabelInput s n p out loc T m)
    (low : 257 < s) (space : s+44 ≤ out) (apart : out+2*T ≤ loc) (pos : 0<p) :
    ∃ u k, RawPath Machine.labelRecords m u k ∧ k ≤ labelFuel n T ∧ SameOutside (recordWrites out loc T) m u ∧
      Initialized p n out loc T u := by
  obtain ⟨first,f,start,cnt⟩ := header inp low
  let I := fun i u => Cursor s n p out loc i u ∧ Initialized p n out loc i u
  have stable (i : ℕ) (v : Memory) (a : ℕ) (z : ℤ) (wh : a=(140 : Fin 256).val ∨ a=ctl)
      (h : I i v) : I i (v.update a z) := by
    obtain ⟨⟨sp,one,two,dim,mod,idx,recPtr,mask⟩,data⟩ := h
    rcases wh with rfl|rfl
    all_goals constructor
    all_goals first
      | (constructor <;> simp [Finsupp.update_apply,show ctl=256 by rfl,sp,one,two,dim,mod,idx,recPtr,mask,
          show s+37≠256 by omega,show s+37≠140 by omega])
      | (intro j hj; obtain ⟨k,v,hk,hv,a,b,c⟩ := data j hj; refine ⟨k,v,hk,hv,?_,?_,?_⟩ <;>
          simp (disch := omega) [Finsupp.update_apply,show ctl=256 by rfl,a,b,c] <;> (repeat' split) <;> omega)
  have go (i : ℕ) (hi : i<T) (v : Memory) (h : I i v) (_ : v 140=((T-i : ℕ) : ℤ)) (_ : v 241=1) :
      ∃ u k, RawPath Machine.occurrence v u k ∧ k ≤ 37*n+45 ∧ SameOutside (labelArea out loc T) v u ∧ I (i+1) u := by
    obtain ⟨u,k,key,mask,run,b,fr,cur,hk,hm,stored,id,msk⟩ := occurrence_path h.1 low space apart hi pos
    refine ⟨u,k,run,b,fr.mono ?_,cur,?_⟩
    · intro j hj
      simp only [labelArea,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hj ⊢
      rcases hj with h|rfl|rfl|rfl <;> first | exact .inl h | right; omega
    · intro j hj
      by_cases eq : j=i
      · subst j; exact ⟨key,mask,hk,hm,stored,id,msk⟩
      obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅⟩ := h.2 j (by omega)
      have unchanged (x : ℕ) (lo : 256 < x) (hit : x≠out+2*i ∧ x≠out+2*i+1 ∧ x≠loc+i) : u x=v x := fr x (by
        have ne : x ∉ occurrenceBank := fun e => by have := Finset.mem_range.mp ((by decide : occurrenceBank ⊆ Finset.range 257) e); omega
        simp [ne,hit.1,hit.2.1,hit.2.2])
      exact ⟨a,b,h₁,h₂,(unchanged _ (by omega) (by omega)).trans h₃,(unchanged _ (by omega) (by omega)).trans h₄,
        (unchanged _ (by omega) (by omega)).trans h₅⟩
  have clean (r : ℕ) (b : r ≤ 256) (nr : r ∉ occurrenceBank) : r ∉ labelArea out loc T := by
    simp [labelArea,nr,Finset.mem_Ico]; omega
  have init : I 0 _ := ⟨start,by intro j hj; omega⟩
  obtain ⟨u,k,loop,b,g,endState⟩ := raw_counted (r := 140) T (37*n+45) I (by decide)
    (clean _ (by decide) (by decide)) (clean _ (by decide) (by decide)) stable go init cnt start.one
  change k ≤ (37*n+49)*T+3 at b
  exact ⟨u,_,first.seq (loop.seq (.skip u)),by unfold labelFuel; omega,f.union_trans g,endState.2⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
