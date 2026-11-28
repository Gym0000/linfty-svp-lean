import LinftySVP.Layered.Impl.Grid.RootPrefix
import LinftySVP.Layered.Impl.Grid.Headers

namespace LinftySVP.Layered.Main.Impl.Grid.PublishPrefix
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def headWords {n} : Mode → GridData n → List ℤ
  | .root, d => gridWords d
  | .shift, _ => []
def copied {n} (d : GridData n) := gammaWords d.gamma ++ wordsQ d.ell
def start : Ops := [.add 205 0 176,.store 205 175,.add 205 205 176]
def branch : Text := .ifPos 180 .skip Machine.copyGrid
def code : Text := .seq (block start) branch
def writes (w : Window) (n : ℕ) := Copy.regs ∪ Finset.Ico (w.ptr+1) (w.ptr+2+n)

private theorem addresses {a : Input} (w : Window) (d : GridData a.n) :
    Layout.scaleBase w a.n+2=Layout.gammaBase w a.n+(copied d).length := by
  have len : (wordsB d.gamma.basis).length=1+2*a.n*a.n := by
    change (↑a.n::Gamma.InputSize.fractionWords d.gamma.basis : List ℤ).length=_
    simp [Gamma.InputSize.fraction_length,Nat.add_comm]
  simp [Layout.matrixBase,Layout.scaleBase,copied,gammaWords,wordsQ,len]
  omega

private theorem original {a : Input} {w m} (d : GridData a.n)
    (data : PacketData w (Layout.payload a.B .root d) m) :
    Layout.Read m (Layout.gammaBase w a.n) (copied d) := by
  let front := [Layout.tag .root]++wordsB a.B
  have eq : Layout.payload a.B .root d=front++copied d := by simp [Layout.payload,front,copied,Layout.suffix,List.append_assoc]
  have len : front.length=2+2*a.n*a.n := by
    change ([Layout.tag .root]++(↑a.n::Gamma.InputSize.fractionWords a.B : List ℤ)).length=_
    simp [Gamma.InputSize.fraction_length]; omega
  have loc : w.ptr+1+front.length=Layout.gammaBase w a.n := by rw [len]; unfold Layout.gammaBase; omega
  exact loc ▸ (Layout.Read.append (eq ▸ data.word)).2

structure Header {a : Input} (w : Window) (mode : Mode) (d : GridData a.n) (m : Memory) : Prop where
  packet : PacketData w (Layout.payload a.B mode d) m
  modeWord : m 180=Layout.tag mode
  root : m 182=Layout.gammaBase w a.n
  scale : m 184=Layout.scaleBase w a.n
  zero : m 175=0
  one : m 176=1
  two : m 177=2
  num : m 186=d.delta.num
  den : m 185=d.delta.den

private theorem begin_run {w : Window} {m : Memory} (room : w.ptr+2 ≤ w.hi)
    (ptr : m 0=w.ptr) (zero : m 175=0) (one : m 176=1) :
    let u := evalBlock start m
    Steps w (block start) m u 3 ∧ SameOutside ({205,w.ptr+1}:Finset ℕ) m u ∧
      u (w.ptr+1)=0 ∧ u 205=(w.ptr+2:ℕ) := by
  have above := w.above
  have p0 : addressBits w.ptr ≤ (w.env 0).width := addressWidth (by omega)
  have next : ((w.ptr:ℤ)+1).toNat=w.ptr+1 := by omega
  have p1 : bits ((w.ptr:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact addressWidth (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
  have far (i : ℕ) (h : i ≤ 256) : i ≠ w.ptr+1 := by omega
  have sep : w.ptr+1 ≠ 205 := by omega
  refine ⟨Steps.block _ ?_,evalBlock_frame ?_,?_,?_⟩
  all_goals simp (disch := omega) [start,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,addr,Op.instruction,
    Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply,ptr,zero,one,next,p0,p1,w1,far,sep,
    show bits (0:ℤ)=0 from rfl] <;> omega

theorem run {a : Input} {w : Window} {mode : Mode} {d : GridData a.n} {m : Memory}
    (h : Header (a := a) w mode d m) (width : ∀ x ∈ headWords mode d, bits x ≤ (w.env 0).width)
    (room : w.ptr+2+(headWords mode d).length ≤ w.hi) :
    ∃ u k, Steps w code m u k ∧ k ≤ 8*(copied d).length+16 ∧
      SameOutside (writes w (headWords mode d).length) m u ∧
      Layout.Read u (w.ptr+1) (0::headWords mode d) ∧ u 205=((w.ptr+2+(headWords mode d).length:ℕ):ℤ) := by
  have above := w.above
  have ctrl : ctl < w.hi := by change 256 < _; omega
  obtain ⟨path,fr,tag,dst⟩ := begin_run (by omega : w.ptr+2≤w.hi) h.packet.base h.zero h.one
  let v := evalBlock start m
  have inc : ({205,w.ptr+1}:Finset ℕ) ⊆ writes w (headWords mode d).length := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_union_left _ (by decide : 205∈Copy.regs)
    · obtain rfl := Finset.mem_singleton.mp hj
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)
  have same (i : ℕ) (h1 : i ≤ 256) (h2 : i≠205) := fr i (by simp [h2]; omega)
  have cond := (same 180 (by decide) (by decide)).trans h.modeWord
  cases mode with
  | shift =>
    change v 180=1 at cond
    have cw : bits (v 180) ≤ (w.env 0).width := cond ▸ addressWidth (show 1 ≤ w.hi by change 256 < w.hi at ctrl; omega)
    have branch := Steps.ifTrue (r := (180:Fin 256)) (b := Machine.copyGrid) (by change 0 < v 180; omega)
      ctrl cw (Steps.skip w v)
    refine ⟨v,_,path.seq branch,by omega,fr.mono inc,?_,by simpa [headWords] using dst⟩
    intro i hi; have eq : i=0 := by change i<1 at hi; omega
    subst i; exact tag
  | root =>
    change v 180=0 at cond
    have high : w.ptr+2 ≤ Layout.gammaBase w a.n := by unfold Layout.gammaBase; omega
    have source : Layout.Read v (Layout.gammaBase w a.n) (copied d) := by
      intro i hi; exact (fr _ (by simp; omega)).trans ((original d h.packet) i hi)
    have len : (headWords .root d).length=(copied d).length+2 := by simp [headWords,gridWords,copied,wordsQ]
    have real : Layout.scaleBase w a.n+2 ≤ w.hi := (Headers.geometry h.packet).1.trans h.packet.room
    obtain ⟨z,copy,fc,words,endp⟩ := RootPrefix.run (copied d) d.delta (Layout.gammaBase w a.n) (w.ptr+2)
      (Layout.scaleBase w a.n) (by omega) high (addresses (a := a) w d) real (by omega) source
      ((same 182 (by decide) (by decide)).trans h.root) ((same 184 (by decide) (by decide)).trans h.scale)
      dst ((same 175 (by decide) (by decide)).trans h.zero) ((same 176 (by decide) (by decide)).trans h.one)
      ((same 177 (by decide) (by decide)).trans h.two) ((same 186 (by decide) (by decide)).trans h.num)
      ((same 185 (by decide) (by decide)).trans h.den) width
    let u := z.update ctl 1
    have tail := Steps.ifFalse (r := (180:Fin 256)) (a := Named.Stmt.skip)
      (by change ¬0<v 180; omega) ctrl (cond ▸ Nat.zero_le _) copy
    have cf := fc.update (Finset.mem_union_left _ (by decide : ctl∈Copy.regs)) 1
    have sub : RootPrefix.writes (w.ptr+2) (copied d).length ⊆ writes w (headWords .root d).length := by
      exact Finset.union_subset_union_right (Finset.Ico_subset_Ico (by omega) (by omega))
    refine ⟨u,_,path.seq tail,by omega,(fr.mono inc).trans (cf.mono sub),?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact (cf _ (by simp [RootPrefix.writes,Copy.regs,show ctl=256 from rfl]; omega)).trans tag
      | succ i =>
        have ix : i < (headWords .root d).length := by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using hi
        have word := words i ix
        change u (w.ptr+1+(i+1))=(headWords .root d)[i]'ix
        rw [show w.ptr+1+(i+1)=w.ptr+2+i by omega]
        simpa [u,Finsupp.update_apply,show ctl=256 from rfl,show w.ptr+2+i≠256 by omega] using (show z (w.ptr+2+i)=(headWords .root d)[i]'ix from word)
    · rw [len]; simpa [u,Finsupp.update_apply,show ctl=256 from rfl,Nat.add_assoc] using endp

end LinftySVP.Layered.Main.Impl.Grid.PublishPrefix
