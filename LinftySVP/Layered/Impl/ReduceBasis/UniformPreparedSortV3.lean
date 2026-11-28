import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortPass
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterSort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
open Algorithm Structured Kit ArrayKernel MV MV.Sort
set_option linter.unusedSimpArgs false

theorem keysPaired {W X : ℕ} (rs : List (List Key)) (keys : KeysOK W X rs.flatten) :
    KeysOK W X (mergeRuns rs).flatten := by
  match rs with
  | [] => exact keys
  | [x] => exact keys
  | x::y::rs =>
    intro k hk
    rcases List.mem_append.mp hk with mem | mem
    · rcases List.mem_merge.mp mem with ha | hb
      · exact keys k (by simp [ha])
      · exact keys k (by simp [hb])
    · exact keysPaired rs (fun k h => keys k (by simp [h])) k mem

theorem passesRun {win : Window} {p q n' T X W} (limits : Room p q n' T X W) (w : ℕ) (pos : 0<w) (rs : List (List Key)) (v : Memory)
    (proper : Proper w rs) (size : rs.flatten.length=n') (srcBuf : Buffer v p rs.flatten) (h : PassAt v p q n' w) (wt : w≤T)
    (keys : KeysOK W X rs.flatten) (top : T≤win.hi) (wide : X≤(win.env 0).width) :
    ∃ u k, Steps win (.whilePos passing pass) v u k := by
  let lay := limits.layout
  have big := limits.source
  have high := lay.sourceHigh
  have cap : 257≤win.hi := by omega
  have guardW : bits (v passing.val)≤(win.env 0).width := by
    rw [h.passing]
    exact (Nat.size_le_size (by omega : ((n':ℤ)-w).natAbs≤T)).trans (limits.address.trans wide)
  by_cases active : w<n'
  · obtain ⟨b,step,vb,out,shape⟩ := pass_path lay rs h proper size srcBuf
    obtain ⟨b0,k,run⟩ := passRun limits rs h proper size srcBuf active.le keys top wide
    have beq : b0=b := step.memory run
    subst b0
    let e := b.update ctl 1
    have reset : SameOutside {ctl} b e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have head : PassAt e q p n' (w+w) := ⟨(reset _ (by decide)).trans shape.src,(reset _ (by decide)).trans shape.dst,
      (reset _ (by decide)).trans shape.n,(reset _ (by decide)).trans shape.span,(reset _ (by decide)).trans shape.passing,
      local_literals (reset.mono (by decide : ({ctl} : Finset ℕ)⊆locals 207)) shape.lit⟩
    have data := out.keep reset (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.destHigh; change i∉({256} : Finset ℕ); simp; omega)
    obtain ⟨u,j,tail⟩ := passesRun limits.flip (w+w) (by omega) (mergeRuns rs) e (Proper.paired rs proper)
      ((mergeRuns_length rs).trans size) data head (by omega) (keysPaired rs keys) top wide
    exact ⟨_,_,Steps.whileMore (by rw [h.passing]; omega) cap guardW run tail⟩
  · exact ⟨_,_,Steps.whileDone (by rw [h.passing]; omega) cap guardW⟩
termination_by n'-w
decreasing_by omega

def sortSteps (n : ℕ) := 5+(13+63*n)*n.size

theorem sortIn {p q T X W : ℕ} (xs : List Key) (limits : Room p q xs.length T X W) (keys : KeysOK W X xs) :
    FragmentIn Sort.code (sortWrites p q xs.length) (fun v => v src.val=(p:ℤ) ∧ v dst.val=(q:ℤ) ∧
      v n.val=(xs.length:ℤ) ∧ Literals v ∧ Buffer v p xs) (fun u => Returned u p q (xs.mergeSort order))
      ⟨sortSteps xs.length,T,X⟩ := by
  apply runWithSpec (fun v ⟨src,dst,num,lit,input⟩ => code_path xs limits.layout v src dst num lit input)
  rintro win fit v ⟨srcPtr,dstPtr,len,lit,input⟩
  have top := fit.1
  have wide : X≤(win.env 0).width := fit.2
  let lay := limits.layout
  have big := limits.source
  have high := lay.sourceHigh
  change T≤win.hi at top
  let os : Ops := [.const span 1,.sub passing n span]
  let b := evalBlock os v
  have vb := evalBlock_frame (ops := os) (m := v) (d := ({211,225} : Finset ℕ)) (by
    simp [os,span,passing,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have nV : v 206=(xs.length : ℤ) := len
  have start : b span.val=1 ∧ b passing.val=(xs.length : ℤ)-1 := by
    simp [b,os,span,passing,n,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nV]
  have prep : PassAt b p q xs.length 1 := ⟨(vb _ (by decide)).trans srcPtr,(vb _ (by decide)).trans dstPtr,
    (vb _ (by decide)).trans len,start.1,start.2,local_literals (vb.mono (by decide : ({211,225} : Finset ℕ)⊆locals 226)) lit⟩
  have data := input.keep vb (by intro i hi; have := (Finset.mem_Ico.mp hi).1; have := lay.sourceHigh; simp; omega)
  have safe : safeBlock win os v := by
    simp [os,span,passing,n,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,nV,show addressBits xs.length≤_ from word limits.address wide _ (by omega),
      show bits (1:ℤ)≤_ from word limits.address wide 1 (by omega)] <;> omega
  obtain ⟨u,k,loop⟩ := passesRun limits 1 (by decide) (singles xs) b (singles_proper xs) (by simp)
    (by simpa using data) prep (by omega) (by simpa using keys) top wide
  have path : Steps win Sort.code v u (2+(k+0)) := (Steps.block os safe).seq (loop.seq (Steps.skip _ _))
  have fee := code_count xs lay v srcPtr dstPtr len lit input
  rw [Executed.of_steps path] at fee
  exact ⟨_,_,path,fee⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
