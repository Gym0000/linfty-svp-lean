import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickPrice
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPick
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Selection
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformPreparedPick (Bounded)
set_option linter.unusedSimpArgs false

private def testOps : Ops := [.mul addr metric (Pick.best+1),.mul aux Pick.best (metric+1),.sub flag aux addr]
private def testArgs (q b : ℚ) : List (ℕ × ℤ) := [(108,q.num),(109,q.den),(144,b.num),(145,b.den)]
private def difference (q b : ℚ) : ℤ := b.num*(q.den:ℤ)-q.num*(b.den:ℤ)

noncomputable def chooseWords {d} (old : Pick.Acc d) (q : ℚ) :=
  max (UniformPreparedScore.wq q) (match old with
    | none => 0
    | some (b,_) => max (blockWords testOps (testArgs q b)) (bits (difference q b)))

private theorem takeRun {win : Window} {v : Memory} {c T X : ℕ} (q : ℚ) (pos : c≤T) (aw : T.size≤X)
    (words : UniformPreparedScore.wq q≤X) (top : 257≤win.hi) (wide : X≤(win.env 0).width)
    (cand : v 147=(c:ℤ)) (value : Rational.Pair v 108 q) (zeroV : v 44=0) :
    ∃ u k, Steps win Pick.take v u k := by
  let os := qmov Pick.best metric ++ [mov Pick.winner Pick.candidate]
  have qq := UniformPreparedScore.width_of q words
  have dd : addressBits q.den≤(win.env 0).width := qq.den.trans wide
  have z : bits (0:ℤ)≤(win.env 0).width := Nat.zero_le _
  have safe : safeBlock win os v := by
    simp [os,qmov,mov,zero,Pick.best,Pick.winner,Pick.candidate,metric,safeBlock,safeOp,Named.Op.lower,bank,
      Op.instruction,memoryAddresses,operands,Op.eval,Finsupp.update_apply,cand,zeroV,value.num,(value.den),
      (qq.num.trans wide),dd,z,show addressBits c≤_ from Sorting.word aw wide _ pos] <;> omega
  exact ⟨_,_,Steps.block os safe⟩

theorem choiceRun {d vp n c T X : ℕ} {w : Window} {v : Memory} (old : Pick.Acc d) (q : ℚ)
    (prior : Pick.Chosen v old) (bounded : Bounded vp d n v) (cand : v 147=(c:ℤ))
    (value : Rational.Pair v 108 q) (zeroV : v 44=0)
    (endAt : vp+n*d≤T) (fitsC : c≤T) (aw : T.size≤X) (words : chooseWords old q≤X)
    (cap : 257≤w.hi) (wide : X≤(w.env 0).width) : ∃ u k, Steps w Pick.choose v u k := by
  have qW : UniformPreparedScore.wq q≤X := (le_max_left ..).trans words
  have winnerW : bits (v Pick.winner.val)≤(w.env 0).width := by
    rcases bounded with h|⟨i,lt,atI⟩
    · change v Pick.winner.val=0 at h; rw [h]; exact Nat.zero_le _
    · have bound := Nat.mul_le_mul_right d lt.le
      change v Pick.winner.val=↑(vp+i*d) at atI
      rw [atI]; exact Sorting.word aw wide _ (by omega)
  cases old with
  | none =>
    obtain ⟨a,k,go⟩ := takeRun q fitsC aw qW cap wide cand value zeroV
    exact ⟨_,_,Steps.ifFalse (by change ¬0<v Pick.winner.val; rw [prior]; decide) cap winnerW go⟩
  | some pair =>
    obtain ⟨b,z⟩ := pair
    obtain ⟨old,p,hp,win,buf⟩ := prior
    change max (UniformPreparedScore.wq q) (max (blockWords testOps (testArgs q b)) (bits (difference q b)))≤X at words
    let a := evalBlock testOps v
    have chk : (UniformVEnum.Scalar.check (block testOps) (registerKeys (testArgs q b))).isSome=true := by
      rw [show registerKeys (testArgs q b)={108,109,144,145} from rfl]; decide
    have od : v 145=(b.den:ℤ) := old.den
    have nd : v 109=(q.den:ℤ) := value.den
    have onum : v 144=b.num := old.num
    have pins : ∀ k∈testArgs q b, v k.1=k.2 := by
      simp only [testArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨value.num, nd, onum, od⟩
    have test := scalarBlockRun testOps _ v chk (by simp [testOps,Named.Op.lower]) pins w cap
      ((by omega : blockWords testOps (testArgs q b)≤X).trans wide)
    have testW : bits (difference q b)≤(w.env 0).width := (by omega : bits (difference q b)≤X).trans wide
    have fr : SameOutside ({47,48,49}:Finset ℕ) v a := evalBlock_frame (by
      simp [testOps,addr,aux,flag,metric,Pick.best,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have condition : a flag.val=difference q b := by
      simp [a,testOps,addr,aux,flag,metric,Pick.best,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        value.num,nd,onum,od,difference]
    have go : ∃ u k, Steps w (.ifPos flag Pick.take .skip) a u k := by
      by_cases hit : 0<a flag.val
      · obtain ⟨u,k,copy⟩ := takeRun q fitsC aw qW cap wide ((fr _ (by decide)).trans cand)
          (keepPair fr (by decide) (by decide) value) ((fr _ (by decide)).trans zeroV)
        exact ⟨_,_,Steps.ifTrue hit cap (condition ▸ testW) copy⟩
      · exact ⟨_,_,Steps.ifFalse hit cap (condition ▸ testW) (Steps.skip _ _)⟩
    obtain ⟨u,k,branch⟩ := go
    exact ⟨_,_,Steps.ifTrue (by (rw [win]; exact_mod_cast (show 0<p by omega))) cap winnerW (test.seq branch)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Selection
