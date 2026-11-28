import LinftySVP.Layered.Impl.Leaf.Retry

/-! Keep the measured input size and computed height from the retry setup. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.RetryData

open Algorithm Structured Model Kit Prime.Prepare Retry
open Implementation.ClosureThreshold (attempts_eq calls)
open private fits stage_path finish_path Header Header.dim Header.one Header.two Header.zero Header.size Header.endpoint Header.keep from LinftySVP.Layered.Impl.Leaf.Retry

theorem path {w : Window} {a : Input} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (p : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (dim : m 27 = a.n) (width : stdWidth a ≤ w.width) :
    ∃ u k, Steps w Retry.code m u k ∧ k ≤ stepBound a ∧ SameOutside writes m u ∧
      u 32 = attempts a.n a.S ∧ u 74 = N a.n ∧ u 172 = a.S ∧ u 8 = h a.n := by
  have spend := fits a width
  have wordS : a.S ≤ (w.env 0).width := by
    have h : a.S ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
    exact h.trans spend.1
  have low := w.above
  have upper := p.room
  have cap : 256 < w.hi := by omega
  have B : Budget.Fit w a.n a.S := fun _ h => Budget.word a width h
  obtain ⟨v,i,measured,im,vm,S⟩ := InputSize.path p dim wordS
  obtain ⟨header,vh,head⟩ := stage_path ((vm 27 (by decide)).trans dim) S cap
    (Budget.wordAt B 10) (Budget.wordAt B 11)
  obtain ⟨x,j,prec,bj,px,height,nodes⟩ := precision_path a.n a.valid.1 _ cap (depth_fits a width)
    (Header.dim head) (Header.zero head) (Header.one head) (Header.two head)
  have xh := Header.keep head px (by decide)
  obtain ⟨y,k,intensity,bk,py,three,N⟩ := intensity_path a.n x cap (intensity_fits a width)
    (Header.dim xh) height (Header.zero xh) (Header.one xh) (Header.two xh)
  have yh := Header.keep xh py (by decide)
  have bb : Budget.Registers a.n a.S 0 y :=
    ⟨(Header.zero yh),(Header.one yh),(Header.two yh),(Header.dim yh),(Header.size yh),(py 8 (by decide)).trans height,(Header.endpoint yh),
      (py 80 (by decide)).trans nodes,three,N⟩
  obtain ⟨z,l,fee,bl,zf,out⟩ := Budget.call_path y bb cap B
  have zh := Header.keep yh zf (by decide)
  have Ni := (zf 85 (by decide)).trans N
  have word : bits ((Nat.clog 2 (calls a.n a.S)+a.n+20 : ℕ) : ℤ) ≤ (w.env 0).width := by
    rw [← attempts_eq]; exact spend.2
  obtain ⟨last,lf,retry,intens⟩ := finish_path zh out Ni cap word (Budget.wordAt B 28)
  refine ⟨_,i+(6+(j+(k+(l+4)))),measured.seq (header.seq (prec.seq (intensity.seq (fee.seq last)))),?_,?_,?_,intens,?_,?_⟩
  · unfold stepBound
    change l ≤ 9*(8*h a.n).size+5*Nat.clog 2 (calls a.n a.S)+250 at bl
    omega
  · exact (((((vm.mono (by decide : InputSize.writes ⊆ writes)).trans (vh.mono (by decide))).trans
      (px.mono (by decide))).trans (py.mono (by decide))).trans (zf.mono (by decide))).trans (lf.mono (by decide))
  · exact retry.trans (congrArg (fun k : ℕ => (k : ℤ)) (attempts_eq a.n a.S).symm)

  · exact (lf 172 (by decide)).trans
      ((zf 172 (by decide)).trans ((py 172 (by decide)).trans ((px 172 (by decide)).trans ((vh 172 (by decide)).trans S))))
  · exact (lf 8 (by decide)).trans ((zf 8 (by decide)).trans ((py 8 (by decide)).trans height))

end LinftySVP.Layered.Main.Impl.Leaf.RetryData
