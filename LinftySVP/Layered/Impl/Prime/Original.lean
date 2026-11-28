import LinftySVP.Layered.Impl.Prime.BirdOuter
import LinftySVP.Layered.Impl.Prime.EndpointWidth
import LinftySVP.Layered.Impl.Prime.Counts
import LinftySVP.Layered.Impl.Prime.PrepFee
import LinftySVP.Layered.Impl.Prime.Entry

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit Prepare

private def scalarCells := precisionCells ∪ endpointCells ∪ intensityCells ∪ Budget.cells

private structure Header (a : Input) (ell : ℚ) (w : Window) (m : Memory) : Prop extends ReadResult a ell m where
  determinant : m 63 = (↑(integers a.B).det.natAbs : ℤ)
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi

private theorem Header.keep {a ell w m u} (h : Header a ell w m) (frame : SameOutside scalarCells m u) :
    Header a ell w u :=
  ⟨⟨(frame _ (by decide)).trans h.one,(frame _ (by decide)).trans h.two,(frame _ (by decide)).trans h.zero,
    (frame _ (by decide)).trans h.dim,(frame _ (by decide)).trans h.inputSize,(frame _ (by decide)).trans h.dimSq,
    (frame _ (by decide)).trans h.product,(frame _ (by decide)).trans h.scaleNum,(frame _ (by decide)).trans h.scaleDen⟩,
    (frame _ (by decide)).trans h.determinant,(frame _ (by decide)).trans h.base,
    (frame _ (by decide)).trans h.brk,(frame _ (by decide)).trans h.top⟩

private def beforeBudget := [precision,endpoint,intensity]

private theorem initial_scalars (a : Input) (ell : ℚ) (w : Window) (m : Memory) (header : Header a ell w m)
    (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload)
    (words : (Request.prime (a := a) ell).widthOK) :
    ∃ y k, Steps w (sequence beforeBudget) m y k ∧
      k ≤ (7*computedDepth a.n+5*h a.n+160)+(18*a.n.size+9*(4*h a.n).size+45)+200*(a.n+h a.n+1) ∧
      SameOutside scalarCells m y ∧ Header a ell w y ∧ Budget.Registers a.n a.S (primeSearchLower a.B ell) y := by
  let Y := primeSearchLower a.B ell
  have room : 256 < w.hi := by have := w.above; have := fit.1; omega
  have gain := fit.2
  obtain ⟨v,j,prec,bj,fv,hv,Qv⟩ := precision_path a.n a.valid.1 m room (depth_fits a gain)
    header.dim header.zero header.one header.two
  have fv' : SameOutside scalarCells m v := fv.mono (by decide)
  have vhead := header.keep fv'
  have pos := Rat.num_pos.mpr (scaleGrid_positive a.B a.valid.1 a.valid.2 he)
  have factors : (inputFactors a ell).Registers v :=
    ⟨vhead.zero,vhead.one,vhead.two,vhead.dim,hv,vhead.determinant,vhead.product,
      vhead.scaleNum.trans (Int.natAbs_of_nonneg pos.le).symm,vhead.scaleDen⟩
  obtain ⟨x,k,rY,bk,kx,xy⟩ := endpoint_for_input a ell w he room gain words v factors
  have fx := fv'.trans (kx.mono (by decide))
  have xhead := header.keep fx
  have Hx := (kx 8 (by decide)).trans hv
  obtain ⟨y,i,ip,bi,ky,three,lN⟩ := intensity_path a.n x room (intensity_fits a gain) xhead.dim Hx
    xhead.zero xhead.one xhead.two
  have fy := fx.trans (ky.mono (by decide))
  have yh := header.keep fy
  have cfg : Budget.Registers a.n a.S Y y := ⟨yh.zero,yh.one,yh.two,yh.dim,yh.inputSize,(ky 8 (by decide)).trans Hx,
    (ky 10 (by decide)).trans xy,(ky 80 (by decide)).trans ((kx 80 (by decide)).trans Qv),three,lN⟩
  exact ⟨y,_,prec.seq (rY.seq (ip.seq (Steps.skip w y))),by omega,fy,yh,cfg⟩

private theorem last_budget {w n S Y R T} (lim : SearchLimits w n S Y R T) (m : Memory)
    (cfg : Budget.Registers n S Y m) (W : Budget.Fit w n S) (Tdef : T = primeTrials n Y)
    (Rdef : R = mrRounds n T) (retry : bits (attempts n S : ℤ) ≤ (w.env 0).width) :
    ∃ u t, Steps w budgets m u t ∧
      t ≤ 9*(8*h n).size+5*Nat.clog 2 (Budget.Th.calls n S)+5*(2*Y).size+5*T.size+282 ∧
      SameOutside scalarCells m u ∧ Prepared Y T R (attempts n S) u ∧ u 0=m 0 ∧ u 1=m 1 ∧ u 2=m 2 := by
  obtain ⟨u,k,p,b,f,out⟩ := Budget.budget_path lim m cfg W Tdef Rdef retry
  exact ⟨u,k,p,b,f.mono (by decide),out,f _ (by decide),f _ (by decide),f _ (by decide)⟩

private theorem cast_word (v k : ℕ) (h : addressBits v ≤ k) : bits (v : ℤ) ≤ k := h

private theorem threshold_payload (a : Input) : Implementation.ClosureThreshold.width a.n a.S ≤ payloadBits a := by
  unfold payloadBits bootstrapBits; omega

private theorem window_word (w : Window) : w.width ≤ (w.env 0).width := by
  simp [Window.env]; omega

private theorem retries_fit (a : Input) (w : Window) (gain : stdWidth a ≤ w.width) :
    bits (attempts a.n a.S : ℤ) ≤ (w.env 0).width :=
  cast_word (attempts a.n a.S) _ ((Implementation.ClosureThreshold.attempts_width a.n a.S).trans
    ((threshold_payload a).trans ((payload_fits_word a).trans (gain.trans (window_word w)))))

private theorem budget_input (a : Input) (ell : ℚ) (w : Window) (m : Memory) (header : Header a ell w m)
    (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload)
    (cfg : Budget.Registers a.n a.S (primeSearchLower a.B ell) m) :
    let Y := primeSearchLower a.B ell
    let T := primeTrials a.n Y
    ∃ u t, Steps w budgets m u t ∧ t ≤ 9*(8*h a.n).size+5*Nat.clog 2 (Budget.Th.calls a.n a.S)+
      5*(2*Y).size+5*T.size+282 ∧ SameOutside scalarCells m u ∧ CoreEntry a ell w u := by
  have W : Budget.Fit w a.n a.S := fun _ h => Budget.word a fit.2 h
  obtain ⟨u,t,path,bound,frame,pre,br,breakReg,top⟩ := last_budget (SearchLimits.ofInput a ell w he fit) m cfg W rfl rfl
    (retries_fit a w fit.2)
  exact ⟨u,t,path,bound,frame,pre,br.trans header.base,breakReg.trans header.brk,top.trans header.top⟩

private theorem scalar_paths (a : Input) (ell : ℚ) (w : Window) (m : Memory) (header : Header a ell w m)
    (he : ell ∈ scaleGrid a.B a.valid.1)
    (fit : sized w a (Request.prime (a := a) ell).levels (Request.prime (a := a) ell).payload)
    (words : (Request.prime (a := a) ell).widthOK) :
    let Y := primeSearchLower a.B ell
    let T := primeTrials a.n Y
    ∃ u k, Steps w (sequence [precision,endpoint,intensity,budgets]) m u k ∧
      k ≤ (7*computedDepth a.n+5*h a.n+160)+(18*a.n.size+9*(4*h a.n).size+45)+
        200*(a.n+h a.n+1)+(9*(8*h a.n).size+5*Nat.clog 2 (Budget.Th.calls a.n a.S)+5*(2*Y).size+5*T.size+282) ∧
      SameOutside scalarCells m u ∧ CoreEntry a ell w u := by
  obtain ⟨v,k,first,bk,kv,vh,regs⟩ := initial_scalars a ell w m header he fit words
  obtain ⟨u,j,last,bj,ku,ret⟩ := budget_input a ell w v vh he fit regs
  exact ⟨u,_,join_sequence (xs := beforeBudget) (ys := [budgets]) first (last.seq (Steps.skip w u)),
    Nat.add_le_add bk (by simpa only [Nat.add_zero] using bj),kv.trans ku,ret⟩

/-- The deterministic prefix starts with the original request packet. Its
matrices come from that packet. The four search parameters are established
at their physical registers, with the same frame and charged execution. -/
theorem preparation_paths (a : Input) (ell : ℚ) (w : Window) (he : ell ∈ scaleGrid a.B a.valid.1)
    (words : (Request.prime (a := a) ell).widthOK) : PreparationPaths a ell w := by
  intro m pre
  have fit := pre.choose_spec.1
  have cap := (original_input a ell w m pre).capacity
  obtain ⟨v,i,matrix,ib,k₀,bank⟩ := matrix_prefix m pre words
  obtain ⟨x,j,det,jb,k₁,read,val,base,brk,top⟩ := Bird.determinant_execution a ell w v bank cap fit.2
  have header : Header a ell w x :=
    ⟨read,val,base.trans bank.base,brk.trans bank.brkReg,top.trans bank.top⟩
  obtain ⟨u,k,scalar,kb,k₂,out⟩ := scalar_paths a ell w x header he fit words
  have path := associate (matrix.seq (det.seq scalar))
  have fee := preparation_fee a ell he
  change 2*(70*(a.S+a.n*a.n+1)+100*(a.n+1)^4+(7*computedDepth a.n+5*h a.n+160)+
    (18*a.n.size+9*(4*h a.n).size+45)+200*(a.n+h a.n+1)+
    (9*(8*h a.n).size+5*Nat.clog 2 (Budget.Th.calls a.n a.S)+5*(2*primeSearchLower a.B ell).size+
      5*(primeTrials a.n (primeSearchLower a.B ell)).size+282)) ≤ overhead a.n a.S at fee
  have noExtra : scalarCells ⊆ footprint w :=
    (by decide : scalarCells ⊆ Finset.range 258).trans (Finset.subset_union_left ..)
  exact ⟨u,_,path,by omega,(k₀.trans k₁).trans (k₂.mono noExtra),out⟩

end LinftySVP.Layered.Main.Impl.Prime
