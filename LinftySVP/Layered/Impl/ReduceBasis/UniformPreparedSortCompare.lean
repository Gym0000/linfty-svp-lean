import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Sort (Cursors Record atRecord lp rp wp left right sidePtr sideIndex firstIndex)
set_option linter.unusedSimpArgs false

theorem sideRun {w : Window} {m : Memory} {p l r q T X W : ℕ} {key : Sort.Key}
    (side : Bool) (h : Cursors m p l r q) (ph : 257<p) (qh : 257<q) (cap : q+3≤T)
    (endAt : atRecord p (firstIndex side l r)+3≤T) (aw : T.size≤X) (kw : W≤X) (ok : KeyOK W X key)
    (data : Record m (atRecord p (firstIndex side l r)) key)
    (sep : atRecord p (firstIndex side l r)+3≤q ∨ q+3≤atRecord p (firstIndex side l r))
    (top : T≤w.hi) (wide : X≤(w.env 0).width) :
    ∃ v k, Steps w (if side then Sort.copyL else Sort.copyR) m v k := by
  let i := firstIndex side l r
  have ix : m (sideIndex side).val=(i:ℤ) := by cases side <;> first | exact h.l | exact h.r
  obtain ⟨a,k,addr,_,ma,ptr⟩ := recordAddressIn (sidePtr side) Sort.src (sideIndex side) p i T X (by decide)
    (by cases side <;> decide) (by omega) (by dsimp [i]; omega) aw w ⟨top,wide⟩ m ⟨h.source,ix⟩
  have ha := h.keep ma (by cases side <;> decide)
  have data' := data.bank (by dsimp [atRecord]; omega) ma (by cases side <;> decide)
  have idx : a (sideIndex side).val=(i:ℤ) := by cases side <;> first | exact ha.l | exact ha.r
  have li : i≤T := by change p+3*i+3≤T at endAt; omega
  obtain ⟨u,j,copy⟩ := transferRun (sidePtr side) (sideIndex side) key (by cases side <;> decide) (by cases side <;> decide)
    (by dsimp [atRecord]; omega) qh sep endAt cap li aw kw ok top wide ptr ha.dest idx ha.constants data'
  exact ⟨_,_,by cases side <;> exact addr.seq copy⟩

theorem competeRun {w : Window} {m : Memory} {p l r q T X W : ℕ} {x y : Sort.Key}
    (h : Cursors m p l r q) (ph : 257<p) (qh : 257<q) (outEnd : q+3≤T)
    (lEnd : atRecord p l+3≤T) (rEnd : atRecord p r+3≤T) (aw : T.size≤X) (wx : 2*W+1≤X)
    (xx : KeyOK W X x) (yy : KeyOK W X y) (xr : Record m (atRecord p l) x) (yr : Record m (atRecord p r) y)
    (ls : atRecord p l+3≤q ∨ q+3≤atRecord p l) (rs : atRecord p r+3≤q ∨ q+3≤atRecord p r)
    (top : T≤w.hi) (wide : X≤(w.env 0).width) : ∃ u k, Steps w Sort.compete m u k := by
  obtain ⟨cap,wl⟩ : 257≤T ∧ W≤X := by omega
  have lhigh : 257<atRecord p l := by dsimp [atRecord]; omega
  have rhigh : 257<atRecord p r := by dsimp [atRecord]; omega
  obtain ⟨a,ka,al,_,ma,lpA⟩ := recordAddressIn lp Sort.src left p l T X (by decide) (by decide) cap (by omega) aw
    w ⟨top,wide⟩ m ⟨h.source,h.l⟩
  have ha := h.keep ma (by decide)
  obtain ⟨b,kb,ar,_,ab,rpB⟩ := recordAddressIn rp Sort.src right p r T X (by decide) (by decide) cap (by omega) aw
    w ⟨top,wide⟩ a ⟨ha.source,ha.r⟩
  let A : Finset ℕ := {48,221,222}
  have mb : SameOutside A m b := (ma.mono (by decide)).trans (ab.mono (by decide))
  have hb := h.keep mb (by decide)
  have bx := xr.bank lhigh mb (by decide)
  have by' := yr.bank rhigh mb (by decide)
  have lpB := (ab lp.val (by decide)).trans lpA
  let c₁ := evalBlock (qread 94 lp) b
  have sx := readPairSafe 94 lp _ T X x.1 lhigh (by omega) (by decide) (by decide) aw (MV.width_mono xx.1 wl)
    w top wide b lpB hb.constants.2.1 bx.value
  obtain ⟨bc₁,qx⟩ := Sort.fetch_score 94 lp b _ x.1 lhigh (by decide) lpB (by decide) (by decide) hb.constants.2.1 bx.value
  have ry := by'.bank rhigh bc₁ (by decide)
  have sy := readPairSafe 96 rp _ T X y.1 rhigh (by omega) (by decide) (by decide) aw (MV.width_mono yy.1 wl)
    w top wide c₁ ((bc₁ _ (by decide)).trans rpB) ((bc₁ _ (by decide)).trans hb.constants.2.1) ry.value
  obtain ⟨c₁c,qy⟩ := Sort.fetch_score 96 rp c₁ _ y.1 rhigh (by decide) ((bc₁ _ (by decide)).trans rpB)
    (by decide) (by decide) ((bc₁ _ (by decide)).trans hb.constants.2.1) ry.value
  let c := evalBlock (qread 96 rp) c₁
  have first : Steps w (block (qread 94 lp++qread 96 rp)) b c 6 := by
    have st := Steps.block _ (safeAppend _ _ sx sy)
    rw [show (qread 94 lp++qread 96 rp).length = 6 from rfl,eval_append] at st
    exact st
  have bc : SameOutside ({48,94,95,96,97}:Finset ℕ) b c := (bc₁.mono (by decide)).trans (c₁c.mono (by decide))
  have qxc := keepPair c₁c (by decide) (by decide) qx
  have xs : c 94=x.1.num := qxc.num
  have xd : c 95=(x.1.den:ℤ) := qxc.den
  have ys : c 96=y.1.num := qy.num
  have yd : c 97=(y.1.den:ℤ) := qy.den
  let os : Ops := [.mul addr 96 95,.mul aux 94 97,.sub flag aux addr]
  let e := evalBlock os c
  have ce := evalBlock_frame (ops := os) (m := c) (d := ({47,48,49}:Finset ℕ)) (by
    simp [os,addr,aux,flag,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have xy : bits (x.1.num*(y.1.den:ℤ))≤2*W := (Random.bits_mul_le ..).trans (by have := xx.1.num; have := yy.1.den; omega)
  have yx : bits (y.1.num*(x.1.den:ℤ))≤2*W := (Random.bits_mul_le ..).trans (by have := yy.1.num; have := xx.1.den; omega)
  have testSafe : safeBlock w os c := by
    have hx := MV.width_mono xx.1 (wl.trans wide)
    have hy := MV.width_mono yy.1 (wl.trans wide)
    have sw : 2*W≤(w.env 0).width := (by omega : 2*W≤X).trans wide
    simp [os,addr,aux,flag,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,xs,xd,ys,yd,hx.num,hy.num,show addressBits x.1.den≤_ from hx.den,
      show addressBits y.1.den≤_ from hy.den,xy.trans sw,yx.trans sw] <;> omega
  have cond : e flag.val=x.1.num*(y.1.den:ℤ)-y.1.num*(x.1.den:ℤ) := by
    simp [e,os,addr,aux,flag,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xs,xd,ys,yd]
  have condW := (Random.bits_sub_le _ _ xy yx).trans (wx.trans wide)
  let E : Finset ℕ := A ∪ ({48,94,95,96,97}:Finset ℕ) ∪ {47,48,49}
  have me : SameOutside E m e := ((mb.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide))
  have he := h.keep me (by decide)
  have go : ∃ v k, Steps w (.ifPos flag (Sort.transfer rp right) (Sort.transfer lp left)) e v k := by
    by_cases on : 0<e flag.val
    · obtain ⟨u,k,copy⟩ := transferRun rp right y (by decide) (by decide) rhigh qh rs rEnd outEnd
        (by dsimp [atRecord] at rEnd; omega) aw wl yy top wide ((ce _ (by decide)).trans ((bc _ (by decide)).trans rpB))
        he.dest he.r he.constants (yr.bank rhigh me (by decide))
      exact ⟨_,_,Steps.ifTrue on (cap.trans top) (cond ▸ condW) copy⟩
    · obtain ⟨u,k,copy⟩ := transferRun lp left x (by decide) (by decide) lhigh qh ls lEnd outEnd
        (by dsimp [atRecord] at lEnd; omega) aw wl xx top wide ((ce _ (by decide)).trans ((bc _ (by decide)).trans lpB))
        he.dest he.l he.constants (xr.bank lhigh me (by decide))
      exact ⟨_,_,Steps.ifFalse on (cap.trans top) (cond ▸ condW) copy⟩
  obtain ⟨u,k,choice⟩ := go
  exact ⟨_,_,al.seq (ar.seq (first.seq (((Steps.block os testSafe).seq choice).seq (Steps.skip _ _))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
