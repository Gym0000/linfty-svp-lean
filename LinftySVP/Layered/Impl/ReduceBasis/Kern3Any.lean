import LinftySVP.Layered.Impl.ReduceBasis.Kern4LLL

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open SlideMemory (reg basis change)

theorem lllRegsP_any (w : Window) {m d : ℕ} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (funds : SlideLLL.Numerical hp B) (start : StartWidths w.hi (w.env 0).width p m d B)
    (visits : VisitBounds (w.env 0).width B) :
    Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
        change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work :=
  Kern4.lllRegsP_any₃ w B p hp funds
    ⟨⟨start.room,start.address,start.rows,start.gram,start.operands,start.denominator,start.potential,
      start.product,start.initial,start.ledger⟩,(Nat.size_le_size start.fuel).trans start.address⟩
    fun n A U ops pk v => let c := visits n A U ops pk v; ⟨⟨_,c.1.gram,c.1.operands,c.1.lovasz⟩,c.2⟩

theorem lllRegsP_of_widths (w : Window) {m d : ℕ} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (funds : SlideLLL.Numerical hp B) (hd : 0<d) (start : StartWidths w.hi (w.env 0).width p m d B)
    (visits : VisitBounds (w.env 0).width B) :
    Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
        change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work :=
  lllRegsP_any w B p hp funds start visits

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
