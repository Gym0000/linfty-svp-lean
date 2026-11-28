import LinftySVP.Layered.Impl.Build.RawParts

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Raw
open Algorithm Structured Model Kit Compose
open scoped Classical

def armBound (x : Ctx) (B : ℕ) := prepBound x+(B+recvBound x)
def bodyBound (x : Ctx) (B : ℕ) := unit x+((6+armBound x B)+0)

private theorem installed_call {s : Image} {x : Ctx} {σ : Node x.a.n} (site : Site)
    {α : Type} (enc : α → List ℤ) (allowed : α → Prop) {B : ℕ}
    (child : Fuel.WireRun s x site (siteWords x σ) enc allowed B)
    (prep : s.prepare site = preparePacket)
    (receive : ∀ m y, allowed y → FrameAt x σ m → Back x (enc y) m →
      ∃ v j, Steps x.w (s.receive site) m v j ∧ j ≤ recvBound x ∧ Fuel.Lower (FrameAt x) σ v)
    (t : State) (live : t.halted = false) (f : FrameAt x σ t.mem) :
    Bounded Main.ctl (lowered (s.invoke site (s.text site.child))) t (armBound x B) (Fuel.Lower (FrameAt x) σ) := by
  obtain ⟨u,k,run,paid,fr,stage⟩ := prepare f
  unfold Image.invoke
  rw [prep]
  apply Bounded.seq (Bounded.path t live run paid (P := fun m => m = u) rfl)
  intro a alive e
  apply Bounded.seq (child a alive (e ▸ stage))
  rintro b bl ⟨y,allowed,ret⟩
  rw [e] at ret
  have frame : FrameAt x σ b.mem := ⟨fr.1.keep ret.same (ret.base.trans stage.base.symm)
    (ret.brkReg.trans stage.brkReg.symm) (ret.top.trans stage.top.symm),fr.2⟩
  obtain ⟨v,j,path,le,lower⟩ := receive b.mem y allowed frame
    ⟨ret.base,ret.brkReg,ret.top,ret.brk,ret.room,ret.head,ret.word⟩
  exact Bounded.path b bl path le lower

private theorem arms {x : Ctx} {s : Image} (own : Installed s) (calls : ChildRuns s x) (σ : Node x.a.n)
    (t : State) (live : t.halted = false) (frame : FrameAt x σ t.mem) :
    match σ.top with
    | .leaf => Bounded Main.ctl (lowered (s.invoke .leaf s.leafText)) t (armBound x calls.bound) (Fuel.Lower (FrameAt x) σ)
    | .fresh => Bounded Main.ctl (lowered (s.invoke .offset (s.part .grid))) t (armBound x calls.bound) (Fuel.Lower (FrameAt x) σ)
    | .merge .. => Bounded Main.ctl (lowered (s.invoke .merge s.mergeText)) t (armBound x calls.bound) (Fuel.Lower (FrameAt x) σ) := by
  cases top : σ.top with
  | fresh =>
    apply installed_call .offset (answerWords wordsV) (OffsetReturn x σ) _ own.prepOffset _ t live frame
    · simpa only [siteWords,top] using calls.offset σ frame.1.valid frame.2 top
    · intro m y h fr ret
      rw [own.recvOffset]
      exact offset top fr y h ret
  | leaf =>
    apply installed_call .leaf (answerWords listWords) (ListsReturn x (Model.leaf x.a.S x.d σ.c)) _ own.prepLeaf _ t live frame
    · simpa only [siteWords,top] using calls.leaf σ frame.1.valid frame.2 top
    · intro m y h fr ret
      rw [own.recvLeaf]
      exact lists (by simp [top]) fr y (fun ys he => leaf_result x σ fr.1.valid top ys (he ▸ h.1)) h.2 ret
  | merge xs ys =>
    apply installed_call .merge (answerWords listWords) (ListsReturn x (Model.merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys))
      _ own.prepMerge _ t live frame
    · simpa only [siteWords,top] using calls.merge σ xs ys frame.1.valid frame.2 top
    · intro m y h fr ret
      rw [own.recvMerge]
      exact lists (by simp [top]) fr y (fun zs he => merge_result x σ fr.1.valid xs ys top zs (he ▸ h.1)) h.2 ret

theorem iteration {x : Ctx} {s : Image} (own : Installed s) (calls : ChildRuns s x)
    (σ : Node x.a.n) (t : State) (live : t.halted = false) (f : FrameAt x σ t.mem) :
    Bounded Main.ctl (lowered (body s)) t (bodyBound x calls.bound) (Fuel.Lower (FrameAt x) σ) := by
  obtain ⟨u,k,path,paid,fr,e5,e6⟩ := action f
  unfold body
  rw [own.action,own.next]
  apply Bounded.seq (Bounded.path t live path paid (P := fun m => m = u) rfl)
  intro z zl eqn
  let A := lowered (s.invoke .leaf s.leafText)
  let B := lowered (s.invoke .offset (s.part .grid))
  let C := lowered (s.invoke .merge s.mergeText)
  let inner := Stmt.ifPos 6 B C
  have branch : Bounded Main.ctl (.ifPos 5 A inner) z (6+armBound x calls.bound) (Fuel.Lower (FrameAt x) σ) := by
    have stable := fun m => @lower_ctl x σ m
    let y := testState 5 (z.pc+inner.size+3) z
    let v := testState 6 (y.pc+C.size+3) y
    have yf : FrameAt x σ y.mem := eqn ▸ fr
    have vf : FrameAt x σ v.mem := yf
    cases top : σ.top with
    | leaf =>
      have pos : 0 < z.mem 5 := by rw [eqn,e5]; simp [top]
      have selected := arms own calls σ y rfl yf
      rw [top] at selected
      exact Fuel.widen (Bounded.yes (a := A) (b := inner) zl pos selected) (by omega) (fun _ h => h)
    | fresh =>
      have neg : ¬0 < z.mem 5 := by rw [eqn,e5]; simp [top]
      have pos : 0 < y.mem 6 := by change 0 < z.mem 6; rw [eqn,e6]; simp [top]
      have selected := arms own calls σ v rfl vf
      rw [top] at selected
      have take := Bounded.yes (a := B) (b := C) (s := y) rfl pos selected
      exact Fuel.widen (Fuel.no (a := A) (b := inner) zl neg take stable) (by omega) (fun _ h => h)
    | merge xs ys =>
      have neg : ¬0 < z.mem 5 := by rw [eqn,e5]; simp [top]
      have n6 : ¬0 < y.mem 6 := by change ¬0 < z.mem 6; rw [eqn,e6]; simp [top]
      have selected := arms own calls σ v rfl vf
      rw [top] at selected
      have take := Fuel.no (a := B) (b := C) (s := y) rfl n6 selected stable
      exact Fuel.widen (Fuel.no (a := A) (b := inner) zl neg take stable) (by omega) (fun _ h => h)
  apply Bounded.seq branch
  intro v vl post
  exact Bounded.path v vl (Steps.skip x.w v.mem) le_rfl post

end LinftySVP.Layered.Main.Impl.Build.Raw
