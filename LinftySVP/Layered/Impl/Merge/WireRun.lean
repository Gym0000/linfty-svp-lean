import LinftySVP.Layered.Impl.Merge.Meter

/-! Discharge the accumulated output credit when mergeEnd physically copies
the retained words and restores the break. Each cost witness has that output. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.WireRun
open Algorithm Structured Kit Model LoopExit
open scoped Classical

theorem members {α β : Type} {w t u m K J} {μ : PMF α} {read : Memory → α} {mid : Memory → Prop}
    {g : α → PMF β} {dest : Memory → β} {post : Memory → Prop}
    (f : Prime.Execution w t m K μ read mid) (next : ∀ v, mid v → Prime.Execution w u v J (g (read v)) dest post)
    {s z} (hs : (s:State).mem=m) (hz : z ∈ ((f.seq next).exec.law s).support) :
    ∃ x ∈ (f.exec.law s).support, ∃ h : mid x.2.mem, ∃ y ∈ ((next x.2.mem h).exec.law x.2).support, z=(x.1+y.1,y.2) := by
  obtain ⟨x,hx,mapped⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨y,hy,eq⟩ := (PMF.mem_support_map_iff ..).mp mapped
  have h := f.after s hs x hx
  have e := Prime.Execution.select_law (t:=u) (P:=mid) (fun v hv => (next v hv).exec) x.2 h
  exact ⟨x,hx,h,y,by rwa [e] at hy,eq.symm⟩

def final (A : Instance) (m z : Memory) := SameOutside (footprint A.w) m z ∧ PacketData A.w (readPacket A.w z) z
def copyCap (A : Instance) := Costs.emit A*Lcap A.n+20

structure Path (A : Instance) (t : Text) (m : Memory) (K : ℕ) (model : Comp (List ℤ)) (credit : ℕ) where
  path : Prime.Execution A.w t m K model.value (readPacket A.w) (final A m)
  paid : Meter.rate A → ∀ L (s : State), s.mem=m → s.halted=false → s.pc+(lowered t).size ≤ L →
    ∀ z ∈ (path.exec.law s).support, ∃ k, (readPacket A.w z.2.mem,k) ∈ model.dist.support ∧
      z.2.time ≤ s.time+A.w.unit L*(credit+k)

theorem encoded {α β : Type} (enc : α → β) {c : Comp α} {x k} (h : (x,k) ∈ c.dist.support) :
    (enc x,k) ∈ (mapC enc c).dist.support := by
  have v := VisitLaw.lift_cost c (fun x => Comp.pure (enc x)) h (show (enc x,0) ∈ (Comp.pure (enc x)).dist.support by simp [Comp.pure])
  simpa only [Nat.add_zero,mapC] using v

abbrev encode (A : Instance) := @answerWords (List (Vec A.n)) listWords

structure Copy (A : Instance) (m : Memory) where
  path : Prime.Execution A.w Machine.finish m (copyCap A) (PMF.pure (encode A (decoded A m))) (readPacket A.w) (final A m)
  sharp : ∀ L (s : State), s.mem=m → s.halted=false → s.pc+(lowered Machine.finish).size ≤ L →
    ∀ z ∈ (path.exec.law s).support, z.2.time ≤ s.time+A.w.unit L*owed A m

theorem copy (A : Instance) (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) {m} (h : closed A m) : Nonempty (Copy A m) := by
  obtain ⟨v,k,run,fee,f,out⟩ := LoopExit.finish sz fit m h
  have read := packet_unique A.w _ v ⟨footprint A.w,out.packet⟩
  have ret : final A m v := ⟨f,read.symm ▸ out⟩
  let p := Prime.Execution.deterministic run (readPacket A.w) (final A m) ret (encode A (decoded A m)) read
  obtain ⟨acc,stop,e⟩ := h
  have bound : owed A m ≤ copyCap A := by rw [owed_at e]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ e.stored.cap) _
  refine ⟨⟨p.weaken (fee.trans bound) (fun _ v => v),?_⟩⟩
  intro L st hs on lim z hz
  exact (p.time L st hs on lim z hz).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ fee) _)

private theorem observed {α : Type} {w t m k} {v : α} {read : Memory → α} {endp : Memory → Prop}
    (p : Prime.Execution w t m k (PMF.pure v) read endp) (st : State) (hs : st.mem=m) {z}
    (hz : z ∈ (p.exec.law st).support) : read z.2.mem=v := by
  apply (PMF.mem_support_pure_iff ..).mp
  rw [← p.distribution st hs]
  exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩

theorem tail (s : Image) (A : Instance) (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) {m K M credit}
    (loop : Meter.Run s A m K M credit) :
    Nonempty (Path A (.seq (BodyText.loop s) Machine.finish) m (K+copyCap A) (mapC (encode A) M) credit) := by
  let g (u : AnswerAt A) := PMF.pure (encode A u)
  let cp (v : Memory) (hv : Meter.result A m v) := (copy A sz fit hv.2).some
  let next (v : Memory) (hv : Meter.result A m v) := (cp v hv).path.weaken le_rfl
    (post:=final A m) (fun _ r => ⟨hv.1.trans r.1,r.2⟩)
  let p := loop.path.seq (g:=g) next
  let ex : Prime.Execution A.w (.seq (BodyText.loop s) Machine.finish) m (K+copyCap A) (mapC (encode A) M).value
      (readPacket A.w) (final A m) :=
    {p with distribution := fun st hs => (p.distribution st hs).trans (value_mapC ..).symm}
  refine ⟨⟨ex,?_⟩⟩
  intro rate L st hs on lim z hz
  obtain ⟨x,hx,hold,y,hy,rfl⟩ := members (g:=g) loop.path next (s:=st) (z:=z) hs hz
  have pc := loop.path.exec.return_pc st hs x hx
  change st.pc+((lowered (BodyText.loop s)).size+(lowered Machine.finish).size) ≤ L at lim
  obtain ⟨k,hk,paid⟩ := loop.paid rate L st hs on (by omega) x hx
  have dt := (cp _ hold).sharp L x.2 rfl (loop.path.exec.running st hs on x hx) (by omega) y hy
  have eq := observed (cp x.2.mem hold).path x.2 rfl (z:=y) hy
  refine ⟨k,?_,dt.trans paid⟩
  change (readPacket A.w y.2.mem,k) ∈ (mapC (encode A) M).dist.support
  rw [eq]; exact encoded (encode A) (c:=M) (x:=decoded A x.2.mem) (k:=k) hk

end LinftySVP.Layered.Main.Impl.Merge.WireRun
