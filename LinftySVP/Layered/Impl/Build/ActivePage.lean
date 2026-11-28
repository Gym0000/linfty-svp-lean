import LinftySVP.Layered.Impl.Build.PageEntry
import LinftySVP.Layered.Impl.Build.Row

/-! A fresh page is suspended with phase zero. Its phase is kept alongside
the old frame, including across a child call that clobbers the register bank. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open private root_materialize from LinftySVP.Layered.Impl.Build.StartFrame
open private step_stops from LinftySVP.Layered.Impl.Build.Row

structure ActiveFrame (x : Ctx) (σ : Node x.a.n) (m : Memory) : Prop extends Frame x σ m where
  freshPhase : σ.top = .fresh → m (x.slot σ.ctx.length+13) = 0

theorem ActiveFrame.keep {x : Ctx} {σ m u} (f : ActiveFrame x σ m)
    (eqn : ∀ i, x.w.ptr ≤ i → i < x.child.ptr → u i = m i)
    (base : u 0 = m 0) (br : u 1 = m 1) (high : u 2 = m 2) : ActiveFrame x σ u := by
  have lo := x.slot_low σ.ctx.length
  have dep := f.valid.depth
  have cap := x.scalar_room (i := σ.ctx.length) (by omega)
  exact ⟨f.toFrame.keep eqn base br high,fun t => (eqn _ (by omega) (by omega)).trans (f.freshPhase t)⟩

theorem ActiveFrame.bank {x : Ctx} {σ m u} (f : ActiveFrame x σ m)
    (fr : SameOutside tempBank m u) : ActiveFrame x σ u :=
  f.keep (fun i lo _ => fr i (by have := x.w.above; simp [tempBank]; omega))
    (fr 0 (by decide)) (fr 1 (by decide)) (fr 2 (by decide))

private theorem same_result {w : Window} {t : Text} {m u v : Memory} {k j : ℕ}
    (p : Steps w t m u k) (q : Steps w t m v j) : u = v := by
  let s : State := ⟨0,m,false,0,0⟩
  obtain ⟨l,hl,left⟩ := step_stops s p rfl
  obtain ⟨r,hr,right⟩ := step_stops s q rfl
  obtain rfl := StopsAt.unique (show StopsAt Main.ctl _ s l from ⟨_,hl⟩) ⟨_,hr⟩
  obtain ⟨z,hz⟩ := l.support_nonempty
  exact (left z hz).symm.trans (right z hz)

theorem start_active (x : Ctx) (m : Memory) (pkt : PacketData x.w x.payload m) :
    ∃ u k, Steps x.w treeStart m u k ∧ k ≤ 8*unit x ∧ SameOutside (footprint x.w) m u ∧
      ActiveFrame x (root x) u ∧ u 4 = 1 := by
  obtain ⟨u,k,run,paid,fr,frame,g⟩ := start_frame x m pkt
  obtain ⟨v,_,front,_,_,ready⟩ := front_path x pkt
  obtain ⟨z,_,entry,_,_,marked,_⟩ := root_materialize x ready
  have eqn := same_result run (front.seq entry)
  subst z
  exact ⟨u,k,run,paid,fr,⟨frame,fun _ => marked.fields 5 (by change 5 < 6; decide)⟩,g⟩

theorem EntryData.frame {x : Ctx} {k : ℕ} {c : Vec x.a.n} {fs : List (Susp x.a.n)} {m : Memory}
    (data : EntryData x fs.length k c m) (dir : Directory x m)
    (good : (⟨k,c,entryTop _ k,fs⟩ : Node x.a.n).Good x)
    (anc : ∀ j (hj : j < fs.length), Ancestor x (fs.length-1-j) (k+1+j) fs[j] m) :
    ActiveFrame x ⟨k,c,entryTop _ k,fs⟩ m := by
  let σ : Node x.a.n := ⟨k,c,entryTop _ k,fs⟩
  let i := fs.length
  obtain ⟨b,f,cur,mid,mw,wt⟩ := x.port_order i
  have dep : k+fs.length = x.k.val := good.depth
  have hi := x.vector_room (i := i) (by dsimp [i]; omega)
  have desc : siteSource x σ = entrySource x i k ∧ (siteWords x σ).length = entryLength x k ∧
      SavedWords x (siteSource x σ) (siteWords x σ) m := by
    by_cases leaf : k = 0
    · have site : siteWords x σ = x.common ++ wordsV c := by simp [σ,siteWords,entryTop,leaf]; rfl
      have src : siteSource x σ = x.wire i := by simp [σ,i,siteSource,entryTop,leaf]
      rw [site,src]
      exact ⟨by simp [entrySource,leaf],by simp [entryLength,leaf,vector_length],⟨by omega,
        by simp only [List.length_append,vector_length]; omega,data.common.append (wt.symm ▸ data.offset)⟩⟩
    · have site : siteWords x σ = [1] ++ x.common := by
        simp only [σ,siteWords,entryTop,ite_eq_right leaf,shiftReq,Request.payload,Ctx.common,List.append_assoc]
      have src : siteSource x σ = x.marker i := by simp [σ,i,siteSource,entryTop,leaf]
      have first : Stored m (x.marker i) [1] := by
        intro j hj
        have hj' : j = 0 := by simpa using hj
        subst j; simpa using data.mark.marker
      rw [site,src]
      exact ⟨by simp [entrySource,leaf],by simp [entryLength,leaf],⟨by omega,
        by simp only [List.length_append,List.length_singleton]; omega,first.append (mw.symm ▸ data.common)⟩⟩
  obtain ⟨src,len,req⟩ := desc
  have lf := data.mark.fields 0 (by change 0 < 6; decide)
  have sh := data.mark.fields 1 (by change 1 < 6; decide)
  have so := data.mark.fields 2 (by change 2 < 6; decide)
  have si := data.mark.fields 3 (by change 3 < 6; decide)
  have lv := data.mark.fields 4 (by change 4 < 6; decide)
  refine ⟨⟨good,⟨dir.base,dir.head,data.mark.active,lf,sh⟩,
    ⟨dir.base,dir.br,dir.high,dir.head,dir.payload,data.mark.active,dir.child,src ▸ so,len ▸ si,dir.link,req.data⟩,
    req,dir.stride,dir.len,dir.depth,dir.dim,lv,⟨?_,?_,data.current⟩,anc⟩,
    fun _ => data.mark.fields 5 (by change 5 < 6; decide)⟩
  · change x.w.ptr ≤ x.current i; omega
  · change x.current i+(wordsV c).length ≤ _; rw [vector_length]; omega

end LinftySVP.Layered.Main.Impl.Build
