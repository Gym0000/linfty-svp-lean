import LinftySVP.Layered.Impl.ReduceBasis.TopFillRegisters
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeFuelFeeV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern LLLBits
open private LLLBits.prepared from LinftySVP.Layered.Impl.ReduceBasis.LLLBitLength

theorem bitStartB {T X K} (l : Layout K) (h : Headers) (a : Grid K) (src : Port) (z : ℤ)
    (hz : h src=some z) (hT : 257≤T) (two : 2≤X) (wide : bits z≤X) : BPath T X (start src) (l.store h a) (LLLBits.prepared (l.store h a) z.natAbs) 8 := by
  let s := l.store h a
  have hi := src.high
  have ne : src.reg.val≠71 := by omega
  have ok (b : Bool) : Ready (setup src b) s := by
    cases b <;> simp [setup,Ready,after,access,access.bin,Access.ready,Put,word,Named.Op.lower,bank,ne,s,hz]
  have bounds (b : Bool) : BlockBd T X (setup src b) s := by
    have lim := src.reg.isLt
    cases b <;> simp [setup,BlockBd,after,access,access.bin,Put,word,ne,s,hz]
    all_goals (repeat' apply And.intro) <;> first | assumption | omega | (norm_num [FasterSVP.RAM.bits] <;> omega)
  by_cases pos : 0<z
  · have eq : outBlock (setup src true) s=LLLBits.prepared s z.natAbs := by
      simp [setup,outBlock,after,LLLBits.prepared,access,access.bin,Put,word,ne,s,hz,Int.natAbs_of_nonneg pos.le]
    have work : BPath T X (block (setup src true)) s (LLLBits.prepared s z.natAbs) 5 := by
      rw [← eq]; exact ⟨blockPath _ s (ok true),block_bd (by omega) _ _ (ok true) (bounds true)⟩
    obtain ⟨f,bd⟩ := work
    refine ⟨⟨(⟨1,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩,
      ((⟨le_rfl,hT,wide⟩ : Bd ⟨1,257,bits z⟩ 1 T X).join bd).mono (by omega)⟩
    intro w m fit rep
    obtain ⟨⟨top,wide⟩,room⟩ := Budget.fits_join.mp fit
    have key := rep _ _ ((l.port h a src).trans hz)
    obtain ⟨u,k,st,bd,fr,out⟩ := f.run w m room rep
    exact ⟨u,_,Steps.ifTrue (key ▸ pos) top (key ▸ wide) st,Nat.add_le_add_left bd _,fr,out⟩
  · have neg : z≤0 := by omega
    have eq : outBlock (setup src false) s=LLLBits.prepared s z.natAbs := by
      simp [setup,outBlock,after,LLLBits.prepared,access,access.bin,Put,word,ne,s,hz,Int.ofNat_natAbs_of_nonpos neg]
    have work : BPath T X (block (setup src false)) s (LLLBits.prepared s z.natAbs) 5 := by
      rw [← eq]; exact ⟨blockPath _ s (ok false),block_bd (by omega) _ _ (ok false) (bounds false)⟩
    obtain ⟨f,bd⟩ := work
    refine ⟨⟨(⟨3,257,bits z⟩ : Budget).join f.budget,f.changes,?_⟩,
      (⟨le_rfl,hT,wide⟩ : Bd ⟨3,257,bits z⟩ 3 T X).join bd⟩
    intro w m fit rep
    obtain ⟨⟨top,wide⟩,room⟩ := Budget.fits_join.mp fit
    have key := rep _ _ ((l.port h a src).trans hz)
    obtain ⟨u,k,st,bd,fr,out⟩ := f.run w m room rep
    refine ⟨_,_,Steps.ifFalse (key ▸ pos) top (key ▸ wide) st,by change _≤3+f.budget.steps; omega,
      fr.update (Finset.mem_union_left _ (by simp [temps])) 1,?_⟩
    intro i q hq
    by_cases e : i=ctl
    · subst i
      have clean : LLLBits.prepared s z.natAbs ctl=none := by
        change LLLBits.prepared s z.natAbs 256=none
        simp [LLLBits.prepared,Put,s,l.publicStore h a 256 (by decide)]
      rw [clean] at hq; contradiction
    · simpa [Finsupp.update_apply,e] using out i q hq

theorem bitsB {T X K} (l : Layout K) (h : Headers) (a : Grid K) (src dst : Port) (z : ℤ)
    (hz : h src=some z) (hT : 257≤T) (two : 2≤X) (wide : bits z≤X) :
    BPath T X (LLLBits.code src dst) (l.store h a) (l.store (Function.update h dst (some (bits z : ℤ))) a) (13+5*(bits z)) := by
  let s := l.store h a
  let n := z.natAbs
  have pub := l.publicStore h a
  let loop : Path bitCount (LLLBits.prepared s n) (Put s 72 (bits z)) := by
    refine ⟨⟨5*n.size+3,257,max 2 (max n.size n.size.size)⟩,∅,?_⟩
    intro w m fit rep
    obtain ⟨cap,wide⟩ := fit
    change max 2 (max n.size n.size.size)≤_ at wide
    obtain ⟨u,st,fr,_,val⟩ := bitCount_run (w := w) n 0 (rep _ _ (by simp [LLLBits.prepared,Put]))
      (rep _ _ (by simp [LLLBits.prepared,Put])) (rep _ _ (by simp [LLLBits.prepared,Put])) (rep _ _ (by simp [LLLBits.prepared,Put]))
      cap (by change 2≤_; omega) (by change n.size≤_; omega) (by change (0+n.size).size≤_; simp; omega)
    have ff := fr.mono (show bitWrites⊆temps by decide)
    have hs : Represents s m := by
      intro i x h
      by_cases hot : i∈temps
      · have clean : s i=none := pub i hot
        rw [clean] at h; contradiction
      · have notEq (j : ℕ) (jhot : j∈temps) : i≠j := fun e => hot (e ▸ jhot)
        exact rep _ _ (by simp [LLLBits.prepared,Put,notEq 70 (by decide),notEq 71 (by decide),notEq 72 (by decide),
          notEq 73 (by decide),notEq 74 (by decide),h])
    refine ⟨u,_,st,le_rfl,by simpa using ff,?_⟩
    intro i x h; by_cases eq : i=72
    · subst i; simp [Put] at h; rw [← h]; change u 72=(n.size : ℤ); simpa using val
    · exact (represents_frame pub hs ff) i x (by simpa [Put,eq] using h)
  have sub := Included.add (s := s) (i := 72) (bits z : ℤ) (pub 72 (by decide))
  have last := returnWordB l h a sub 72 dst (bits z) (by simp [Put]) (by decide) hT
    (show bits ((bits z:ℕ):ℤ)≤X from (Nat.size_le.mpr Nat.lt_two_pow_self).trans wide)
  have init := bitStartB l h a src z hz hT two wide
  have body : BPath T X bitCount (LLLBits.prepared s n) (Put s 72 (bits z)) (5*n.size+3) :=
    ⟨loop,⟨le_rfl,hT,by
      change max 2 (max n.size n.size.size)≤X
      have self : n.size.size≤n.size := Nat.size_le.mpr Nat.lt_two_pow_self
      change n.size≤X at wide; omega⟩⟩
  exact (init.seq (body.seq last)).mono (by change 8+(5*n.size+3+2)≤13+5*n.size; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
