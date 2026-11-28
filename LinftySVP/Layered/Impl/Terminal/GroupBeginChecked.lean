import LinftySVP.Layered.Impl.Terminal.GroupPricedRun
import LinftySVP.Layered.Impl.Terminal.DirectoryChecked
import LinftySVP.Layered.Impl.Terminal.PortCatalog

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
open Algorithm Structured Model Kit Termination Merge Search.Terminal
open private Machine.countGroup Machine.finish from LinftySVP.Layered.Impl.Terminal.Next
open private GroupCount.open_path from LinftySVP.Layered.Impl.Terminal.BeginGroupRaw
open private difference_word from LinftySVP.Layered.Impl.Merge.Rank

def firstSize (xs : List Radix.Record) := match xs with | [] => 0 | x::tl => (front x.key (x::tl)).length

theorem begin_group {w : Window} {s n i T L r fee best stride B : ℕ} {m : Memory} (xs : List Radix.Record)
    (st : Slots s n i T L r fee best stride m) (len : i+xs.length=T) (lo : 257 < s) (rl : 257 < r)
    (table : Sort.Pairs m (r+2*i) xs) (env : Limits w s n T L r fee B) (values : Values w T B xs)
    (dst : best ≤ w.hi) (str : stride ≤ w.hi) :
    ∃ u k, Steps w Machine.beginGroup m u k ∧ k ≤ 21*firstSize xs+80 ∧ SameOutside (beginWrites s) m u ∧
      Begins s n i L fee best stride xs u := by
  have cap := env.source; have fields := env.spill
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have tt : T ≤ w.hi := by omega
  let v := evalBlock openOps m
  have head := open_header (w := w) st lo (by omega) (by omega) tt (env.left.trans tt) (by omega) env.pitch
  obtain ⟨_,f,data,test⟩ := GroupCount.open_path st lo
  have price : bits (v 145) ≤ (w.env 0).width := test ▸ difference_word w tt (by omega : i ≤ w.hi)
  have heap (j : ℕ) (hi : 256 < j) : v j=m j := f j (by simp [loadWrites,openFields,loadReg]; omega)
  have run : ∃ u k, Steps w Machine.beginGroup m u k ∧ k ≤ 21*firstSize xs+80 := by
    cases xs with
    | nil =>
      obtain ⟨u,end_⟩ := finish_header (w := w) data.constants.spill lo ((heap _ (by omega)).trans st.incumbent)
        ((heap _ (by omega)).trans st.size) (by omega) dst str
      have off : ¬0 < v 145 := by change v 145=(T : ℤ)-i at test; simp only [List.length_nil,Nat.add_zero] at len; omega
      have branch := Steps.ifFalse (r := (145 : Fin 256)) (a := Machine.countGroup) off top price end_
      exact ⟨_,_,head.seq (branch.seq (Steps.skip w _)),by decide⟩
    | cons x xs =>
      have more : 0 < v 145 := by change v 145=(T : ℤ)-i at test; simp only [List.length_cons] at len; omega
      have stored := table.keep (u := v) (fun j hi _ => heap j (by omega))
      obtain ⟨u,k,body,b,_,_⟩ := Priced.count_group x xs data len lo rl stored env values
      have branch := Steps.ifTrue (r := (145 : Fin 256)) (b := Machine.finish false) more top price body
      exact ⟨u,_,head.seq (branch.seq (Steps.skip w u)),by simp only [firstSize]; omega⟩
  obtain ⟨u,k,path,b⟩ := run
  obtain ⟨v',j,raw,_,post⟩ := GroupCount.begin_group xs st len lo rl table
  obtain ⟨_,physical⟩ := raw.realize
  have eq := ReduceBasis.ArrayKernel.uniqueMemory path physical
  exact ⟨u,k,path,b,eq.symm ▸ post⟩

def budget (x : ScanPacket) := payloadBits x.a+x.a.n+2

theorem original_limits (x : ScanPacket) {sel : Reduction} (dom : x.req.domain sel) (width : x.req.widthOK)
    (fit : x.Fits) (sized : Main.sized x.w x.a 8 x.req.payload) (d : x.Catalog) :
    Limits x.w x.s x.a.n x.total x.left.length d.src x.fee (budget x) ∧
      ∀ i, Values x.w x.total (budget x) (d.stream.drop i) := by
  have b := Occurrences.bounds x fit; have hw := Occurrences.widths x width
  have source := d.buffer_room fit; have raw := b.start; have masks := b.masks; have finish := b.cofactorEnd
  have co := fit.links; have links := fit.tableEnd; have end_ := fit.parent; have low := fit.low
  have coins := Query.budget_le_page x.a.n x.a.S
  have top := sized.1; change x.s+8*page x.a.n x.a.S ≤ x.w.hi at top
  have cap : Wcap x.a.n x.a.S ≤ x.w.hi := by omega
  have ext : x.w.width ≤ (x.w.env 0).width := by simp [Window.env]; omega
  have word := (Label.row_room x.a (i := 0) (Nat.zero_le _)).trans (sized.2.trans ext)
  have n : x.a.n ≤ Label.magnitude x.a := by unfold Label.magnitude; omega
  have p2 := Nat.le_self_pow (by decide : (2:ℕ)≠0) (Label.magnitude x.a)
  have coef : Label.coefficientBits x.a=8*(Label.magnitude x.a)^2 := rfl
  have inc := hw.total
  have feeW : x.fee ≤ Wcap x.a.n x.a.S := by simpa [ScanPacket.fee] using Bootstrap.first_reservation x.a.n x.a.S 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have c := x.req.listsFit_of_domain sel dom
  change x.left.length ≤ Lcap x.a.n ∧ x.right.length ≤ Lcap x.a.n at c
  have power : 2^x.a.n ≤ x.w.hi := by
    have at_ : x.areas.offsets=x.areas.counts+(x.a.n+1)*2^x.a.n := rfl
    have id : x.areas.ids=x.areas.offsets+2^x.a.n := rfl
    have link : x.areas.links=x.areas.ids+x.right.length := rfl
    exact (Nat.le_add_left ..).trans (by rw [← id]; rw [link] at links; omega)
  refine ⟨⟨by omega,by omega,Nat.le_add_right ..,feeW.trans cap,Implementation.ClosureThreshold.price_pos _ _,power,by rw [Nat.size_pow]; unfold budget; omega,
    by unfold budget; omega,by unfold budget; omega,?_⟩,?_⟩
  · intro len l live size _
    have b := first_group_fits x.a.n x.a.S x.left.length x.right.length len l c.1 c.2 live size
    exact ((Nat.le_add_left ..).trans b).trans cap
  · intro i t ht
    have mem := (Radix.rounds_perm x.grid.gamma.p.size (compact d.keys)).mem_iff.mp ((List.drop_sublist i d.stream).subset ht)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    have bound : (d.keys j).val.size ≤ x.grid.gamma.p.size := Nat.size_le_size (d.keys j).isLt.le
    have pw := hw.prime
    exact ⟨by change (d.keys j).val.size ≤ budget x; unfold budget; omega,j.val,rfl,j.isLt⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
