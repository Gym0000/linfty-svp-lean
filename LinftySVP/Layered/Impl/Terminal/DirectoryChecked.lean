import LinftySVP.Layered.Impl.Terminal.ModelDirectory
import LinftySVP.Layered.Impl.Terminal.RadixPricedFull

/-! The complete directory is built and sorted on the original RAM
window. Source occurrences are identified by their position even when
coordinate vectors repeat. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Search.Terminal

theorem checked_directory (x : ScanPacket) {r : Reduction} {m : Memory}
    (dom : x.req.domain r) (wide : x.req.widthOK) (size : sized x.w x.a 8 x.req.payload)
    (page : Page x.a x.w x.grid x.center x.left x.right x.original m) (rest : Bootstrap.Restored x.s m) :
    ∃ (u : Memory) (k src dst : ℕ), Steps x.w Machine.makeDirectory m u k ∧ k ≤ directoryFuel x.a x.total ∧
      SameOutside (directoryWrites x.s x.a.n x.left.length x.right.length) m u ∧ Ordered x src dst u := by
  obtain ⟨v,j,first,b,change_,ready⟩ := arithmetic_and_records x dom wide size page rest
  have fit := x.fits dom size; have room := bounds x fit; have words := widths x wide
  have start := room.start; have cut := fit.copy; have arrays := fit.masks; have masks := room.masks; have cap := room.cofactorEnd
  have n := expected_size x; have modulus := modulus_size dom.1
  have pay := Nat.mul_le_mul_left (29*x.total+22) modulus
  have high : x.w.width ≤ (x.w.env 0).width := by simp [Window.env]; omega
  have labelBound := (Label.row_room x.a (i := 0) (Nat.zero_le _)).trans (size.2.trans high)
  have p := words.prime
  have wordRoom : x.grid.gamma.p.size+3 ≤ (x.w.env 0).width := by omega
  obtain ⟨_,small,idx,piv⟩ := Label.terminal_pivot dom.1
  have bounds (item : Radix.Record) (i : item ∈ expected x) :
      bits item.key ≤ (x.w.env 0).width ∧ bits item.id ≤ (x.w.env 0).width := by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp i
    change bits (key x k : ℤ) ≤ _ ∧ bits (k.val : ℤ) ≤ _
    exact ⟨(Nat.size_le_size (key_lt x idx piv (small idx) k).le).trans (by omega),Merge.Rank.address_word x.w (by have := k.isLt; omega)⟩
  obtain ⟨u,k,src,dst,sort,fee,f,side,front,other,data⟩ := Sort.Priced.sort_records (w := x.w) (b := x.areas.sortTemp) (expected x)
    fit.low start (by omega) (Or.inl (by omega)) ready.pairs ready.header.spill ready.header.source ready.other (n.symm ▸ ready.header.count)
    ready.header.modulus ready.zero ready.header.one ready.header.two (by omega) (by omega) bounds wordRoom
  rw [n] at fee f
  have all := first.seq (sort.seq (Steps.skip x.w u))
  have out : Steps x.w Machine.makeDirectory m u (j+(k+0)) := Merge.Sequence.transport (fun pc => by
    change fragment ctl (lowered (.seq (.seq Machine.prepareLabels Machine.labelRecords) (.seq Machine.sortRecords .skip))) pc=
      fragment ctl (lowered (.seq Machine.prepareLabels (.seq Machine.labelRecords (.seq Machine.sortRecords .skip)))) pc
    simp only [lowered,Named.Stmt.lower,fragment_seq,Stmt.size,List.append_assoc,Nat.add_assoc]) all
  refine ⟨u,_,src,dst,out,by unfold directoryFuel Sort.fuel at *; omega,?_,⟨side,front,other,data,sorted_masks fit ready f⟩⟩
  simpa only [directoryWrites,Finset.union_assoc,ScanPacket.total,ScanPacket.areas] using change_.union_trans f

theorem directory_price (a : Input) (T : ℕ) : 4*directoryFuel a T ≤ (1+T)*overhead a.n a.S := by
  have n := Nat.le_self_pow (by decide : (5:ℕ)≠0) (a.n+1)
  have base : 67+22*primeBits a ≤ inputFuel a := by unfold inputFuel; omega
  have unit : 37*a.n+49+29*primeBits a ≤ 2*inputFuel a := by unfold inputFuel; omega
  have total := Nat.mul_le_mul_left T unit
  have bound : directoryFuel a T ≤ (1+T)*(2*inputFuel a) := by
    have eqn : directoryFuel a T=inputFuel a+67+22*primeBits a+T*(37*a.n+49+29*primeBits a) := by
      unfold directoryFuel labelFuel Sort.fuel; ring
    rw [eqn,Nat.add_mul,Nat.one_mul]; omega
  calc 4*directoryFuel a T ≤ 4*((1+T)*(2*inputFuel a)) := Nat.mul_le_mul_left _ bound
       _ = (1+T)*(8*inputFuel a) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (prepare_price a)

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
