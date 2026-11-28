import LinftySVP.Layered.Impl.Terminal.OccurrenceWidths
import LinftySVP.Layered.Impl.Terminal.QuotientWord
import LinftySVP.Layered.Impl.Terminal.DirectoryRecords

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination

structure Tape (x : ScanPacket) (j : Fin x.a.n) (m : Memory) : Prop where
  packet : Packet.Stored m x.w.ptr ((x.req.payload.length : ℤ)::x.req.payload)
  center : m (x.s+35)=Layout.center x.w x.a.n
  cofactor : m (x.s+39)=x.areas.cofactors
  dimension : m (x.s+37)=x.a.n
  values : ∀ i : Fin x.a.n, m (x.areas.cofactors+i.val)=Label.coeff x.a j i

theorem Tape.keep {x : ScanPacket} {j : Fin x.a.n} {m u : Memory} (h : Tape x j m)
    (lo : ∀ p, x.w.ptr ≤ p → p < x.s+40 → u p=m p) (co : ∀ i < x.a.n, u (x.areas.cofactors+i)=m (x.areas.cofactors+i)) : Tape x j u := by
  have pre : x.w.ptr < x.s := by unfold ScanPacket.s Frame.spill; omega
  refine ⟨fun i hi => ?_,(lo _ (by omega) (by omega)).trans h.center,(lo _ (by omega) (by omega)).trans h.cofactor,
    (lo _ (by omega) (by omega)).trans h.dimension,fun i => (co i.val i.isLt).trans (h.values i)⟩
  have bound : x.w.ptr+i < x.s := by simp only [List.length_cons] at hi; unfold ScanPacket.s Frame.spill; omega
  exact (lo _ (by omega) (by omega)).trans (h.packet i hi)

def bindings (x : ScanPacket) (j : Fin x.a.n) : List (ℕ × ℤ) :=
  [(34,(Layout.ell x.w x.a.n : ℕ)),(2,2*x.a.n),(12,x.leftBase),(10,x.left.length),(13,x.rightBase),
    (33,x.grid.gamma.p),(42,Label.scale x.a j),(43,(Label.rawDet x.a j).natAbs),(41,Label.inverse x.a x.grid.gamma j),
    (14,x.areas.records),(15,x.areas.masks),(30,x.total)]

structure Prepared (x : ScanPacket) (j : Fin x.a.n) (m : Memory) : Prop where
  tape : Tape x j m
  slots : ∀ e ∈ bindings x j, m (x.s+e.1)=e.2
  spill : m 244=x.s
  zero : m 240=0
  one : m 241=1
  two : m 242=2

theorem prepared (x : ScanPacket) (fit : x.Fits) {m u : Memory} {j : Fin x.a.n}
    (p : Page x.a x.w x.grid x.center x.left x.right x.original m) (r : Bootstrap.Restored x.s m)
    (frame : SameOutside (labelWrites x.s x.areas.matrices x.a.n) m u)
    (c : Coefficients x.a x.grid j x.s x.areas.matrices u) : Prepared x j u := by
  have low := fit.low; have above := x.w.above; have pre := fit.pre
  have room := (buffer_bounds x.s x.a.n x.left.length x.right.length)
  change x.s+44 ≤ x.areas.records ∧ x.areas.records+2*x.total=x.areas.sortTemp ∧ x.areas.sortTemp+2*x.total=x.areas.masks ∧
    x.areas.masks+x.total ≤ x.areas.matrices at room
  have keep (i : ℕ) (lo : x.w.ptr ≤ i) (hi : i < x.s+40) := frame i (by
    have nr : i ∉ labelRegs := fun h => by have := Finset.mem_range.mp (label_reg_bound h); omega
    simp [labelWrites,nr,Finset.mem_Ico]; omega)
  have known (k : ℕ) (hk : k < 40) := keep (x.s+k) (by omega) (by omega)
  have wire (k : ℕ) (t : Fin 256) (v : ℕ) (hk : k < 40)
      (he : ⟨(k,t),v⟩ ∈ Layout.wireBindings x.w x.a.n x.grid.gamma.p x.left.length x.right.length) :
      u (x.s+k)=(v : ℤ) := (known k hk).trans (p.wire ⟨(k,t),v⟩ he)
  have area (k : ℕ) (t : Fin 256) (v : ℕ) (hk : k < 40) (he : ⟨(k,t),v⟩ ∈ Layout.areaBindings x.areas) :
      u (x.s+k)=(v : ℤ) := (known k hk).trans (p.arena ⟨(k,t),v⟩ he)
  have base : CofactorPass.base x.areas.matrices x.a.n=x.areas.cofactors := by
    dsimp only [CofactorPass.base,ScanPacket.areas,Layout.areas]; ring
  have init := label_inputs p r frame
  refine ⟨⟨?_,wire 35 158 _ (by decide) (by simp [Layout.wireBindings]),area 39 179 _ (by decide) (by simp [Layout.areaBindings]),
    wire 37 40 _ (by decide) (by simp [Layout.wireBindings]),fun i => ?_⟩,?_,init.1.spill,init.2.1,init.1.one,init.1.two⟩
  · intro i hi
    have bound : x.w.ptr+i < x.s := by simp only [List.length_cons] at hi; unfold ScanPacket.s Frame.spill; omega
    exact (keep _ (by omega) (by omega)).trans (p.packet i hi)
  · rw [← base]; exact c.rows i
  · intro e he; simp only [bindings,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact wire 34 156 _ (by decide) (by simp [Layout.wireBindings])
    · have v := wire 2 151 (2*x.a.n) (by decide) (by simp [Layout.wireBindings,Layout.stride]); simpa using v
    · exact wire 12 161 _ (by decide) (by simp [Layout.wireBindings,ScanPacket.leftBase])
    · exact wire 10 160 _ (by decide) (by simp [Layout.wireBindings])
    · exact wire 13 164 _ (by decide) (by simp [Layout.wireBindings,ScanPacket.rightBase])
    · exact wire 33 154 _ (by decide) (by simp [Layout.wireBindings])
    · exact c.scale
    · simpa only [Label.detMagnitude] using c.determinant
    · exact c.bezout
    · exact area 14 169 _ (by decide) (by simp [Layout.areaBindings])
    · exact area 15 172 _ (by decide) (by simp [Layout.areaBindings])
    · exact wire 30 165 x.total (by decide) (by simp [Layout.wireBindings,ScanPacket.total])

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
