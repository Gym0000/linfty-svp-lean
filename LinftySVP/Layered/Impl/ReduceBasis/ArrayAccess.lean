import LinftySVP.Layered.Impl.ReduceBasis.ArrayPorts

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

theorem ready_append (a b : Ops) (s : Store) :
    Ready (a++b) s ↔ Ready a s ∧ Ready b (outBlock a s) := by
  induction a generalizing s with
  | nil => simp [Ready,outBlock]
  | cons op a ih => simp only [List.cons_append,Ready,outBlock,ih]; tauto

theorem out_append (a b : Ops) (s : Store) :
    outBlock (a++b) s = outBlock b (outBlock a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op a ih => exact ih _

/-- Only these two temporary words survive address computation. -/
theorem Entry.pointer_out (e : Entry) (s : Store) :
    outBlock e.pointer s = Put (Put s 130 (e.address s)) 131 (e.address s+1) := by
  have h (p : Port) : 131 < p.reg.val := by have := p.high; omega
  have hb := h e.base; have hc := h e.col; have hr := h e.row; have ht := h e.stride
  funext i
  by_cases a : i=130 <;> by_cases b : i=131 <;>
    simp (disch := omega) [ite_eq_right,Entry.pointer,Entry.address,outBlock,after,access,access.bin,
      Put,word,Function.update_apply,a,b,two_mul,add_comm,add_left_comm,add_assoc]

theorem Entry.pointer_ready (e : Entry) {s : Store} (head : e.header s) :
    Ready e.pointer s := by
  obtain ⟨base,stride,row,col⟩ := head
  have h (p : Port) : 131 < p.reg.val := by have := p.high; omega
  have a := h e.base; have b := h e.stride; have c := h e.row; have d := h e.col
  obtain ⟨xb,eb⟩ := Option.isSome_iff_exists.mp base
  obtain ⟨xs,es⟩ := Option.isSome_iff_exists.mp stride
  obtain ⟨xr,er⟩ := Option.isSome_iff_exists.mp row
  obtain ⟨xc,ec⟩ := Option.isSome_iff_exists.mp col
  simp (disch := omega) [ite_eq_right,Entry.pointer,Ready,Access.ready,Named.Op.lower,bank,access,access.bin,
    after,Put,Function.update_apply,word,eb,es,er,ec]

def prepare (e : Entry) (s : Store) := Put (Put s 130 (e.address s)) 131 (e.address s+1)

theorem Entry.load {s : Store} (e : Entry) (q : ℚ) (p : ℕ) (head : e.header s)
    (addr : e.address s=(p : ℤ)) (hi : 257<p) (read : Known s p q)
    (n d : Reg) (nLow : n.val<130) (dLow : d.val<130) :
    Ready (loadPair e n d) s ∧
    outBlock (loadPair e n d) s =
      Put (Put (prepare e s) n.val q.num) d.val q.den := by
  have readN := read.1; have readD := read.2
  have pn : (p : ℤ).toNat=p := Int.toNat_natCast p
  have pd : ((p : ℤ)+1).toNat=p+1 := by omega
  have h := e.pointer_ready head
  simp (disch := omega) [ite_eq_right,loadPair,ready_append,out_append,e.pointer_out,h,prepare,Ready,Access.ready,
    Named.Op.lower,bank,outBlock,after,access,word,Put,Function.update_apply,addr,pn,pd,readN,readD]

theorem Entry.save {s : Store} (e : Entry) (q : ℚ) (p : ℕ) (head : e.header s)
    (addr : e.address s=(p : ℤ)) (hi : 257<p) (read : Known s 10 q) :
    Ready (savePair e 10 11) s ∧
    outBlock (savePair e 10 11) s = putPair (prepare e s) p q := by
  have readN := read.1; have readD : s 11=some (q.den : ℤ) := read.2
  have pd : ((p : ℤ)+1).toNat=p+1 := by omega
  have h := e.pointer_ready head
  simp (disch := omega) [ite_eq_right,savePair,ready_append,out_append,e.pointer_out,h,prepare,Ready,Access.ready,
    Named.Op.lower,bank,outBlock,after,access,word,Put,putPair,Function.update_apply,addr,pd,readN,readD]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
