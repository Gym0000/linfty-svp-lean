import LinftySVP.Layered.Impl.Terminal.LayoutStores

/-! Exact address arithmetic following the original packet reads. The last
cofactor row ends strictly before the child's backlink. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Layout
open Algorithm Structured Model Kit

structure Areas where
  template : ℕ
  incumbent : ℕ
  records : ℕ
  sortTemp : ℕ
  masks : ℕ
  counts : ℕ
  offsets : ℕ
  ids : ℕ
  links : ℕ
  matrices : ℕ
  cofactors : ℕ

def areas (s n l r : ℕ) : Areas :=
  let tmp := s+Machine.fixedSlots
  let best := tmp+1+mat n
  let recs := best+stride n*2
  let copy := recs+2*(l+r)
  let masks := copy+2*(l+r)
  let counts := masks+(l+r)
  let rows := (n+1)*2^n
  let offsets := counts+rows
  let ids := offsets+2^n
  let links := ids+r
  let matrices := links+rows*3
  ⟨tmp,best,recs,copy,masks,counts,offsets,ids,links,matrices,matrices+(n*n)*3⟩

theorem areas_end (s n l r : ℕ) : (areas s n l r).cofactors+n = s+Machine.used n l r := by
  unfold areas mat stride Machine.used
  ring

def areaOps : Ops := [.const 166 Machine.fixedSlots,.add 166 Machine.spill 166,
  .add 167 166 Machine.one,.add 167 167 152,.mul 168 151 Machine.two,.add 169 167 168,
  .mul 170 Machine.two 165,.add 171 169 170,.add 172 171 170,.add 173 172 165,
  .add 174 40 Machine.one,.mul 174 174 42,.add 175 173 174,.add 176 175 42,.add 177 176 163,
  .mul 178 174 Machine.three,.add 178 177 178,.mul 179 150 Machine.three,.add 179 178 179]

structure Work (a : Areas) (m : Memory) : Prop where
  template : m 166=(a.template : ℤ)
  incumbent : m 167=(a.incumbent : ℤ)
  records : m 169=(a.records : ℤ)
  sortTemp : m 171=(a.sortTemp : ℤ)
  masks : m 172=(a.masks : ℤ)
  counts : m 173=(a.counts : ℤ)
  offsets : m 175=(a.offsets : ℤ)
  ids : m 176=(a.ids : ℤ)
  links : m 177=(a.links : ℤ)
  matrices : m 178=(a.matrices : ℤ)
  cofactors : m 179=(a.cofactors : ℤ)

theorem area_path {w : Window} {m : Memory} {s n l r : ℕ} (st : Bootstrap.Restored s m)
    (square : m 150=((n*n : ℕ) : ℤ)) (str : m 151=(stride n : ℤ)) (basis : m 152=(mat n : ℤ))
    (right : m 163=(r : ℤ)) (total : m 165=((l+r : ℕ) : ℤ)) (dim : m 40=n) (pitch : m 42=((2^n : ℕ) : ℤ))
    (high : 257 < s) (fit : s+Machine.used n l r+1 ≤ w.hi) :
    let u := evalBlock areaOps m
    Steps w (block areaOps) m u 19 ∧ SameOutside (Finset.Icc 166 179) m u ∧ Work (areas s n l r) u := by
  let a := areas s n l r
  let row := (n+1)*2^n
  let count := l+r
  have t : s+Machine.fixedSlots=a.template := rfl
  have b : a.template+1+mat n=a.incumbent := rfl
  have c : a.incumbent+stride n*2=a.records := rfl
  have d : a.records+2*count=a.sortTemp := rfl
  have e : a.sortTemp+2*count=a.masks := rfl
  have f : a.masks+count=a.counts := rfl
  have g : a.counts+row=a.offsets := rfl
  have h : a.offsets+2^n=a.ids := rfl
  have j : a.ids+r=a.links := rfl
  have k : a.links+row*3=a.matrices := rfl
  have q : a.matrices+(n*n)*3=a.cofactors := rfl
  have endAddr : a.cofactors+n=s+Machine.used n l r := areas_end ..
  have np : 0 < 2^n := by positivity
  have nw : n+1 ≤ row := Nat.le_mul_of_pos_right _ np
  obtain ⟨_,one,two,three,spill⟩ := st
  change m 165=(count : ℤ) at total
  let trace : List Merge.Words.Instruction := [.lit 166 Machine.fixedSlots,.add 166 244 166 s Machine.fixedSlots,
    .add 167 166 241 a.template 1,.add 167 167 152 (a.template+1) (mat n),.mul 168 151 242 (stride n) 2,
    .add 169 167 168 a.incumbent (stride n*2),.mul 170 242 165 2 count,.add 171 169 170 a.records (2*count),
    .add 172 171 170 a.sortTemp (2*count),.add 173 172 165 a.masks count,.add 174 40 241 n 1,
    .mul 174 174 42 (n+1) (2^n),.add 175 173 174 a.counts row,.add 176 175 42 a.offsets (2^n),
    .add 177 176 163 a.ids r,.mul 178 174 243 row 3,.add 178 177 178 a.links (row*3),.mul 179 150 243 (n*n) 3,
    .add 179 178 179 a.matrices ((n*n)*3)]
  have ok : Merge.Words.valid w (Finset.Icc 166 179) trace m := by
    simp [trace,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.dest,Merge.Words.Instruction.put,
      Merge.Words.Instruction.value,Finsupp.update_apply,spill,one,two,three,square,str,basis,right,total,dim,pitch,t,b,c,d,e,f,g,h,j,k,q]
    all_goals (repeat' apply And.intro) <;> first | rfl | omega
  obtain ⟨safe,writes,actual⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w areaOps m at safe
  change writesIn (Finset.Icc 166 179) areaOps m at writes
  change evalBlock areaOps m = _ at actual
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_⟩
  change Work a (evalBlock areaOps m)
  rw [actual]
  constructor <;> simp [trace,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
    Merge.Words.Instruction.value,Finsupp.update_apply,t,b,c,d,e,f,g,h,j,k,q]

end LinftySVP.Layered.Main.Impl.Terminal.Layout
