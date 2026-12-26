import KiwiLean.R033.JumpMatrix

/-! Entries of powers of the killed walk, indexed by displacement from a chosen origin and extended by zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

abbrev JumpRoot := Σ n : ℕ, Fin n

def offsetIndex (r : JumpRoot) (i : ℤ) := ∃ k : Fin r.1, (k.val:ℤ) = r.2.val+i

def localEntry (r : JumpRoot) (h : ℝ) (m : ℕ) (i : ℤ) : ℝ := by
  classical
  exact if p : offsetIndex r i then (jumpMatrix r.1 h ^ m) p.choose r.2 else 0

theorem localEntry_eq (r : JumpRoot) (h : ℝ) (m : ℕ) {i : ℤ} {k : Fin r.1}
    (eq : (k.val:ℤ) = r.2.val+i) :
    localEntry r h m i = (jumpMatrix r.1 h ^ m) k r.2 := by
  have p : offsetIndex r i := ⟨k,eq⟩
  have same : p.choose = k := by
    have := p.choose_spec
    omega
  rw [localEntry,dite_eq_left p,same]

theorem localEntry_zero (r : JumpRoot) (h : ℝ) (i : ℤ) :
    localEntry r h 0 i = if i = 0 then 1 else 0 := by
  classical
  by_cases p : offsetIndex r i
  · rw [localEntry_eq r h 0 p.choose_spec,pow_zero,Matrix.one_apply]
    have := p.choose_spec
    split_ifs <;> first | rfl | omega
  rw [localEntry,dite_eq_right p,ite_eq_right (show i ≠ 0 from fun e => p ⟨r.2,by rw [e,add_zero]⟩)]

theorem localEntry_step (r : JumpRoot) (h : ℝ) (m : ℕ) {i : ℤ} (p : offsetIndex r i) :
    HasSum (fun j : ℤ => jumpWeight h j.natAbs * localEntry r h m (i+j))
      (localEntry r h (m+1) i) := by
  classical
  let k := p.choose
  have eq : (k.val:ℤ) = r.2.val+i := p.choose_spec
  let e : Fin r.1 ↪ ℤ := ⟨fun q => (q.val:ℤ)-k.val,fun q t he => by dsimp at he; omega⟩
  let S := Finset.univ.map e
  let f := fun j : ℤ => jumpWeight h j.natAbs * localEntry r h m (i+j)
  have sup (j : ℤ) (nj : j ∉ S) : f j = 0 := by
    have ne : ¬offsetIndex r (i+j) := by
      rintro ⟨q,hq⟩
      exact nj (Finset.mem_map.mpr ⟨q,Finset.mem_univ _,show (q.val:ℤ)-k.val=j by omega⟩)
    simp [f,localEntry,ne]
  have sum : ∑ j ∈ S, f j = localEntry r h (m+1) i := by
    rw [Finset.sum_map,localEntry_eq r h (m+1) eq,pow_succ',Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e' : e j = (j.val:ℤ)-k.val := rfl
    have off : (j.val:ℤ) = r.2.val+(i+e j) := by omega
    have d : (e j).natAbs = Nat.dist k.val j.val := by unfold Nat.dist; omega
    unfold f
    rw [localEntry_eq r h m off,d]
    rfl
  exact sum ▸ hasSum_sum_of_ne_finset_zero sup

#print axioms localEntry_step
end KiwiLean.R033
