import OrthantRayCutoff
import PolynomialOrthantTail

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def latticeGrade {σ : Type*} [Fintype σ] (x : σ→ℕ) : ℕ := ∑ i,x i

noncomputable def latticeGradeBall {σ : Type*} [Fintype σ] (T : ℕ) : Finset (σ→ℕ) :=
  ((Finset.univ (α := σ→Fin (T+1))).image (fun x i => (x i).val)).filter
    (fun x => latticeGrade x≤T)

theorem mem_latticeGradeBall {σ : Type*} [Fintype σ] (T : ℕ) (x : σ→ℕ) :
    x∈latticeGradeBall T ↔ latticeGrade x≤T := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨?_,h⟩
    let a (i : σ) : Fin (T+1) := ⟨x i, Nat.lt_succ_of_le ((Finset.single_le_sum
      (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)).trans h)⟩
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩

theorem latticeGrade_add {σ : Type*} [Fintype σ] (x y : σ→ℕ) :
    latticeGrade (x+y)=latticeGrade x+latticeGrade y := by
  simp [latticeGrade,Pi.add_apply,Finset.sum_add_distrib]

theorem latticeGrade_nsmul {σ : Type*} [Fintype σ] (x : σ→ℕ) (k : ℕ) :
    latticeGrade (k • x)=k*latticeGrade x := by
  rw [latticeGrade,latticeGrade,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

noncomputable def orthantGradeSum {σ : Type*} [Fintype σ] (F : (σ→ℕ)→ℤ)
    (x : σ→ℕ) (T : ℕ) : ℤ :=
  ∑ a∈(latticeGradeBall T).filter (fun a => x≤a),F a

theorem orthantGradeSum_add {σ : Type*} [Fintype σ] (F G : (σ→ℕ)→ℤ)
    (x : σ→ℕ) (T : ℕ) :
    orthantGradeSum (fun a => F a+G a) x T =
      orthantGradeSum F x T+orthantGradeSum G x T := by
  simp [orthantGradeSum,Finset.sum_add_distrib]

theorem orthantGradeSum_sum {σ ι : Type*} [Fintype σ] (I : Finset ι)
    (F : ι→(σ→ℕ)→ℤ) (x : σ→ℕ) (T : ℕ) :
    orthantGradeSum (fun a => ∑ i∈I,F i a) x T =
      ∑ i∈I,orthantGradeSum (F i) x T := by
  exact Finset.sum_comm

theorem orthantGradeSum_translate {σ : Type*} [Fintype σ] (F : (σ→ℕ)→ℤ)
    (x w : σ→ℕ) (T : ℕ) (hT : latticeGrade w≤T) :
    orthantGradeSum (fun a => if w≤a then F (a-w) else 0) x T =
      orthantGradeSum F (x-w) (T-latticeGrade w) := by
  classical
  unfold orthantGradeSum
  rw [←Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun a _ => a+w) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hx⟩ := Finset.mem_filter.mp ha
    have hg := (mem_latticeGradeBall _ _).mp ha
    have hle : x≤a+w := by
      intro i
      have hh := hx i
      change x i-w i≤a i at hh
      change x i≤a i+w i
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,hle⟩,le_add_left le_rfl⟩
    rw [mem_latticeGradeBall,latticeGrade_add]
    omega
  · intro a _ b _ he
    exact add_right_cancel he
  · intro a ha
    obtain ⟨hxa,hw⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha,hx⟩ := Finset.mem_filter.mp hxa
    have H := (mem_latticeGradeBall _ _).mp ha
    have he : a-w+w=a := by
      funext i
      exact Nat.sub_add_cancel (hw i)
    refine ⟨a-w,Finset.mem_filter.mpr ⟨?_,?_⟩,he⟩
    · rw [mem_latticeGradeBall]
      have h := congrArg latticeGrade he
      rw [latticeGrade_add] at h
      omega
    · intro i
      exact Nat.sub_le_sub_right (hx i) _
  · intro a ha
    have H : a+w-w=a := by funext i; exact Nat.add_sub_cancel _ _
    rw [H]

#print axioms orthantGradeSum_translate
end KiwiLean.P3a
