module

public import KiwiLean.R420.ExtraRows
public import KiwiLean.R420.Reconstruction
import Mathlib.Tactic.Ring

/-! # Edge evaluations on the unreduced face ring

Evaluating at the sum of two coordinate vectors and subtracting the
single-vertex evaluations gives the ordered edge identity. This also
handles a repeated vertex. -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Module P26a.FaceRing MvPolynomial
set_option autoImplicit false

variable {V : Type*} (Δ : Complex V)

@[expose] def raw : MvPolynomial V ℝ →ₐ[ℝ] (MvPolynomial V ℝ ⧸ Δ.ideal ℝ) :=
  Ideal.Quotient.mkₐ _ _

variable [Fintype V]

@[expose] def forms : (V → ℝ) →ₗ[ℝ] MvPolynomial V ℝ where
  toFun := form
  map_add' x y := by simp [form,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [form,Finset.smul_sum,mul_smul]

@[expose] def product :
    (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] (MvPolynomial V ℝ ⧸ Δ.ideal ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => raw Δ (forms x * forms y))
    (by intros; rw [map_add,add_mul,map_add])
    (by intros; rw [map_smul,smul_mul_assoc,map_smul])
    (by intros; rw [map_add,mul_add,map_add])
    (by intros; rw [map_smul,mul_smul_comm,map_smul])

theorem symm (x y : V → ℝ) : product Δ x y = product Δ y x :=
  congrArg (raw Δ) (mul_comm (forms x) (forms y))

variable [DecidableEq V] {Δ}

omit [DecidableEq V] in
private theorem evaluate {s : Finset V} (face : Δ.face s) (a : V → ℝ)
    (support : ∀ i, i ∉ s → a i = 0) :
    ∃ f : Dual ℝ (MvPolynomial V ℝ ⧸ Δ.ideal ℝ), ∀ x y, f (product Δ x y) =
      (∑ i, x i * a i) * (∑ i, y i * a i) := by
  have ok : ∀ g ∈ Δ.ideal ℝ, aeval a g = 0 := by
    suffices h : Δ.ideal ℝ ≤ RingHom.ker (aeval a) from fun _ hg => h hg
    apply Complex.ideal_le
    intro t ht
    obtain ⟨i,hi,out⟩ := Finset.not_subset.mp (fun h => ht.1 (Δ.down h face))
    rw [RingHom.mem_ker,mon,map_prod]
    exact Finset.prod_eq_zero hi (by rw [aeval_X,support _ out])
  refine ⟨(Ideal.Quotient.liftₐ _ (aeval a) ok).toLinearMap,fun x y => ?_⟩
  change aeval a (form x * form y) = _
  simp [form]

theorem edge (v w : V) (e : adjacent Δ v w) :
    ∃ f : Dual ℝ (MvPolynomial V ℝ ⧸ Δ.ideal ℝ), ∀ x y,
      f (product Δ x y) = x v * y w + y v * x w := by
  let δ : V → V → ℝ := fun i j => if i = j then 1 else 0
  have eval (i : V) (x : V → ℝ) : ∑ j, x j * δ i j = x i := by simp [δ]
  obtain ⟨a,ha⟩ := evaluate (Δ.vertex v) (δ v) (by simp [δ,eq_comm])
  obtain ⟨b,hb⟩ := evaluate (Δ.vertex w) (δ w) (by simp [δ,eq_comm])
  obtain ⟨c,hc⟩ := evaluate (show Δ.face {v,w} from e) (δ v + δ w) (by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [δ,Ne.symm hi.1,Ne.symm hi.2])
  refine ⟨c-a-b,fun x y => ?_⟩
  simp only [LinearMap.sub_apply,ha,hb,hc,Pi.add_apply,mul_add,
    Finset.sum_add_distrib,eval]
  ring

#print axioms edge
end KiwiLean.R420.Origin
