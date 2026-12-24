module

public import KiwiLean.R420.Expand

/-! # The angular quotient at one interior point

A chart records the multiplication table in the quotient and the
degree-one and degree-two kernels before quotienting. The projection
onto extra rows is independent of the choice of a lift. -/

public section
noncomputable section
namespace KiwiLean.R420.Origin
open Module Set
set_option autoImplicit false
universe u

variable {ι : Type*} [Fintype ι] {V : Type u} {D T : Type*} [AddCommGroup D] [Module ℝ D]
    [AddCommGroup T] [Module ℝ T] {L B : Submodule ℝ (V → ℝ)}
    {P : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] D} {p : ι → V → ℝ} {a : ι → ℝ}

@[expose] def point (p : ι → V → ℝ) (v : V) : ℝ × (ι → ℝ) := (1,fun i => p i v)

structure Chart (P : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] D) (p : ι → V → ℝ)
    (L : Submodule ℝ (V → ℝ)) (a : ι → ℝ) where
  R : Type u
  [ring : CommRing R]
  [alg : Algebra ℝ R]
  project : (V → ℝ) →ₗ[ℝ] R
  ker : LinearMap.ker project = Submodule.span ℝ (range fun i => p i - a i • 1)
  W : Submodule ℝ R
  image : L.map project = W
  table : Natural.Table W (project 1)
  cancel : ∀ x y, project 1 * x = project 1 * y →
    (x ∈ W → y ∈ W → x = y)
  degree : ∀ x y z, project x * project y = project 1 * project z ↔
    ∃ s, P x y = P 1 z + angular P p 1 a s
  unitKer : Cancels P p 1 a

attribute [instance] Chart.ring Chart.alg

namespace Chart
variable (H : Chart P p L a)

@[expose] def map : L →ₗ[ℝ] H.W :=
  (H.project.comp L.subtype).codRestrict H.W fun x => by
    rw [← H.image]
    exact ⟨_,x.property,rfl⟩

theorem onto : Function.Surjective H.map := by
  intro w
  have m : (w : H.R) ∈ L.map H.project := H.image.ge w.property
  obtain ⟨b,hb,e⟩ := m
  exact ⟨⟨b,hb⟩,Subtype.ext e⟩

theorem law {x y z : L} :
    H.table.mul (H.map x) (H.map y) = H.map z ↔
      ∃ s, P x.val y.val = P 1 z.val + angular P p 1 a s := by
  rw [← H.degree]
  have h := H.table.law (H.map x) (H.map y)
  constructor
  · intro e
    rw [e] at h
    exact h.symm
  intro e
  exact Subtype.ext (H.cancel _ _ (h.trans e) (Submodule.coe_mem _) (H.map z).property)

include H in
theorem represents (x y : L) :
    ∃ w ∈ L, ∃ s, P x.val y.val = P 1 w + angular P p 1 a s := by
  obtain ⟨w,e⟩ := H.onto (H.table.mul (H.map x) (H.map y))
  exact ⟨_,w.property,H.law.mp e.symm⟩

theorem project_dual (f : Dual ℝ (ℝ × (ι → ℝ))) :
    H.project (fun v => f (point p v)) = f (1,a) • H.project 1 := by
  classical
  have line (x : ι → ℝ) : ((1:ℝ),x) = ((1:ℝ),a) +
      ∑ i, (x i - a i) • ((0:ℝ),Pi.single i (1:ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    ext j
    simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
  have eq : (fun v => f (point p v)) - f (1,a) • (1 : V → ℝ) =
      ∑ i, f (0,Pi.single i 1) • (p i - a i • 1) := by
    funext v
    rw [Pi.sub_apply,point,line,map_add,map_sum]
    simp only [map_smul,Pi.smul_apply,Pi.one_apply,Pi.sub_apply,smul_eq_mul,
      Finset.sum_apply,mul_one,add_sub_cancel_left]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← map_smul,← sub_eq_zero,← map_sub,LinearMap.mem_ker.symm,H.ker,eq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

#print axioms project_dual
end Chart
end KiwiLean.R420.Origin
