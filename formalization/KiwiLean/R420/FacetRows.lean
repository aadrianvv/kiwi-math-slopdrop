module

public import KiwiLean.R420.ShellEval

public section

/-! # A common parameter value meeting every coordinate facet

The columns of each facet form a basis. For all these bases at once,
choose a linear functional nonzero on the interpolation rows of each
vertex of the facet.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

theorem finite_avoidance {I E : Type*} [Finite I] [AddCommGroup E] [Module ℝ E]
    (x : I → E) : ∃ f : Dual ℝ E, ∀ i, x i ≠ 0 → f (x i) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ f : Dual ℝ E, ∀ i ∈ s, x i ≠ 0 → f (x i) ≠ 0 by
    obtain ⟨f,h⟩ := this Finset.univ
    exact ⟨f,fun i => h i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases zero : x i = 0
    · exact ⟨f,fun j hj h => hf j ((Finset.mem_insert.mp hj).resolve_left
        (fun e => h (e.symm ▸ zero))) h⟩
    obtain ⟨g,hg,_⟩ := Submodule.exists_le_ker_of_notMem
      (p:=(⊥ : Submodule ℝ E)) zero
    obtain ⟨t,avoid⟩ := Finset.exists_notMem ((insert i s).image (fun j => -f (x j) / g (x j)))
    refine ⟨f + t • g,fun j hj nz => ?_⟩
    rw [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    intro e
    by_cases gz : g (x j) = 0
    · rw [gz,mul_zero,add_zero] at e
      exact hf j ((Finset.mem_insert.mp hj).resolve_left (fun eq => hg (eq ▸ gz))) nz e
    apply avoid
    exact Finset.mem_image.mpr ⟨j,hj,(div_eq_iff gz).mpr
      (eq_neg_of_add_eq_zero_right e).symm⟩

namespace Facet
variable {V : Type*} [Fintype V] {d : ℕ} {Δ : Complex V} {θ : Fin d → V → ℝ}
    (interp : Interpolates Δ θ)
    (rank : finrank ℝ (Submodule.span ℝ (Set.range θ)) = d)

local notation "H" => Submodule.span ℝ (Set.range θ)
local notation "F" => Facet Δ d

variable (θ)
@[expose] def read (s : Finset V) : H →ₗ[ℝ] (s → ℝ) :=
  (LinearMap.funLeft ℝ ℝ Subtype.val).comp (H).subtype
variable {θ}

include interp

omit [Fintype V] in
theorem row {s : Finset V} (face : Δ.face s) (y : V → ℝ) :
    ∃ b ∈ H, ∀ i ∈ s, b i = y i := by
  obtain ⟨c,hc⟩ := interp s face y
  refine ⟨_,(Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,rfl⟩,?_⟩
  intro i hi
  rw [← hc i hi,Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype V] in
theorem onto {s : Finset V} (face : Δ.face s) : Function.Surjective (read θ s) := by
  intro y
  obtain ⟨b,hb,eq⟩ := row interp face (Function.extend Subtype.val y 0)
  refine ⟨⟨b,hb⟩,funext fun i => ?_⟩
  change b i.val = y i
  rw [eq _ i.property,Subtype.val_injective.extend_apply]

include rank

theorem bound {s : Finset V} (face : Δ.face s) : s.card ≤ d := by
  have le := LinearMap.finrank_le_finrank_of_surjective (onto interp face)
  rwa [finrank_pi,Fintype.card_coe,rank] at le

theorem determines (s : F) {b c : V → ℝ} (hb : b ∈ H) (hc : c ∈ H)
    (eq : ∀ i ∈ s.val, b i = c i) : b = c := by
  have inj : Function.Injective (read θ s.val) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [rank,finrank_pi,Fintype.card_coe,s.property.2])).mpr (onto interp s.property.1)
  exact congrArg Subtype.val (inj (show read θ s.val ⟨_,hb⟩ = read θ s.val ⟨_,hc⟩ from
    funext fun i => eq i.val i.property))

theorem samples : Nonempty (Samples Δ θ) := by
  classical
  choose b mem val using fun (s : F) (i : V) =>
    row interp s.property.1 (fun j => if i = j then 1 else 0)
  obtain ⟨f,hf⟩ := finite_avoidance (fun p : F × V => b p.1 p.2)
  refine ⟨⟨fun s i => f (b s i),fun j => f (θ j),?_,?_⟩⟩
  · intro s i
    constructor
    · intro nz
      by_contra miss
      have z : b s i = 0 := by
        apply determines interp rank s (mem s i) (Submodule.zero_mem _)
        intro j hj
        exact (val s i j hj).trans (ite_eq_right (fun e : i = j => miss (e.symm ▸ hj)))
      exact nz (by rw [z,map_zero])
    intro hi
    apply hf (s,i)
    intro e
    have eq := val s i i hi
    change b s i = 0 at e
    rw [e,Pi.zero_apply,ite_eq_left rfl] at eq
    exact zero_ne_one eq
  intro s j
  have eq : ∑ i, θ j i • b s i = θ j := by
    apply determines interp rank s
    · exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (mem _ _))
    · exact Submodule.subset_span (Set.mem_range_self _)
    intro k hk
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,val s _ _ hk,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have e := congrArg f eq
  simp only [map_sum,map_smul,smul_eq_mul] at e
  exact e

#print axioms samples
end Facet
end KiwiLean.R420
