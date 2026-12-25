import KiwiLean.R420.RawInertia
import KiwiLean.R420.PositiveTrace
import KiwiLean.R420.RawTraceLimit
import KiwiLean.R420.RawInertiaLimit

/-! The signed intersection forms on one fixed raw homogeneous
representative space really converge as the ray matrix varies.
No identification of two different quotient rings is posited. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical KiwiLean.R420.Origin MvPolynomial
open Module Matrix Filter Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] {d i r : ℕ}

omit [DecidableEq V] in
theorem positiveTrace_scale (Δ : Complex V) (θ : (Fin d → V → ℝ))
    (tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ) (h : PositiveTrace Δ θ tr) {c : ℝ} (pos : 0<c) :
    PositiveTrace Δ θ (c • tr) := by
  refine ⟨⟨h.1.lower,?_ ,?_⟩,?_⟩
  · intro a ha e
    apply h.1.top a ha
    have e' : c * tr a=0 := e
    exact (mul_eq_zero.mp e').resolve_left pos.ne'
  · intro n hn a ha
    change c * tr a=0
    rw [h.1.low n hn a ha,mul_zero]
  · intro f
    change 0<c*tr (square Δ θ f.val)
    exact mul_pos pos (h.2 f)

theorem signed_raw_limit (Δ : Complex V) (θ : (Fin d → V → ℝ)) (hd : d≠0)
    (size : i+i+r=d)
    (tr : (φ : (Fin d → V → ℝ)) → Canonical.Ring Δ φ →ₗ[ℝ] ℝ)
    (baseTrace : PositiveTrace Δ θ (tr θ))
    (anchor : HomRep V d) (base : rawLinear Δ θ (tr θ) anchor=1)
    (F : Filter ((Fin d → V → ℝ))) (close : F ≤ 𝓝 θ)
    (norm : ∀ᶠ φ in F, rawLinear Δ φ (tr φ) anchor=1)
    (x y : Signature.Reps V i) :
    Tendsto (fun φ => Signature.rawSigned Δ φ 1 (tr φ) i r x y) F
      (𝓝 (Signature.rawSigned Δ θ 1 (tr θ) i r x y)) := by
  let p : HomRep V d := ⟨form (1:V→ℝ)^r*x.val*y.val,
    (mem_homogeneousSubmodule _ _).mpr (by
      have hp := (((form_hom (1:V→ℝ)).pow r).mul
        ((mem_homogeneousSubmodule _ _).mp x.property)).mul
          ((mem_homogeneousSubmodule _ _).mp y.property)
      rwa [one_mul,show r+i+i=d by omega] at hp)⟩
  have top (q : HomRep V d) (zero : rawLinear Δ θ (tr θ) q=0) :
      Canonical.project Δ θ q.val=0 := by
    apply baseTrace.1.top (Canonical.project Δ θ q.val) _ zero
    rw [← component]
    exact ⟨_,q.property,rfl⟩
  have hl := normalized_raw_limit Δ hd θ tr anchor base top F close norm p
  have eq (φ : (Fin d → V → ℝ)) :
      Signature.rawSigned Δ φ 1 (tr φ) i r x y = (-1:ℝ)^i * rawLinear Δ φ (tr φ) p :=
    Signature.raw_poly x y
  simp_rw [eq]
  exact tendsto_const_nhds.mul hl

theorem signed_inertia_at_limit (Δ : Complex V) (θ : (Fin d → V → ℝ)) (hd : d≠0)
    (size : i+i+r=d)
    (tr : (φ : (Fin d → V → ℝ)) → Canonical.Ring Δ φ →ₗ[ℝ] ℝ)
    (baseTrace : PositiveTrace Δ θ (tr θ))
    (anchor : HomRep V d) (base : rawLinear Δ θ (tr θ) anchor=1)
    (F : Filter ((Fin d → V → ℝ))) [NeBot F] (close : F ≤ 𝓝 θ)
    (norm : ∀ᶠ φ in F, rawLinear Δ φ (tr φ) anchor=1)
    {p n : ℕ}
    (generic : ∀ᶠ φ in F, Signature.Inertia (Signature.rawSigned Δ φ 1 (tr φ) i r) p n)
    (rank : finrank ℝ (Signature.rawSigned Δ θ 1 (tr θ) i r).range=p+n) :
    Signature.Inertia (Signature.rawSigned Δ θ 1 (tr θ) i r) p n := by
  let _ := Signature.finite_reps V i
  exact Signature.inertia_limit (finBasis ℝ _) _ _ F
    (signed_raw_limit Δ θ hd size tr baseTrace anchor base F close norm)
    generic Signature.raw_symm rank

#print axioms positiveTrace_scale
#print axioms signed_inertia_at_limit
end KiwiLean.R420.Wall
