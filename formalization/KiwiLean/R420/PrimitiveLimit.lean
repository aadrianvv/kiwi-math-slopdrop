import KiwiLean.R420.NormalizedRawSigns
import KiwiLean.R420.RawInertiaEventual
import KiwiLean.R420.ShellBasis

/-! Primitive positivity on an arbitrary fixed realization follows by
a genuine limit of normalized raw forms of generic realizations of the
same complex, once hard Lefschetz is known at the limit. The exact
shell dimension is used, not an assumed nonsingular limit. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical KiwiLean.R420.Origin Module Filter Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

theorem primitive_sign_limit (Δ : Complex V) (θ : Fin d → V → ℝ)
    (hd : d≠0) (S : Shell Δ d) (ip : Interpolates Δ θ)
    (tr : (φ : Fin d → V → ℝ) → Canonical.Ring Δ φ →ₗ[ℝ] ℝ)
    (baseTrace : PositiveTrace Δ θ (tr θ)) (baseHard : HardLefschetz Δ θ)
    (anchor : HomRep V d) (base : rawLinear Δ θ (tr θ) anchor=1)
    (F : Filter (Fin d → V → ℝ)) [NeBot F] (close : F ≤ 𝓝 θ)
    (norm : ∀ᶠ φ in F, rawLinear Δ φ (tr φ) anchor=1)
    (near : ∀ᶠ φ in F, Interpolates Δ φ ∧ PositiveTrace Δ φ (tr φ) ∧
        HardLefschetz Δ φ ∧ HodgeRiemann Δ φ)
    (i r : ℕ) (size : (i+1)+(i+1)+r=d) :
    ∀ a ∈ linear Δ θ ^ (i+1), (descend Δ θ 1)^(r+1)*a=0 → a≠0 →
       0<(-1:ℝ)^(i+1)*tr θ ((descend Δ θ 1)^r*a*a) := by
  classical
  let B (j s : ℕ) (φ : Fin d → V → ℝ) := Signature.rawSigned Δ φ 1 (tr φ) j s
  have stable (j s : ℕ) (sz : j+j+s=d) :
      ∀ᶠ φ in F, Signature.Inertia (B j s φ)
        (Signature.pos (B j s θ)) (Signature.neg (B j s θ)) := by
    have rr : ∀ᶠ φ in F, finrank ℝ (B j s φ).range=finrank ℝ (B j s θ).range := by
      filter_upwards [near] with φ h
      rw [Signature.raw_rank h.1 h.2.1.1 sz (h.2.2.1 j s sz),
        Signature.raw_rank ip baseTrace.1 sz (baseHard j s sz)]
      change finrank ℝ (linear Δ φ ^ j : Submodule ℝ _) =
        finrank ℝ (linear Δ θ ^ j : Submodule ℝ _)
      rw [← S.level_card h.1 h.2.1 j,← S.level_card ip baseTrace j]
    let _ := Signature.finite_reps V j
    exact Signature.inertia_eventual (finBasis ℝ _) (B j s) (B j s θ) F
      (signed_raw_limit Δ θ hd sz tr baseTrace anchor base F close norm)
      Signature.raw_symm (.of_forall fun _=>Signature.raw_symm) rr
  have eq : ∀ᶠ φ in F, Signature.neg (B (i+1) r θ)=Signature.pos (B i (r+2) θ) := by
    filter_upwards [near,stable (i+1) r size,stable i (r+2) (by omega)] with φ h h₁ h₂
    have e := (Signature.raw_primitive_iff h.1 h.2.1.1 size
      (h.2.2.1 (i+1) r size) (h.2.2.1 i (r+2) (by omega))).mp
      (h.2.2.2 _ h.2.1 (i+1) r size)
    change Signature.neg (B (i+1) r φ)=Signature.pos (B i (r+2) φ) at e
    exact h₁.2.symm.trans (e.trans h₂.1)
  obtain ⟨_,e⟩ := eq.exists
  exact (Signature.raw_primitive_iff ip baseTrace.1 size (baseHard (i+1) r size)
    (baseHard i (r+2) (by omega))).mpr e

#print axioms primitive_sign_limit
end KiwiLean.R420.Wall
