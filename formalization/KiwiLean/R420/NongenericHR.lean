import KiwiLean.R420.PrimitiveLimit
import KiwiLean.R420.GenericRealizationFilter
import KiwiLean.R420.LowDegreeHR

/-! Hodge–Riemann on every actual centered simplicial realization
follows from the full-spark realizations of the same complex, once
hard Lefschetz at the original realization is available. The normalized
trace comparison is on raw homogeneous representatives. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Filter Topology MvPolynomial Origin
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}

omit [DecidableEq V] [Nonempty V] in
theorem hard_of_hr_trace {Δ : Complex V} {θ : Fin d → V → ℝ}
    (tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ) (t : PositiveTrace Δ θ tr) (hr : HodgeRiemann Δ θ) :
    HardLefschetz Δ θ := by
  rintro i r size ⟨a,ha⟩ zero
  apply Subtype.ext
  change (descend Δ θ 1)^r*a=0 at zero
  change a=0
  by_contra nz
  have pos := hr tr t i r size a ha (by rw [pow_succ',mul_assoc,zero,mul_zero]) nz
  rw [zero,zero_mul,map_zero,mul_zero] at pos
  exact lt_irrefl _ pos

theorem hr_from_generic (Δ : Complex V) (θ : Fin d → V → ℝ)
    (hd : d≠0) (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ)))=d+1)
    (S : Shell Δ d) (ip : Interpolates Δ θ) (baseHard : HardLefschetz Δ θ)
    (generic : ∀ φ : Fin d → V → ℝ, GenericRealization Δ φ → HodgeRiemann Δ φ) :
    HodgeRiemann Δ θ := by
  classical
  intro t ht i r size a ha zero nz
  by_cases iz : i=0
  · subst i
    have rr : r=d := by omega
    subst r
    exact primitive_zero p z full t ht a ha zero nz
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero iz
  let G : Set (Fin d → V → ℝ) := {φ | GenericRealization Δ φ}
  let F : Filter (Fin d → V → ℝ) := 𝓝[G] θ
  have cover (s : Finset V) (hs : Δ.face s) : ∃ f, s⊆f ∧ Δ.face f ∧ f.card=d := by
    obtain ⟨f,_,sub⟩ := S.cover s hs
    exact ⟨f.val,sub,f.property.1,f.property.2⟩
  let _ : NeBot F := generic_realization_filter Δ θ z (Section.dim full) p ip cover
  have close : F ≤ 𝓝 θ := nhdsWithin_le_nhds
  obtain ⟨facet,_,_⟩ := S.cover ∅ Δ.empty
  let anchor : HomRep V d := ⟨mon ℝ facet.val,
    (mem_homogeneousSubmodule _ _).mpr (by
      have h := IsHomogeneous.prod facet.val (X (R:=ℝ)) (fun _=>1)
        (fun v _=>isHomogeneous_X ℝ v)
      simpa [mon,facet.property.2] using h)⟩
  have anchor_read (φ : Fin d → V → ℝ) (s : Canonical.Ring Δ φ →ₗ[ℝ] ℝ) :
      rawLinear Δ φ s anchor = s (square Δ φ facet.val) := by
    change s (Canonical.project Δ φ (mon ℝ facet.val))=_
    simp [mon,square,vertex]
  let τ (φ : Fin d → V → ℝ) : Canonical.Ring Δ φ →ₗ[ℝ] ℝ :=
    if eq : φ=θ then eq.symm ▸ t
    else if h : GenericRealization Δ φ then
      Classical.choose (PositiveTrace.exists_trace h.2.2.1 h.2.1 h.2.2.2)
    else 0
  have τbase : τ θ=t := by simp [τ]
  have τpos (φ : Fin d → V → ℝ) (h : GenericRealization Δ φ) : PositiveTrace Δ φ (τ φ) := by
    by_cases e : φ=θ
    · subst φ; rw [τbase]; exact ht
    · simp only [τ,dite_eq_right e,dite_eq_left h]
      exact Classical.choose_spec (PositiveTrace.exists_trace h.2.2.1 h.2.1 h.2.2.2)
  let u (φ : Fin d → V → ℝ) : Canonical.Ring Δ φ →ₗ[ℝ] ℝ :=
    (rawLinear Δ φ (τ φ) anchor)⁻¹ • τ φ
  have anchor_pos (φ : Fin d → V → ℝ) (h : PositiveTrace Δ φ (τ φ)) :
      0<rawLinear Δ φ (τ φ) anchor := by rw [anchor_read]; exact h.2 facet
  have scale_pos (φ : Fin d → V → ℝ) (h : PositiveTrace Δ φ (τ φ)) :
      PositiveTrace Δ φ (u φ) := positiveTrace_scale Δ φ _ h (inv_pos.mpr (anchor_pos φ h))
  have norm (φ : Fin d → V → ℝ) (h : PositiveTrace Δ φ (τ φ)) :
      rawLinear Δ φ (u φ) anchor=1 := by
    change (rawLinear Δ φ (τ φ) anchor)⁻¹ * rawLinear Δ φ (τ φ) anchor=1
    exact inv_mul_cancel₀ (anchor_pos φ h).ne'
  have tp : PositiveTrace Δ θ (τ θ) := by rw [τbase]; exact ht
  have unorm := norm θ tp
  have unear : ∀ᶠ φ in F, rawLinear Δ φ (u φ) anchor=1 := by
    filter_upwards [self_mem_nhdsWithin (a:=θ) (s:=G)] with φ h
    exact norm φ (τpos φ h)
  have near : ∀ᶠ φ in F, Interpolates Δ φ ∧ PositiveTrace Δ φ (u φ) ∧
        HardLefschetz Δ φ ∧ HodgeRiemann Δ φ := by
    filter_upwards [self_mem_nhdsWithin (a:=θ) (s:=G)] with φ h
    have h' : GenericRealization Δ φ := h
    have trh := scale_pos φ (τpos φ h')
    exact ⟨Section.interpolate h'.2.2.1 h'.2.1,trh,
      hard_of_hr_trace _ trh (generic φ h'),generic φ h'⟩
  have res := primitive_sign_limit Δ θ hd S ip u (scale_pos θ tp) baseHard anchor
    unorm F close unear near j r size a ha zero nz
  change 0<(-1:ℝ)^(j+1) * ((rawLinear Δ θ (τ θ) anchor)⁻¹ *
    τ θ ((descend Δ θ 1)^r*a*a)) at res
  have ee : (-1:ℝ)^(j+1) * ((rawLinear Δ θ (τ θ) anchor)⁻¹ *
    τ θ ((descend Δ θ 1)^r*a*a)) =
      ((-1:ℝ)^(j+1)*t ((descend Δ θ 1)^r*a*a))*(rawLinear Δ θ (τ θ) anchor)⁻¹ := by
    rw [τbase]
    ring
  rw [ee] at res
  exact pos_of_mul_pos_left res (inv_nonneg.mpr (anchor_pos θ tp).le)

#print axioms hr_from_generic
end KiwiLean.R420.Wall
