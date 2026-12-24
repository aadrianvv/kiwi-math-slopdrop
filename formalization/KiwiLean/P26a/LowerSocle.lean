module

public import KiwiLean.P26a.SocleLink

public section

/-!
# No lower socle on a homology sphere

A homogeneous element killed by all variables restricts to a socle
element on each vertex link. Below the top of the link it vanishes by
induction. At the top of the link use injectivity of multiplication by
the apex variable. The cochain argument then detects the element in the
original ring.

This proves the remaining part of the standard face-ring input. The
only external hypothesis of the final rigidity theorem is the
Karu–Xiao sum-of-variables assertion over the parameter field.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial Canonical RigidityMatrix

universe u

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] [HomologyField F]
    {Δ : Complex V} {d k : ℕ} {θ : Fin d → V → F} {p : MvPolynomial V F}

theorem no_socle (h : Complex.HomologySphere d Δ) (piv : Pivots Δ θ)
    (lt : k < d) (hom : p.IsHomogeneous k)
    (ann : ∀ v, X v * p ∈ Δ.reduced θ) : p ∈ Δ.reduced θ := by
  classical
  induction d generalizing V with
  | zero => omega
  | succ n ih =>
    obtain ⟨o,inj⟩ := Countable.exists_injective_nat V
    rw [← reduced_empty]
    apply detect inj h.homology (by omega) (local_regularity h piv)
      (by unfold Range; omega) hom
    intro v
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ lt) with lower | eq
    · rw [membership_link piv]
      apply ih (h.of_vertex v) (piv.link v) lower (substitute_pure Δ v _ hom)
      intro w
      have mem : X w.val * p ∈ reduced Δ {v} θ := by
        apply reduced_mono (Finset.empty_subset _)
        rw [reduced_empty]
        exact ann w.val
      rw [membership_link piv,map_mul,substitute_neighbor] at mem
      exact mem
    · subst k
      exact detect_link_top h piv hom (ann v)

theorem lower_socle : LowerSocle.{u} := by
  intro W _ _ Γ h
  let ψ := Canonical.project Γ (parameters W)
  intro k lt x hx ann
  rw [← component] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply no_socle h (parameter_pivots h.homology.dim) lt
    ((mem_homogeneousSubmodule _ _).mp hp)
  intro v
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ψ (X v * p) = 0
  rw [map_mul,mul_comm]
  exact ann _ (Submodule.subset_span (Set.mem_range_self v))

theorem standard_face_ring : FaceRingTheorem.{u} := face_ring five_regular lower_socle

theorem rigidity_of_karu_xiao {W : Type u} [DecidableEq W] [Fintype W]
    {Γ : Complex W} (kx : KaruXiao.{u}) (hd : 5 ≤ d)
    (h : Complex.HomologySphere d Γ) (small : Γ.Small) :
    GenericallyRigid Γ.Edge (d+1) ∧ d+2 ≤ Fintype.card W ∧
      (d+1) * Fintype.card W - (d+2).choose 2 ≤ Γ.edgeCount ∧ g₁ W d ≤ Γ.g₂ d :=
  rigidity_of_socle lower_socle kx hd h small

#print axioms lower_socle
#print axioms standard_face_ring
#print axioms rigidity_of_karu_xiao

end KiwiLean.P26a.FaceRing.Stars
