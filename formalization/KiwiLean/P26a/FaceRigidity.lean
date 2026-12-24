module

public import KiwiLean.P26a.FaceReduction
public import Mathlib.Algebra.CharZero.Infinite

public section

/-!
# Generic rigidity of the graph from the face-ring hypotheses

A finite-dimensional reduction forces the parameters to cover every
vertex. Over an infinite field a lift of z can then be chosen with no
zero coordinate, which allows dehomogenization. All the graded-algebra
and generic-coordinate inputs below are over the original function
field, before adjoining any eigenvalues.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

open MvPolynomial GradedPencil PencilBridge RigidityMatrix

variable {V F L R n T : Type*} [Field L] [Fintype V] [CommRing R] [Algebra L R]
    {P : Pieces L R} {d : ℕ} {θ : Fin d → V → L} {Δ : Complex V}
    (Q : QuotientData Δ θ P)

theorem QuotientData.lift_form (x : P.T) : ∃ f, project Q.a f = x := by
  have hx : x ∈ Submodule.span L (Set.range Q.a) := Q.span.symm ▸ Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun L).mp hx

variable [FiniteDimensional L R] [DecidableEq V]

include Q in
/-- If all parameters vanished at a vertex, the reduction would still
map onto a polynomial ring in that variable. -/
theorem QuotientData.cover (v : V) : ∃ i, θ i v ≠ 0 := by
  by_contra! h
  let φ : MvPolynomial V L →ₐ[L] Polynomial L :=
    aeval fun i => if i = v then Polynomial.X else 0
  have hv : φ (X v) = Polynomial.X := by simp [φ]
  have kill : Δ.reduced θ ≤ RingHom.ker φ := by
    apply sup_le
    · apply Complex.ideal_le
      intro s hs
      have ex : ∃ i ∈ s, i ≠ v := by
        by_contra! hn
        exact hs.1 (Δ.down (t := {v}) (fun i hi => Finset.mem_singleton.mpr (hn i hi))
          (Δ.vertex v))
      obtain ⟨i, hi, ne⟩ := ex
      rw [RingHom.mem_ker, mon, map_prod]
      exact Finset.prod_eq_zero hi (by simp [φ, ne])
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change φ (form (θ i)) = 0
      rw [form, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j = v <;> simp [φ, hj, h]
  let a := vertexEval Q.a (X v)
  have rel : Polynomial.aeval (X v : MvPolynomial V L) (minpoly L a) ∈ Δ.reduced θ := by
    rw [← Q.ker, RingHom.mem_ker, ← Polynomial.aeval_algHom_apply]
    exact minpoly.aeval L a
  have eq := RingHom.mem_ker.mp (kill rel)
  rw [← Polynomial.aeval_algHom_apply, hv, Polynomial.aeval_X_left_apply] at eq
  exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral a) eq

variable [char : CharZero L]

include char in
theorem QuotientData.nonzero_lift (z : P.T) :
    ∃ h, project Q.a h = z ∧ ∀ v, h v ≠ 0 := by
  have lift (s : Finset V) : ∃ h, project Q.a h = z ∧ ∀ v ∈ s, h v ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨h, hh⟩ := Q.lift_form z
      exact ⟨h, hh, by simp⟩
    | insert v s _ ih =>
      obtain ⟨h, hh, hn⟩ := ih
      obtain ⟨i, hi⟩ := Q.cover v
      obtain ⟨c, hc⟩ := (Set.finite_range fun w => -h w / θ i w).exists_notMem
      have zero : project Q.a (θ i) = 0 := by
        rw [← LinearMap.mem_ker, Q.ker_project]
        exact Submodule.subset_span (Set.mem_range_self i)
      refine ⟨h + c • θ i, by rw [map_add, hh, map_smul, zero, smul_zero, add_zero], ?_⟩
      intro w hw he
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
      by_cases hz : θ i w = 0
      · rw [hz, mul_zero, add_zero] at he
        rcases Finset.mem_insert.mp hw with rfl | hs
        · exact hi hz
        · exact hn w hs he
      · apply hc
        exact ⟨w, (div_eq_iff hz).mpr (by rw [add_comm, add_eq_zero_iff_eq_neg] at he; exact he.symm)⟩
  simpa only [Finset.mem_univ, forall_const] using lift Finset.univ

variable [FiniteDimensional L P.R] [FiniteDimensional L P.S] {B : Based n T P}

/-- Socle conditions independent of the bound on missing faces.
The equal middle dimensions are already part of the based data. -/
structure Gorenstein (B : Based n T P) : Prop where
  lower : ∀ k ≤ 4, ∀ a ∈ B.piece k, B.deg a = 0
  top : ∀ a ∈ B.piece 5, B.deg a = 0 → a = 0
  separate : ∀ a : P.T, (∀ b ∈ B.piece 4, B.deg ((a : R) * b) = 0) → a = 0
  dim : Module.finrank L P.T = Module.finrank L (B.piece 4)

variable [Fintype n] [Fintype T] [DecidableEq n] [DecidableEq T] [Nonempty n]
    [Field F] [Algebra F L] [Algebra (MvPolynomial (T ⊕ T) F) L]
    [IsFractionRing (MvPolynomial (T ⊕ T) F) L] [IsScalarTower F (MvPolynomial (T ⊕ T) F) L]

/-- The six-dimensional step of §4 with the missing-face bound on the
complex itself. The usual regularity and duality results on the face
ring and the anisotropy of the middle pairing are hypotheses. -/
theorem six_rigid_of_face_ring {θ : Fin 5 → V → L} (small : Δ.Small)
    (Q : QuotientData Δ θ P) (reg : Δ.Regular 5 θ) (G : Gorenstein B)
    {z : P.T} (g : B.Generic F z)
    (q : V → Fin 6 → ℝ) (hq : AlgebraicIndependent ℚ (fun e : V × Fin 6 => q e.1 e.2)) :
    Rigid Δ.Edge q := by
  obtain ⟨x, hx⟩ := Q.lift_form P.ell
  obtain ⟨h, hh, nz⟩ := Q.nonzero_lift z
  have socle : B.Socle := ⟨Q.low B small, G.lower, G.top, G.separate, G.dim⟩
  have gen : B.Generic F (Q.reduction.q h) := by
    change B.Generic F (project Q.a h)
    rw [hh]
    exact g
  exact six_rigid_real socle Q.reduction reg.linear x h hx gen nz q hq

#print axioms QuotientData.nonzero_lift
#print axioms six_rigid_of_face_ring

end KiwiLean.P26a.FaceRing
