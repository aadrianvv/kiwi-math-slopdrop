module

public import KiwiLean.P26a.Rigidity

public section

/-!
# Flag spheres and the dimension-five estimate

The flag condition says that every clique is a face. It forces every
minimal nonface to have at most two vertices, hence the main theorem
applies. We also give the motion equations explicitly and record the
numerical bound in the base dimension.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

open RigidityMatrix

variable {V : Type*} [DecidableEq V] {Δ : Complex V} {d : ℕ}

@[expose] def Complex.Flag (Δ : Complex V) : Prop :=
  ∀ s, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Δ.Edge a b) → Δ.face s

theorem Complex.Flag.missing (flag : Δ.Flag) {s : Finset V} (hs : Δ.Missing s) :
    s.card ≤ 2 := by
  by_contra! large
  apply hs.1
  apply flag
  intro a ha b hb ne
  refine ⟨ne,hs.2 {a,b} ?_⟩
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩,?_⟩
  intro eq
  rw [← eq,Finset.card_pair ne] at large
  exact (lt_irrefl _ large)

theorem Complex.Flag.small (flag : Δ.Flag) : Δ.Small :=
  fun _ hs => (flag.missing hs).trans (by decide)

variable [Fintype V]

/-- Chudnovsky–Nevo's rigidity conclusion for flag homology spheres. -/
theorem flag_rigidity (hd : 5 ≤ d) (h : Complex.HomologySphere d Δ) (flag : Δ.Flag) :
    GenericallyRigid Δ.Edge (d+1) :=
  (sphere_rigidity hd h flag.small).1

/-- At every generic real placement each infinitesimal motion is the
restriction of a translation plus a skew linear map. -/
theorem generic_motion (hd : 5 ≤ d) (h : Complex.HomologySphere d Δ) (small : Δ.Small)
    (p u : V → Fin (d+1) → ℝ)
    (indep : AlgebraicIndependent ℚ (fun e : V × Fin (d+1) => p e.1 e.2))
    (motion : ∀ a b, Δ.Edge a b → dotProduct (p a - p b) (u a - u b) = 0) :
    ∃ (b : Fin (d+1) → ℝ) (S : Fin (d+1) → Fin (d+1) → ℝ),
      (∀ i j, S i j = -S j i) ∧ ∀ v i, u v i = b i + dotProduct (S i) (p v) :=
  (sphere_rigidity hd h small).1 p indep u motion

theorem exists_rigid_placement (hd : 5 ≤ d) (h : Complex.HomologySphere d Δ)
    (small : Δ.Small) : ∃ p : V → Fin (d+1) → ℝ, Generic p ∧ Rigid Δ.Edge p := by
  obtain ⟨p,hp⟩ := exists_generic V (d+1)
  exact ⟨p,hp,(sphere_rigidity hd h small).1 p hp⟩

theorem dimension_five (h : Complex.HomologySphere 5 Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge 6 ∧ 6 * Fintype.card V - 21 ≤ Δ.edgeCount ∧
      (Fintype.card V : ℤ) - 6 ≤ Δ.g₂ 5 := by
  obtain ⟨rigid,_,edges,g⟩ := sphere_rigidity (by decide) h small
  refine ⟨rigid,edges,?_⟩
  rw [g₁] at g
  omega

#print axioms flag_rigidity
#print axioms generic_motion
#print axioms exists_rigid_placement
#print axioms dimension_five

end KiwiLean.P26a.FaceRing
