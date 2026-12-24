module

public import KiwiLean.P26a.ParameterPivots
public import KiwiLean.P26a.RigidityInputs

public section

/-!
# Regularity of generic parameters on mod-two homology spheres

First eliminate an apex in a nonempty star and induct on the homology
sphere in its link. The polynomial cochain argument gives regularity on
the full face ring from regularity on those stars. This proves the
regularity input to the rigidity theorem.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial Canonical RigidityMatrix

universe u

variable {V F : Type*} [DecidableEq V] [Fintype V] [Field F] {Δ : Complex V} {n : ℕ}

theorem regular_cone {v : V} [Fintype (Δ.Neighbors v)] {s : Finset (Δ.Neighbors v)}
    {θ : Fin (n+1) → V → F} (ne : θ (Fin.last n) v ≠ 0)
    (h : Regular (Δ.link v) s n (remaining Δ v θ)) :
    Regular Δ (join Δ v s) (n+1) θ := by
  induction n with
  | zero =>
    rw [Regular]
    refine ⟨True.intro,?_⟩
    intro p hp
    rw [reduced_zero] at hp ⊢
    exact first_regular (Finset.mem_insert_self _ _) ne hp
  | succ n ih =>
    rw [Regular] at h ⊢
    refine ⟨ih (θ := tail θ) ne h.1,?_⟩
    intro p hp
    rw [elimination Δ v s (tail θ) ne] at hp ⊢
    rw [map_mul, substitute_form] at hp
    exact h.2 _ hp

theorem regular_empty_of {θ : Fin n → V → F} (h : Δ.Regular n θ) :
    Regular Δ ∅ n θ := by
  induction n with
  | zero => rw [Regular]; trivial
  | succ k ih =>
    rw [Complex.Regular] at h
    rw [Regular]
    simp only [reduced_empty]
    exact ⟨ih h.1,h.2⟩

variable [HomologyField F] {θ : Fin n → V → F}

/-- Regularity holds for the whole sphere and for every star, in
every dimension. -/
theorem regularity (h : Complex.HomologySphere n Δ) (piv : Pivots Δ θ) :
    ∀ s, Δ.face s → Regular Δ s n θ := by
  classical
  induction n generalizing V with
  | zero =>
    intro s _
    rw [Regular]; trivial
  | succ n ih =>
    have localReg : LocalRegular Δ θ := by
      intro s hs ne
      obtain ⟨v,hv⟩ := ne
      obtain ⟨t,ht,rfl⟩ := to_join hs hv
      apply regular_cone (piv.nonzero v)
      exact ih (h.of_vertex v) (piv.link v) t ht
    intro s hs
    by_cases ne : s.Nonempty
    · exact localReg s hs ne
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨o,inj⟩ := Countable.exists_injective_nat V
    apply regular_empty_of
    exact global_regular inj h.homology localReg le_rfl

theorem local_regularity (h : Complex.HomologySphere n Δ) (piv : Pivots Δ θ) :
    LocalRegular Δ θ := fun s hs _ => regularity h piv s hs

/-- The five generic forms used in the rigidity argument are regular. -/
theorem five_regular : Regularity.{u} :=
  fun _ h => regular_empty (regularity h (parameter_pivots h.homology.dim) _ (Complex.empty _))

theorem rigidity_of_socle {W : Type u} [DecidableEq W] [Fintype W] {Γ : Complex W} {d : ℕ}
    (low : LowerSocle.{u}) (kx : KaruXiao.{u}) (hd : 5 ≤ d)
    (h : Complex.HomologySphere d Γ) (small : Γ.Small) :
    GenericallyRigid Γ.Edge (d+1) ∧ d+2 ≤ Fintype.card W ∧
      (d+1) * Fintype.card W - (d+2).choose 2 ≤ Γ.edgeCount ∧ g₁ W d ≤ Γ.g₂ d :=
  rigidity_and_counts five_regular low kx hd h small

#print axioms regularity
#print axioms five_regular
#print axioms rigidity_of_socle

end KiwiLean.P26a.FaceRing.Stars
