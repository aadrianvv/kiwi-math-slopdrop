module

public import KiwiLean.R192.StrictGeometricPair
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# R192 §2: a positive-measure finite box of distinct directions

If the directional support is not in n lines, select n+1 points
on pairwise distinct lines. Nonparallelism of nonzero real
vectors is witnessed by a nonzero two-coordinate minor. For a
finite tuple all those conditions are open together, so choose
a rectangular neighborhood of the tuple. Every coordinate box
has positive directional mass because it contains a support
point. Any sample in the box still needs at least n+1 lines.
-/

namespace KiwiLean.R192.ProjectiveWitnessBoxes

open Module MeasureTheory Set Classical
open R192.StrictGeometricPair
open scoped Topology

noncomputable section

/-- In an arbitrary vector space, n+1 distinct support lines
can be selected if the support does not admit an n-line cover. -/
theorem exists_separated_tuple {A E : Type*} [AddCommGroup E] [Module ℝ E]
    (dir : A → E) (S : Set A) (nonzero : ∀ u ∈ S, dir u ≠ 0) (n : ℕ)
    (noCover : ¬ CoveredByLines (dir '' S) n) :
    ∃ u : Fin (n+1) → A, (∀ i, u i ∈ S) ∧ Function.Injective (fun i => ℝ ∙ dir (u i)) := by
  let lines : Set (Submodule ℝ E) := (fun u => ℝ ∙ dir u) '' S
  have occurs (P : lines) : ∃ u ∈ S, ℝ ∙ dir u = P.val := P.property
  choose rep rep_mem rep_eq using occurs
  have existsEmbedding : Nonempty (Fin (n+1) ↪ lines) := by
    by_cases hfin : Finite lines
    · let : Fintype lines := Fintype.ofFinite lines
      have cardLarge : n < Fintype.card lines := by
        by_contra hsmall
        apply noCover
        let cover := (Finset.univ : Finset lines).map (Function.Embedding.subtype (· ∈ lines))
        refine ⟨cover, by simpa [cover] using le_of_not_gt hsmall, ?_, ?_⟩
        · intro P hP
          obtain ⟨L, _, rfl⟩ := Finset.mem_map.mp hP
          change finrank ℝ ↥L.val = 1
          rw [show L.val = ℝ ∙ dir (rep L) from (rep_eq L).symm]
          exact finrank_span_singleton (nonzero _ (rep_mem L))
        · rintro _ ⟨u, hu, rfl⟩
          let P : lines := ⟨ℝ ∙ dir u, ⟨u, hu, rfl⟩⟩
          exact ⟨P.val, Finset.mem_map.mpr ⟨P, Finset.mem_univ _, rfl⟩,
            Submodule.mem_span_singleton_self _⟩
      exact Function.Embedding.nonempty_of_card_le (by simpa using cardLarge)
    · let : Infinite lines := not_finite_iff_infinite.mp hfin
      exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding lines)⟩
  obtain ⟨e⟩ := existsEmbedding
  refine ⟨fun i => rep (e i), fun i => rep_mem (e i), ?_⟩
  intro i j equal
  exact e.injective (Subtype.ext ((rep_eq (e i)).symm.trans (equal.trans (rep_eq (e j)))))

/-- In an n-line cover each nonzero vector determines the
one-dimensional target containing it. Distinct lines therefore
require distinct members of the cover. -/
theorem notCovered_of_separated_tuple {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (u : Fin (n+1) → E) (nonzero : ∀ i, u i ≠ 0)
    (separate : Function.Injective (fun i => ℝ ∙ u i)) :
    ¬ CoveredByLines (Set.range u) n := by
  rintro ⟨cover, small, rank, contains⟩
  have occurs (i : Fin (n+1)) : ∃ L ∈ cover, u i ∈ L := contains _ ⟨i,rfl⟩
  choose pick memPick inPick using occurs
  have lineEq (i : Fin (n+1)) : ℝ ∙ u i = pick i :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 (inPick i))
      ((finrank_span_singleton (nonzero i)).trans (rank _ (memPick i)).symm)
  let e (i : Fin (n+1)) : ↥cover := ⟨pick i, memPick i⟩
  have inj : Function.Injective e := by
    intro i j equal
    apply separate
    exact (lineEq i).trans ((congrArg Subtype.val equal).trans (lineEq j).symm)
  have bound : n + 1 ≤ cover.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective e inj
  omega

/-- The scalar certificate for nonparallel directions. -/
def minor {n : ℕ} (x y : Fin n → ℝ) (a b : Fin n) : ℝ :=
  x a * y b - x b * y a

theorem minor_eq_zero_of_line_eq {n : ℕ} {x y : Fin n → ℝ}
    (same : (ℝ ∙ x) = (ℝ ∙ y)) (a b : Fin n) : minor x y a b = 0 := by
  obtain ⟨t, ht⟩ := Submodule.span_singleton_eq_span_singleton.mp same
  rw [← ht]
  simp only [minor, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  ring

theorem exists_minor_ne_zero {n : ℕ} {x y : Fin n → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (different : (ℝ ∙ x) ≠ (ℝ ∙ y)) :
    ∃ a b : Fin n, minor x y a b ≠ 0 := by
  by_contra noMinor
  have all (a b : Fin n) : minor x y a b = 0 := not_not.mp (fun h => noMinor ⟨a,b,h⟩)
  have nonzeroCoordinate : ∃ a, x a ≠ 0 := by
    by_contra no
    apply hx
    funext a
    exact not_not.mp (fun h => no ⟨a,h⟩)
  obtain ⟨a, ha⟩ := nonzeroCoordinate
  let t := y a / x a
  have same : t • x = y := by
    funext b
    rw [Pi.smul_apply, smul_eq_mul, show t = y a / x a from rfl, div_mul_eq_mul_div]
    apply (div_eq_iff ha).2
    exact ((mul_comm _ _).trans (sub_eq_zero.mp (all a b)).symm).trans (mul_comm _ _)
  have ht : t ≠ 0 := fun h => hy (by simpa [h] using same.symm)
  exact different (Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 t ht, same⟩)

section Topological

variable {A : Type*} [TopologicalSpace A] {n m : ℕ}

/-- Separation of the lines of finitely many directions is open
on the actual product of their mark spaces. -/
theorem isOpen_lineSeparated (dir : A → Fin n → ℝ)
    (dc : ∀ k, Continuous (fun u => dir u k)) (nonzero : ∀ u, dir u ≠ 0) :
    IsOpen {u : Fin m → A | Function.Injective (fun i => ℝ ∙ dir (u i))} := by
  let Different := {p : Fin m × Fin m // p.1 ≠ p.2}
  have identify :
      {u : Fin m → A | Function.Injective (fun i => ℝ ∙ dir (u i))} =
        ⋂ p : Different, ⋃ a : Fin n, ⋃ b : Fin n,
          {u : Fin m → A | minor (dir (u p.val.1)) (dir (u p.val.2)) a b ≠ 0} := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro injective p
      exact exists_minor_ne_zero (nonzero _) (nonzero _) (injective.ne p.property)
    · intro existMinor i j equality
      by_contra distinct
      obtain ⟨a,b,cert⟩ := existMinor ⟨(i,j), distinct⟩
      exact cert (minor_eq_zero_of_line_eq equality a b)
  rw [identify]
  apply isOpen_iInter_of_finite
  intro p
  apply isOpen_iUnion
  intro a
  apply isOpen_iUnion
  intro b
  have co (i : Fin m) (k : Fin n) : Continuous (fun u : Fin m → A => dir (u i) k) :=
    (dc k).comp (continuous_apply i)
  change IsOpen {u : Fin m → A |
      dir (u p.val.1) a * dir (u p.val.2) b - dir (u p.val.1) b * dir (u p.val.2) a ≠ 0}
  exact isOpen_ne_fun (((co p.val.1 a).mul (co p.val.2 b)).sub ((co p.val.1 b).mul (co p.val.2 a)))
    continuous_const

variable [MeasurableSpace A]

/-- A rectangular positive-mass event, uniform in all chosen
mark directions in the box, and independent of the later frame. -/
theorem exists_support_boxes (ν : Measure A) (dir : A → Fin n → ℝ)
    (dc : ∀ k, Continuous (fun u => dir u k)) (nonzero : ∀ u, dir u ≠ 0)
    (noCover : ¬ CoveredByLines (dir '' ν.support) n) :
    ∃ U : Fin (n+1) → Set A, (∀ j, IsOpen (U j) ∧ 0 < ν (U j)) ∧
      ∀ u : Fin (n+1) → A, (∀ j, u j ∈ U j) →
        ¬ CoveredByLines (Set.range (fun j => dir (u j))) n := by
  obtain ⟨u, support, separate⟩ := exists_separated_tuple dir ν.support (fun x _ => nonzero x) n noCover
  obtain ⟨U, atPoints, contained⟩ := isOpen_pi_iff'.1 (isOpen_lineSeparated dir dc nonzero)
    u separate
  refine ⟨U, fun j => ⟨(atPoints j).1, ?_⟩, ?_⟩
  · exact (Measure.mem_support_iff_forall (u j)).mp (support j) (U j)
      ((atPoints j).1.mem_nhds (atPoints j).2)
  · intro z inside
    exact notCovered_of_separated_tuple (fun j => dir (z j)) (fun j => nonzero (z j))
      (contained (fun j _ => inside j))

end Topological

end
end KiwiLean.R192.ProjectiveWitnessBoxes
