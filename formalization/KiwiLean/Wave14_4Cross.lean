module

public import KiwiLean.Wave14_4Geometry
import Mathlib.Tactic.NormNum

/-! The explicit signed-coordinate realization of the initial Lambda sphere. -/

@[expose] public section
namespace KiwiLean.Wave14_4

open Finset
open scoped BigOperators

def signedLabel (start i : ℕ) (b : Bool) : ℤ :=
  if b then ((start+i : ℕ) : ℤ) else -((start+i : ℕ) : ℤ)

theorem signedLabel_eq_iff {start i j : ℕ} {a b : Bool} (hstart : 0 < start) :
    signedLabel start i a = signedLabel start j b ↔ i = j ∧ a = b := by
  cases a <;> cases b <;> simp [signedLabel] <;> omega

theorem signedFacets_label_map {start r : ℕ} {f : Facet}
    (hf : f ∈ signedFacets start r) :
    ∃ σ : Fin r → Bool, ∀ v, v ∈ f ↔ ∃ i : Fin r, v = signedLabel start i (σ i) := by
  induction r generalizing f with
  | zero =>
    have hf' : f = ∅ := mem_singleton.mp hf
    subst f
    exact ⟨Fin.elim0, fun v => by simp⟩
  | succ r ih =>
    have step (b : Bool) (hb : f ∈ coneFacets (signedFacets start r) (signedLabel start r b)) :
        ∃ σ : Fin (r+1) → Bool, ∀ v, v ∈ f ↔ ∃ i : Fin (r+1),
          v = signedLabel start i (σ i) := by
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hb
      obtain ⟨σ, hσ⟩ := ih hg
      refine ⟨Fin.lastCases b σ, fun v => ?_⟩
      constructor
      · intro hv
        rcases mem_insert.mp hv with hv | hv
        · exact ⟨Fin.last r, by simpa using hv⟩
        · obtain ⟨j, hj⟩ := (hσ v).mp hv
          exact ⟨j.castSucc, by simpa using hj⟩
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact mem_insert.mpr (Or.inl (by simpa using hi))
        | cast j =>
          exact mem_insert.mpr (Or.inr ((hσ v).mpr ⟨j, by simpa using hi⟩))
    rw [signedFacets] at hf
    rcases mem_union.mp hf with hf | hf
    · exact step true hf
    · exact step false hf

def crossPoint (start r : ℕ) (v : ℤ) : Fin r → ℝ :=
  fun i => if v = signedLabel start i true then 1 else if v = signedLabel start i false then -1 else 0

def coordinateSign (b : Bool) : ℝ := if b then 1 else -1

theorem crossPoint_apply {start r : ℕ} (hstart : 0 < start) (i j : Fin r) (b : Bool) :
    crossPoint start r (signedLabel start i b) j = if i = j then coordinateSign b else 0 := by
  simp only [crossPoint, signedLabel_eq_iff hstart, Fin.val_inj]
  by_cases hij : i = j <;> cases b <;> simp [hij, coordinateSign]

/-- Every signed facet selects one unit vector, with either sign, from each coordinate axis. -/
theorem signedFacets_crossPoint {start r : ℕ} (hstart : 0 < start) {f : Facet}
    (hf : f ∈ signedFacets start r) :
    AffineIndependent ℝ (fun i : f => crossPoint start r i) ∧
      ∃ (L : (Fin r → ℝ) →ₗ[ℝ] ℝ) (b : ℝ),
        (∀ v ∈ f, L (crossPoint start r v) + b = 0) ∧
        ∀ v ∈ vertexLabels (signedFacets start r), v ∉ f → 0 < L (crossPoint start r v) + b := by
  classical
  obtain ⟨σ, hσ⟩ := signedFacets_label_map hf
  let lab (i : Fin r) : ℤ := signedLabel start i (σ i)
  have hpos (i : Fin r) : lab i ∈ f := (hσ _).mpr ⟨i, rfl⟩
  have hLI : LinearIndependent ℝ (fun i => crossPoint start r (lab i)) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have he := congrFun hw i
    change (∑ j, w j • crossPoint start r (lab j)) i = (0 : Fin r → ℝ) i at he
    simp only [Finset.sum_apply, Pi.smul_apply, lab, crossPoint_apply hstart, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] at he
    rcases mul_eq_zero.mp he with he | he
    · exact he
    · cases h : σ i <;> simp [coordinateSign, h] at he
  choose idx hidx using fun v : f => (hσ v).mp v.property
  have hinj : Function.Injective idx := by
    intro a b he
    exact Subtype.ext ((hidx a).trans (he ▸ (hidx b).symm))
  have hi : LinearIndependent ℝ (fun v : f => crossPoint start r v) := by
    convert hLI.comp idx hinj using 1
    funext v
    exact congrArg (crossPoint start r) (hidx v)
  constructor
  · rw [affineIndependent_iff_of_fintype]
    intro w hsum hw
    rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hw
    exact Fintype.linearIndependent_iff.mp hi w hw
  · let L : (Fin r → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin r, (-coordinateSign (σ i)) • LinearMap.proj i
    have hval (i : Fin r) (b : Bool) :
        L (crossPoint start r (signedLabel start i b)) + 1 =
          if b = σ i then 0 else 2 := by
      simp only [L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        crossPoint_apply hstart, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
        mem_univ, ite_true]
      cases hb : b <;> cases hs : σ i <;> norm_num [coordinateSign, hb, hs]
    refine ⟨L, 1, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, rfl⟩ := (hσ v).mp hv
      rw [hval, ite_eq_left rfl]
    · intro v hv hn
      obtain ⟨g, hg, hv⟩ := mem_biUnion.mp hv
      obtain ⟨τ, hτ⟩ := signedFacets_label_map hg
      obtain ⟨i, rfl⟩ := (hτ v).mp hv
      have hne : τ i ≠ σ i := by
        intro he
        exact hn (he ▸ hpos i)
      rw [hval, ite_eq_right hne]
      norm_num

theorem signedFacets_affine_realization (start r : ℕ) (hstart : 0 < start) :
    AffineFacetRealization r (signedFacets start r) :=
  ⟨crossPoint start r, fun _ hf => signedFacets_crossPoint hstart hf⟩

/-- The initial Lambda member has the standard signed-coordinate realization. -/
theorem lambda_initial_cross_affine (d : ℕ) :
    AffineFacetRealization (d+1) (lambdaFacets d (d+1)) := by
  rw [lambda_initial_cross]
  exact signedFacets_affine_realization 3 (d+1) (by decide)

#print axioms signedFacets_affine_realization
#print axioms lambda_initial_cross_affine

end KiwiLean.Wave14_4
