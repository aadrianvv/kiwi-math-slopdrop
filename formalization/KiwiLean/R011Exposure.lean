import KiwiLean.R011AffineFiber

namespace KiwiLean.R011

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- The pattern on a new coordinate block, represented on that block's subtype. -/
def restrictedPattern (V S : Finset α) : Finset {i // i ∈ V} :=
  V.attach.filter (fun i => (i : α) ∈ S)

@[simp] theorem mem_restrictedPattern (V S : Finset α) (i : {j // j ∈ V}) :
    i ∈ restrictedPattern V S ↔ (i : α) ∈ S := by
  simp [restrictedPattern]

/-- One complete conditional exposure step. For each old prefix the offset is
arbitrary; all coefficients on the newly exposed block must be nonzero.
The projected count multiplies by at most the exact two-level bound. -/
theorem card_le_exposure_step (F : Finset (Finset α)) (U V : Finset α)
    (w : {i // i ∈ V} → ℝ) (hw : ∀ i, w i ≠ 0)
    (offset : Finset α → ℝ)
    (hsub : ∀ S ∈ F, S ⊆ U ∪ V)
    (hF : ∀ S ∈ F,
      offset (S ∩ U) + (∑ i ∈ restrictedPattern V S, w i) = 0 ∨
      offset (S ∩ U) + (∑ i ∈ restrictedPattern V S, w i) = 1) :
    F.card ≤ (F.image (fun S => S ∩ U)).card *
      ((V.card + 1).choose ((V.card + 1) / 2)) := by
  classical
  let old (S : Finset α) := S ∩ U
  let P := F.image old
  let K := (V.card + 1).choose ((V.card + 1) / 2)
  have hcount (p : Finset α) : (F.filter (fun S => old S = p)).card ≤ K := by
    let G := F.filter (fun S => old S = p)
    have hinj : Set.InjOn (restrictedPattern V) (↑G : Set (Finset α)) := by
      intro S hS T hT hh
      obtain ⟨hSF, hSp⟩ := Finset.mem_filter.mp (show S ∈ G from hS)
      obtain ⟨hTF, hTp⟩ := Finset.mem_filter.mp (show T ∈ G from hT)
      have hold : old S = old T := hSp.trans hTp.symm
      ext i
      by_cases hV : i ∈ V
      · rw [← mem_restrictedPattern V S ⟨i, hV⟩,
          ← mem_restrictedPattern V T ⟨i, hV⟩, hh]
      · constructor
        · intro hi
          have hU := (mem_union.mp (hsub S hSF hi)).resolve_right hV
          have h : i ∈ old S := mem_inter.mpr ⟨hi, hU⟩
          rw [hold] at h
          exact (mem_inter.mp h).1
        · intro hi
          have hU := (mem_union.mp (hsub T hTF hi)).resolve_right hV
          have h : i ∈ old T := mem_inter.mpr ⟨hi, hU⟩
          rw [← hold] at h
          exact (mem_inter.mp h).1
    have hg := card_binary_affine_fiber (G.image (restrictedPattern V)) w hw (offset p)
      (by
        intro T hT
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        obtain ⟨hSF, hSp⟩ := mem_filter.mp hS
        have h := hF S hSF
        change S ∩ U = p at hSp
        simpa only [hSp] using h)
    simpa only [Finset.card_image_iff.mpr hinj, Fintype.card_coe, K, G] using hg
  have hh : F.card = ∑ p ∈ P, (F.filter (fun S => old S = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ hs => mem_image_of_mem old hs)
  rw [hh]
  calc
    _ ≤ ∑ _p ∈ P, K := Finset.sum_le_sum (fun p _ => hcount p)
    _ = _ := by simp [P, K, old]

/-- The factor on the number of patterns contributed by a block of size `j`. -/
def exposureFactor (j : ℕ) : ℕ := (j + 1).choose ((j + 1) / 2)

/-- A finite sequence of exposure steps, represented from the last block back.
Each family consists of the prefixes surviving all earlier tests. -/
inductive ExposureTrace : Finset (Finset α) → List ℕ → Prop
  | start (F : Finset (Finset α)) (h : F.card ≤ 1) : ExposureTrace F []
  | next (F : Finset (Finset α)) (U V : Finset α) (blocks : List ℕ)
      (w : {i // i ∈ V} → ℝ) (hw : ∀ i, w i ≠ 0)
      (offset : Finset α → ℝ) (hV : 2 ≤ V.card)
      (hsub : ∀ S ∈ F, S ⊆ U ∪ V)
      (hF : ∀ S ∈ F,
        offset (S ∩ U) + (∑ i ∈ restrictedPattern V S, w i) = 0 ∨
        offset (S ∩ U) + (∑ i ∈ restrictedPattern V S, w i) = 1)
      (previous : ExposureTrace (F.image (fun S => S ∩ U)) blocks) :
      ExposureTrace F (V.card :: blocks)

/-- Chain the conditional estimates without assuming independence of the blocks. -/
theorem ExposureTrace.card_le_product {F : Finset (Finset α)} {blocks : List ℕ}
    (h : ExposureTrace F blocks) :
    F.card ≤ (blocks.map exposureFactor).prod := by
  induction h with
  | start F h => simpa using h
  | next F U V blocks w hw offset _ hsub hF _ ih =>
    calc
      _ ≤ (F.image (fun S => S ∩ U)).card * exposureFactor V.card :=
        card_le_exposure_step F U V w hw offset hsub hF
      _ ≤ (blocks.map exposureFactor).prod * exposureFactor V.card :=
        Nat.mul_le_mul_right _ ih
      _ = _ := by simp [Nat.mul_comm]

/-- The factor, divided by the size of its block cube. -/
def exposureDensity (j : ℕ) : ℚ := (exposureFactor j : ℚ) / 2 ^ j

/-- This is exactly the rational factor used by the ACZ replay. -/
theorem exposureDensity_eq (j : ℕ) :
    exposureDensity j =
      2 * ((((2 * ((j + 2) / 2)).choose ((j + 2) / 2)) : ℚ) /
        4 ^ ((j + 2) / 2)) := by
  let k := j / 2
  have hn : j = 2 * k ∨ j = 2 * k + 1 := by dsimp [k]; omega
  rcases hn with h | h <;> rw [h] <;> unfold exposureDensity exposureFactor
  · have h₁ : (2 * k + 1) / 2 = k := by omega
    have h₂ : (2 * k + 2) / 2 = k + 1 := by omega
    rw [h₁, h₂]
    have hs : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rw [← hsub]
      exact Nat.choose_symm (by omega)
    have hp : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ', hs]
      omega
    rw [hp, Nat.cast_mul, pow_mul, pow_succ]
    norm_num
    ring
  · have h₁ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h₂ : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [h₁, h₂, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_succ, pow_mul, pow_succ]
    norm_num
    ring

/-- Iterated exposures bound the normalized density, not just the raw count. -/
theorem ExposureTrace.density_le_product {F : Finset (Finset α)} {blocks : List ℕ}
    (h : ExposureTrace F blocks) :
    (F.card : ℚ) / 2 ^ blocks.sum ≤ (blocks.map exposureDensity).prod := by
  have hs : ((blocks.map exposureFactor).prod : ℚ) / 2 ^ blocks.sum =
      (blocks.map exposureDensity).prod := by
    clear h
    induction blocks with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul,
        pow_add]
      rw [← ih, exposureDensity]
      ring
  rw [← hs]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h.card_le_product

#print axioms card_le_exposure_step
#print axioms ExposureTrace.card_le_product
#print axioms exposureDensity_eq
#print axioms ExposureTrace.density_le_product

end KiwiLean.R011
