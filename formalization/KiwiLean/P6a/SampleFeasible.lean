module

public import KiwiLean.P6a.GraphEntropyBasic
public import KiwiLean.P6a.BoxBasic
public import Mathlib.Data.Fintype.BigOperators

/-! A uniform sample may repeat vertices. Each clique of the pulled-back
graph maps injectively to a clique, so only overweight cliques need to be counted. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

/-- Prescribing one occurrence of each vertex in S leaves at most
m - |S| positions free. -/
private lemma prescribed_count (S : Finset V) (w : S → Fin m) :
    #{f : Fin m → V | ∀ x : S, f (w x) = x.val} ≤ Fintype.card V ^ (m - S.card) := by
  let D := univ.filter (fun f : Fin m → V => ∀ x : S, f (w x) = x.val)
  rcases D.eq_empty_or_nonempty with h | ⟨f,hf⟩
  · change D.card ≤ _
    rw [h,card_empty]
    exact Nat.zero_le _
  have he := (mem_filter.mp hf).2
  have hi : Function.Injective w := by
    intro x y heq
    exact Subtype.ext ((he x).symm.trans ((congrArg f heq).trans (he y)))
  let R := (univ.image w)ᶜ
  have hcard : (univ : Finset (R → V)).card = Fintype.card V ^ (m - S.card) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe]
    unfold R
    rw [card_compl, card_image_of_injective _ hi, card_univ, Fintype.card_coe, Fintype.card_fin]
  rw [← hcard]
  refine card_le_card_of_injOn (fun g (i : R) => g i.val) (fun _ _ => mem_univ _) ?_
  intro g hg k hk h
  funext i
  by_cases hmem : i ∈ univ.image w
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hmem
    exact ((mem_filter.mp hg).2 x).trans ((mem_filter.mp hk).2 x).symm
  · exact congrFun h ⟨i, mem_compl.mpr hmem⟩

/-- A fixed r-set occurs in the range of at most m^r n^(m-r) samples. -/
theorem sample_cover_count (m : ℕ) (S : Finset V) :
    #{f : Fin m → V | S ⊆ univ.image f} ≤ m^S.card * Fintype.card V ^ (m - S.card) := by
  let D (w : S → Fin m) := univ.filter (fun f : Fin m → V => ∀ x : S, f (w x) = x.val)
  have sub : univ.filter (fun f : Fin m → V => S ⊆ univ.image f) ⊆ univ.biUnion D := by
    intro f hf
    have hex (x : S) : ∃ i : Fin m, f i = x.val := by
      obtain ⟨i,_,hi⟩ := mem_image.mp ((mem_filter.mp hf).2 x.property)
      exact ⟨i,hi⟩
    choose w hw using hex
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  apply (card_le_card sub).trans
  simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    card_biUnion_le_card_mul univ D (Fintype.card V ^ (m - S.card))
      (fun w _ => prescribed_count S w)

variable {G : SimpleGraph V} {a : V → ℝ} {ζ : ℝ}

/-- Distinct members of a sample clique have distinct images: an identification
would create a loop in G. The violating sum therefore survives unchanged. -/
private lemma bad_sample {f : Fin m → V} (hf : ¬ Feasible (G.comap f) (a ∘ f)) :
    ∃ r ∈ Icc 1 m, ∃ S ∈ badCliques G a r, S ⊆ univ.image f := by
  unfold Feasible at hf
  push Not at hf
  obtain ⟨T,ht,hs⟩ := hf
  have inj : Set.InjOn f T := by
    intro i hi j hj he
    by_contra hne
    exact (SimpleGraph.comap_adj.mp (ht hi hj hne)).ne he
  have hpos : 1 ≤ T.card := by
    by_contra! h
    have hz : T = ∅ := card_eq_zero.mp (by omega)
    norm_num [hz] at hs
  have hle : T.card ≤ m := by simpa using card_le_univ T
  refine ⟨T.card, mem_Icc.mpr ⟨hpos,hle⟩, T.image f, mem_badCliques.mpr
    ⟨card_image_of_injOn inj, ?_, ?_⟩, image_subset_image (subset_univ T)⟩
  · intro x hx y hy hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact SimpleGraph.comap_adj.mp (ht hi hj (fun h => hne (congrArg f h)))
  · rw [sum_image inj]
    exact hs

/-- Count all infeasible samples by a union bound over the violated cliques. -/
theorem sample_infeasible_count_le
    (hs : ∀ r ∈ Icc 1 m, ((badCliques G a r).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^r) :
    (#{f : Fin m → V | ¬ Feasible (G.comap f) (a ∘ f)} : ℝ) ≤
      (∑ r ∈ Icc 1 m, (m : ℝ)^r) * ζ * Fintype.card (Fin m → V) := by
  let D (S : Finset V) := univ.filter (fun f : Fin m → V => S ⊆ univ.image f)
  let E (r : ℕ) := (badCliques G a r).biUnion D
  have sub : univ.filter (fun f : Fin m → V => ¬ Feasible (G.comap f) (a ∘ f)) ⊆
      (Icc 1 m).biUnion E := by
    intro f hf
    obtain ⟨r, hr, S, hS, hsub⟩ := bad_sample (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨r, hr, mem_biUnion.mpr
      ⟨S,hS,mem_filter.mpr ⟨mem_univ _,hsub⟩⟩⟩
  have hc : ((Icc 1 m).biUnion E).card ≤ ∑ r ∈ Icc 1 m, (E r).card := card_biUnion_le
  apply (Nat.cast_le.mpr ((card_le_card sub).trans hc)).trans
  rw [Nat.cast_sum, sum_mul, sum_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine sum_le_sum fun r hr => ?_
  have hb : (E r).card ≤ (badCliques G a r).card * (m^r * Fintype.card V^(m-r)) := by
    refine card_biUnion_le_card_mul _ D _ fun S hS => ?_
    have he := (mem_badCliques.mp hS).1
    simpa only [he] using sample_cover_count m S
  apply (Nat.cast_le.mpr hb).trans
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right (hs r hr) (by positivity)).trans_eq
  rw [mul_assoc, show (Fintype.card V : ℝ)^r * ((m : ℝ)^r * (Fintype.card V : ℝ)^(m-r)) =
    (m : ℝ)^r * (Fintype.card V : ℝ)^m by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (mem_Icc.mp hr).2], ← mul_assoc, mul_comm ζ]

/-- The probability of an infeasible uniform sample is at most a constant
depending only on its size, times the density tolerance. -/
theorem sample_infeasible_le [Nonempty V]
    (hs : ∀ r ∈ Icc 1 m, ((badCliques G a r).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^r) :
    (#{f : Fin m → V | ¬ Feasible (G.comap f) (a ∘ f)} : ℝ) /
      Fintype.card (Fin m → V) ≤ (∑ r ∈ Icc 1 m, (m : ℝ)^r) * ζ :=
  (div_le_iff₀ (by positivity)).mpr (sample_infeasible_count_le hs)

end KiwiLean.P6a
