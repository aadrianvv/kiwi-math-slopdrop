import KiwiLean.P6c.SectorSensitivity
import KiwiLean.P6c.LocalBalance
import KiwiLean.P6c.DegreeFeasibility

/-! Small changes in a degree vector change the scaled sector sum by at
most a fixed constant divided by scale. The scale can be the population or
the leaf count. No sorting or asymptotic assumptions enter this estimate. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A : Type} [DecidableEq A]

/-- Every factor of a sector uses a nonempty prefix. The same offsets and
prefixes work simultaneously for both degree vectors. -/
private theorem sizes_repr (L : List A) : ∀ T : List A,
    ∃ (p : Fin L.length → Finset A) (o : Fin L.length → ℕ),
      (∀ i, (p i).Nonempty) ∧ ∀ d : A → ℕ,
        (Local.sizes d T L).prod = ∏ i : Fin L.length, (o i + (p i).sup d) := by
  induction L with
  | nil =>
    intro T
    refine ⟨fun i => Fin.elim0 i, fun _ => 0, fun i => Fin.elim0 i, ?_⟩
    intro d
    simp [Local.sizes]
  | cons a L ih =>
    intro T
    obtain ⟨p,o,hp,he⟩ := ih (a::T)
    let p' : Fin (L.length+1) → Finset A := Fin.cases (a::T).toFinset p
    let o' : Fin (L.length+1) → ℕ := Fin.cases (a::T).length o
    simp only [List.length_cons]
    refine ⟨p',o',?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨a,by simp [p']⟩
      | succ j => simpa [p'] using hp j
    · intro d
      rw [Local.sizes, List.prod_cons, he, Fin.prod_univ_succ]
      simp [p',o']

private theorem list_sensitivity (d d' : A → ℕ) (K : ℕ) {S δ : ℝ}
    (hS : 0 < S) (hδ : 0 < δ)
    (hd : ∀ a, d a ≤ d' a+K ∧ d' a ≤ d a+K)
    (hlo : ∀ a, δ*S ≤ d a) (hlo' : ∀ a, δ*S ≤ d' a) (L : List A) :
    |S^L.length * (((Local.sizes d [] L).prod:ℝ)⁻¹ -
        ((Local.sizes d' [] L).prod:ℝ)⁻¹)| ≤
      (L.length:ℝ) * (S*K/(δ*S)^2) * (max 1 (1/δ))^L.length := by
  obtain ⟨p,o,hp,he⟩ := sizes_repr L []
  have hscale : S/(δ*S) ≤ max 1 (1/δ) := by
    have H : S/(δ*S) = 1/δ := by field_simp
    rw [H]
    exact le_max_right _ _
  have low (f : A → ℕ) (hf : ∀ a, δ*S ≤ f a) (i : Fin L.length) :
      δ*S ≤ (o i:ℝ) + (p i).sup f := by
    obtain ⟨a,ha⟩ := hp i
    have hm : (f a:ℝ) ≤ (p i).sup f := by exact_mod_cast Finset.le_sup (f:=f) ha
    exact (hf a).trans (hm.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have F (f : A → ℕ) :
      S^L.length * ((Local.sizes f [] L).prod:ℝ)⁻¹ =
        ∏ i : Fin L.length, S/((o i:ℝ) + (p i).sup f) := by
    rw [he, Nat.cast_prod, ← Finset.prod_inv_distrib]
    have hconst : S^L.length = ∏ _i : Fin L.length, S := by simp
    rw [hconst, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_add, div_eq_mul_inv]
  rw [mul_sub, F, F]
  have H := prefix_sector_sensitivity univ p o d d' K S (δ*S) (max 1 (1/δ))
    hS.le (mul_pos hδ hS) (le_max_left _ _) hscale hd
    (fun i _ => low d hlo i) (fun i _ => low d' hlo' i)
  rwa [Finset.card_univ, Fintype.card_fin] at H

/-- Uniform numerator of the cost bound, independent of the scale. -/
def topupCost (r : ℕ) (δ : ℝ) (K : ℕ) : ℝ :=
  (r.factorial:ℝ) * ((r:ℝ) * ((K:ℝ)/δ^2) * (max 1 (1/δ))^r)

variable [Fintype A]

/-- Global sector-sum stability for arbitrary (not necessarily sorted)
degree vectors, allowing a different sign of change at every center. -/
theorem W_sensitivity (d d' : A → ℕ) (K : ℕ) {S δ : ℝ}
    (hS : 0 < S) (hδ : 0 < δ)
    (hd : ∀ a, d a ≤ d' a+K ∧ d' a ≤ d a+K)
    (hlo : ∀ a, δ*S ≤ d a) (hlo' : ∀ a, δ*S ≤ d' a) :
    |S^(Fintype.card A) * (Local.W d - Local.W d')| ≤
      topupCost (Fintype.card A) δ K / S := by
  let c := (Fintype.card A:ℝ) * (S*K/(δ*S)^2) * (max 1 (1/δ))^(Fintype.card A)
  have hc : (Fintype.card (CenterPermutation A):ℝ) * c =
      topupCost (Fintype.card A) δ K / S := by
    have hperm : Fintype.card (CenterPermutation A) = (Fintype.card A).factorial := by
      simpa [CenterPermutation] using Fintype.card_equiv (Fintype.equivFin A).symm
    rw [hperm]
    unfold topupCost c
    have hrat : S*K/(δ*S)^2 = ((K:ℝ)/δ^2) / S := by field_simp
    rw [hrat]
    ring
  unfold Local.W
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hconst : (Fintype.card (CenterPermutation A):ℝ) * c =
      ∑ _σ : CenterPermutation A, c := by simp [nsmul_eq_mul]
  rw [hconst]
  apply Finset.sum_le_sum
  intro σ _
  simpa only [List.length_ofFn,c] using list_sensitivity d d' K hS hδ hd hlo hlo' (List.ofFn σ)

/-- Exact normalization of an actual nested family, in the same field as W. -/
theorem canonical_fraction_eq_W (d : A → ℕ) {N : ℕ} (hN : ∀ a, d a ≤ N) :
    (layerExtensionCount (canonicalNeighbors N d):ℝ) /
      (Fintype.card A + N).factorial = Local.W d := by
  have H := Local.layer_fraction_eq_W (canonicalNeighbors N d) (canonicalNeighbors_nested N d)
  have he : (fun a => (canonicalNeighbors N d a).card) = d :=
    funext (fun a => canonicalNeighbors_card N d a (hN a))
  rwa [Fintype.card_sum, Fintype.card_fin, he] at H

/-- Restoring E ≤ K comparisons gives a genuine competitor at the requested
comparison count, with uniformly small loss in scaled probability. -/
theorem topup_competitor (d : A → ℕ) {N E K : ℕ} {S δ : ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hlo : ∀ a, δ*S ≤ d a)
    (hN : ∀ a, d a ≤ N) (hE : E ≤ K) (hcap : (∑ a, d a)+E ≤ (Fintype.card A)*N) :
    ∃ u : A → ℕ, (∀ a, d a ≤ u a ∧ u a ≤ N ∧ u a ≤ d a + E) ∧
      (∑ a, u a) = (∑ a, d a)+E ∧
      @comparisonCount (Fin N ⊕ A) _ (layerOrder (canonicalNeighbors N u)) = (∑ a, d a)+E ∧
      |S^(Fintype.card A) * (Local.W d -
        (layerExtensionCount (canonicalNeighbors N u):ℝ) / (Fintype.card A+N).factorial)| ≤
        topupCost (Fintype.card A) δ K / S := by
  obtain ⟨u,hs,hu⟩ := top_up_degrees d N E hN hcap
  have hc (a : A) := (hu a).2.1
  refine ⟨u,hu,hs,(canonicalNeighbors_exact_comparisons N u hc).trans hs,?_⟩
  rw [canonical_fraction_eq_W u hc]
  refine W_sensitivity d u K hS hδ ?_ hlo ?_
  · intro a
    obtain ⟨h1,_,h2⟩ := hu a
    omega
  · intro a
    exact (hlo a).trans (by exact_mod_cast (hu a).1)

/-- Once a fixed scaled loss dominates the top-up cost, the original
candidate's extension fraction P is strictly beaten at the exact count. -/
theorem absorb_topup_loss (d : A → ℕ) {N E K : ℕ} {S δ P margin : ℝ}
    (hS : 0 < S) (hδ : 0 < δ) (hlo : ∀ a, δ*S ≤ d a)
    (hN : ∀ a, d a ≤ N) (hE : E ≤ K) (hcap : (∑ a, d a)+E ≤ (Fintype.card A)*N)
    (hloss : S^(Fintype.card A) * P + margin ≤ S^(Fintype.card A) * Local.W d)
    (hcost : topupCost (Fintype.card A) δ K < margin * S) :
    ∃ u : A → ℕ, (∀ a, u a ≤ N) ∧ (∑ a, u a) = (∑ a, d a)+E ∧
      @comparisonCount (Fin N ⊕ A) _ (layerOrder (canonicalNeighbors N u)) = (∑ a, d a)+E ∧
      P < (layerExtensionCount (canonicalNeighbors N u):ℝ) / (Fintype.card A+N).factorial := by
  obtain ⟨u,hu,hs,hc,he⟩ := topup_competitor d hS hδ hlo hN hE hcap
  refine ⟨u,fun a => (hu a).2.1,hs,hc,?_⟩
  have H := lt_of_le_of_lt (abs_le.mp he).2 ((div_lt_iff₀ hS).mpr hcost)
  by_contra! hbad
  have hneg := mul_le_mul_of_nonneg_left hbad (pow_nonneg hS.le (Fintype.card A))
  linarith only [H,hloss,hneg]

#print axioms W_sensitivity
#print axioms canonical_fraction_eq_W
#print axioms topup_competitor
#print axioms absorb_topup_loss
end
end KiwiLean.P6c
