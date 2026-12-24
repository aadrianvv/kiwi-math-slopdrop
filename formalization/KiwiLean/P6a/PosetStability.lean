module

public import KiwiLean.P6a.GraphRates
public import KiwiLean.P6a.Orientation
public import KiwiLean.P6a.Stability

/-! Finite stability of both extremal extension counts. Comparability gives
the layered order directly. For the chain order, the volume product gives
the required lower bound on the complementary clique polytope. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real

namespace PosetStability

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

private lemma complement_volume {t : ℝ} (ht : (extensions V : ℝ) ≤ exp t) :
    exp (-t) ≤ gridVolume (compGraph V)ᶜ := by
  have h := volume_product (compGraph V)
  rw [volume_extensions, mul_div_cancel₀ _ (by positivity)] at h
  rw [exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_right ht (gridVolume_nonneg _))

omit [DecidableEq V] in
private lemma upper_density [Nonempty V] [DecidableRel (compGraph V).Adj] {p δ : ℝ}
    (hp : 0 < p) (hd : 0 < δ) (hn : 1 / (Fintype.card V : ℝ) ≤ δ)
    (hc : (1-p-δ) * ((Fintype.card V).choose 2 : ℝ) ≤ comparisons V) :
    density (compGraph V) ≤ p + 2*δ := by
  have hn' : 0 < (Fintype.card V:ℝ) := by positivity
  rw [comp_density]
  refine le_trans (b := p+δ+1/(Fintype.card V:ℝ)) ?_ (by linarith only [hn])
  rw [Nat.cast_choose_two] at hc
  field_simp
  linarith only [hc, mul_pos hp hn', mul_pos hd hn']

omit [DecidableEq V] in
private lemma lower_density [Nonempty V] [DecidableRel (compGraph V)ᶜ.Adj] {p δ : ℝ}
    (hp : 0 < p) (hd : 0 < δ) (hn : 1 / (Fintype.card V : ℝ) ≤ δ)
    (hc : (comparisons V : ℝ) ≤ (p+δ) * ((Fintype.card V).choose 2 : ℝ)) :
    density (compGraph V)ᶜ ≤ p + 2*δ := by
  have hn' : 0 < (Fintype.card V:ℝ) := by positivity
  rw [compl_density]
  refine le_trans (b := δ+(p+δ)) (add_le_add hn ?_) (by linarith)
  rw [Nat.cast_choose_two] at hc
  rw [div_le_iff₀ (by positivity)]
  linarith only [hc, mul_pos hp hn', mul_pos hd hn']

variable {I : Type} [Fintype I] [Nonempty I]

/-- Preserve a positive lower bound on all part sizes and reserve enough
accuracy to orient the multipartite graph. -/
private lemma orientation_error {v : I → ℝ} (hv : ∀ i, 0 < v i) {ε : ℝ} (he : 0 < ε) :
    ∃ a η : ℝ, 0 < a ∧ 0 < η ∧ η ≤ ε ∧ (∀ i, a + η ≤ v i) ∧
      4 * Fintype.card I * η < a^2 ∧ (1 + 4 * Fintype.card I / a) * η ≤ ε := by
  obtain ⟨i,_,hi⟩ := univ.exists_min_image v univ_nonempty
  let a := v i / 2
  have ha : 0 < a := half_pos (hv i)
  obtain ⟨η,hη,hu⟩ := exists_between (show 0 < min ε (min a
    (min (a^2 / (4 * Fintype.card I)) (ε / (1 + 4 * Fintype.card I / a)))) by positivity)
  simp only [lt_min_iff] at hu
  refine ⟨a,η,ha,hη,hu.1.le,fun j => ?_,?_,?_⟩
  · exact (add_le_add le_rfl hu.2.1.le).trans ((add_halves (v i)).le.trans (hi j (mem_univ j)))
  · exact (lt_div_iff₀' (by positivity)).mp hu.2.2.1
  · exact ((lt_div_iff₀' (by positivity)).mp hu.2.2.2).le

end PosetStability
open PosetStability

/-- At the upper extremum the order is close to consecutive antichain
layers of masses v. At the lower extremum it is close to a disjoint
union of chains of these masses. Here p is the target incomparability
density for the first assertion and comparability density for the second. -/
theorem poset_stability {h : ℝ → ℝ} (H : Scalar.Profile h) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (v : I → ℝ) (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1) (hq : ∑ i, v i^2 = p)
    (he : -(∑ i, v i * log (v i)) = h p) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V],
      N ≤ Fintype.card V →
      (((1-p-δ) * ((Fintype.card V).choose 2 : ℝ) ≤ comparisons V →
        exp ((Fintype.card V:ℝ)*(-h p-δ)) ≤ (extensions V : ℝ) / (Fintype.card V).factorial →
        ∃ c : V → I, (∀ i, |partMass c i - v i| ≤ ε) ∧ ∃ o : LinearOrder I,
          (mismatch (· < ·) (fun x y => o.lt (c x) (c y)) : ℝ) ≤ ε*(Fintype.card V:ℝ)^2) ∧
       ((comparisons V : ℝ) ≤ (p+δ) * ((Fintype.card V).choose 2 : ℝ) →
        (extensions V : ℝ) ≤ exp ((Fintype.card V:ℝ)*(h p+δ)) →
        ∃ c : V → I, (∀ i, |partMass c i - v i| ≤ ε) ∧ ∃ o : LinearOrder V,
          (mismatch (· < ·) (fun x y => c x = c y ∧ o.lt x y) : ℝ) ≤ ε*(Fintype.card V:ℝ)^2)) := by
  classical
  obtain ⟨a,η,ha,hη,hηε,hsize,hsmall,hcost⟩ := orientation_error hv hε
  obtain ⟨σ,hσ,M,hM⟩ := graph_stability H hp hp' v (fun i => (hv i).le) hs hq he hη
  let δ := σ/2
  have hd : 0 < δ := half_pos hσ
  have hdσ : 2*δ = σ := mul_div_cancel₀ _ (by norm_num)
  refine ⟨δ,hd,max M ⌈1/δ⌉₊,?_⟩
  intro V _ _ _ hn
  obtain ⟨hm,hn⟩ := max_le_iff.mp hn
  have hn' := (Nat.le_ceil (1/δ)).trans (Nat.cast_le.mpr hn)
  have hnpos : 0 < (Fintype.card V:ℝ) := lt_of_lt_of_le (by positivity) hn'
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hnpos)
  have hfrac : 1 / (Fintype.card V:ℝ) ≤ δ := by
    rw [div_le_iff₀ hnpos, mul_comm]
    exact (div_le_iff₀ hd).mp hn'
  have hvol : exp ((Fintype.card V:ℝ)*(-h p-σ)) ≤ exp ((Fintype.card V:ℝ)*(-h p-δ)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left (half_lt_self hσ).le _) hnpos.le)
  constructor
  · intro hc hcount
    have hg := upper_density hp hd hfrac hc
    rw [hdσ] at hg
    rw [← volume_extensions] at hcount
    obtain ⟨c,hc',hedit⟩ := hM V (compGraph V) hm hg (hvol.trans hcount)
    have hmass (i : I) : a * Fintype.card V ≤ (#{x | c x = i} : ℝ) := by
      have h : a ≤ partMass c i := by linarith only [hsize i, (abs_le.mp (hc' i)).1]
      unfold partMass at h
      convert! (le_div_iff₀ hnpos).mp h using 3
      ext x
      simp
    obtain ⟨o,ho⟩ := orient_layers c ha hη hsmall hmass hedit
    exact ⟨c,fun i => (hc' i).trans hηε,o,ho.trans
      (mul_le_mul_of_nonneg_right hcost (sq_nonneg _))⟩
  · intro hc hcount
    have hg := lower_density hp hd hfrac hc
    rw [hdσ] at hg
    have hl := complement_volume hcount
    rw [show -((Fintype.card V:ℝ)*(h p+δ)) = (Fintype.card V:ℝ)*(-h p-δ) by ring] at hl
    obtain ⟨c,hc',hedit⟩ := hM V (compGraph V)ᶜ hm hg (hvol.trans hl)
    obtain ⟨o,ho⟩ := orient_chains_compl c
    exact ⟨c,fun i => (hc' i).trans hηε,o,(Nat.cast_le.mpr ho).trans
      (hedit.trans (mul_le_mul_of_nonneg_right hηε (sq_nonneg _)))⟩

end KiwiLean.P6a
