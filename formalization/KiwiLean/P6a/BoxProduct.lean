module

public import KiwiLean.P6a.GraphEntropy
public import KiwiLean.P6a.SampleDensity
public import KiwiLean.P6a.BoxCover
public import KiwiLean.P6a.SampleFeasible

/-!
Product bounds for a polynomial cover of the clique polytope. Sampling
with replacement permits a bound uniform in the size of the graph.
-/

@[expose] public section
namespace KiwiLean.P6a
open Finset Real
open scoped Classical
noncomputable section

namespace BoxProduct

variable {h : ℝ → ℝ} {p ε δ η : ℝ} {m R : ℕ}

/-- The two exceptional events each have probability at most η. Elsewhere
the sum of logarithms is at most -c, and it never exceeds zero. -/
private lemma mean_le {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (P Q : Finset Ω) (u : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hP : (P.card : ℝ) / Fintype.card Ω ≤ η)
    (hQ : (Q.card : ℝ) / Fintype.card Ω ≤ η)
    (hu : ∀ i, u i ≤ 0) (hg : ∀ i, i ∉ P → i ∉ Q → u i ≤ -c) :
    (∑ i, u i) / Fintype.card Ω ≤ -c + 2 * η * c := by
  have hn : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ i, u i) ≤ ∑ i, (-c + (if i ∈ P then c else 0) +
      (if i ∈ Q then c else 0)) := by
    refine sum_le_sum fun i _ ↦ ?_
    split_ifs with h₁ h₂ h₂
    · linarith only [hu i, hc]
    · linarith only [hu i]
    · linarith only [hu i]
    · simpa only [add_zero] using hg i h₁ h₂
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem,
    univ_inter, univ_inter, sum_const, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, nsmul_eq_mul, card_univ] at hsum
  rw [div_le_iff₀ hn] at hP hQ ⊢
  linarith only [hsum,mul_le_mul_of_nonneg_right hP hc,mul_le_mul_of_nonneg_right hQ hc]

private lemma parameters (H : Scalar.Profile h) (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ p+2*δ ∈ Set.Ioc (0:ℝ) 1 ∧
      0 ≤ h (p+2*δ) ∧ -h (p+2*δ) + 2*η*h (p+2*δ) + ε/4 ≤ -h p + ε := by
  obtain ⟨d,hd,hcont⟩ := Metric.continuousWithinAt_iff.mp
    (H.continuous p ⟨hp,hp'.le⟩) (ε/4) (by positivity)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min (half_pos hd) (half_pos (sub_pos.mpr hp')))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
  have hx : p+2*δ ∈ Set.Ioc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc := hcont hx (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at hc
  have hn : 0 ≤ h (p+2*δ) := (neg_nonneg.mpr (log_nonpos hx.1.le hx.2)).trans (H.log_lower hx)
  let η := ε / (8 * (h (p+2*δ)+1))
  have hη : 0 < η := by unfold η; positivity
  have he : η * (8 * (h (p+2*δ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ,η,hδ,hη,hx,hn,by linarith only [he,hη,hc.1,hε]⟩

private lemma parameters_discrete (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (m R : ℕ) (ζ : ℝ), 0 < m ∧ 0 < R ∧ 0 < ζ ∧
      6 / ((m:ℝ)*δ^2) ≤ η ∧ (∑ r ∈ Icc 1 m, (m:ℝ)^r) * ζ ≤ η ∧
      log (1+(m:ℝ)/R) ≤ ε/4 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (6 / (η*δ^2))
  have hm' : (0:ℝ) < m := lt_trans (by positivity) hm
  obtain ⟨R,hR⟩ := exists_nat_gt (4*(m:ℝ)/ε)
  have hR' : (0:ℝ) < R := lt_trans (by positivity) hR
  let Z := ∑ r ∈ Icc 1 m, (m:ℝ)^r
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ ↦ by positivity
  refine ⟨m,R,η/(Z+1),Nat.cast_pos.mp hm',Nat.cast_pos.mp hR',by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity)).mp hm]
  · change Z * _ ≤ _
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  · refine (log_le_sub_one_of_pos (by positivity : 0 < 1 + (m:ℝ)/R)).trans ?_
    rw [add_sub_cancel_left, div_le_iff₀ hR']
    linarith only [(div_lt_iff₀ hε).mp hR]

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [DecidableEq V] in
private lemma positive_density (G : SimpleGraph V) [DecidableRel G.Adj] : 0 < density G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr
    ⟨(v,v),mem_filter.mpr ⟨mem_univ _,G.irrefl⟩⟩)) (by positivity)

private def normalize (m R : ℕ) (a : V → ℝ) (i : V) : ℝ :=
  (a i + 1/(R:ℝ)) / (1 + (m:ℝ)/R)

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private lemma normalize_mem (hm : 0 < m) (hR : 0 < R) {a : V → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (i : V) :
    0 < normalize m R a i ∧ normalize m R a i ≤ 1 := by
  unfold normalize
  have := (ha i).1
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact add_le_add (ha i).2 (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hm) (by positivity))

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private lemma normalize_feasible {G : SimpleGraph (Fin m)} {a : V → ℝ}
    {f : Fin m → V} (hf : Feasible G (a ∘ f)) :
    Feasible G (normalize m R a ∘ f) := by
  intro S hs
  have hcard : (S.card:ℝ) ≤ m := Nat.cast_le.mpr ((card_le_univ S).trans_eq (Fintype.card_fin m))
  have ht := hf S hs
  simp only [Function.comp_apply, normalize, div_eq_mul_inv, ← sum_mul, sum_add_distrib,
    sum_const, nsmul_eq_mul, one_mul]
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  simp only [Function.comp_apply] at ht
  exact add_le_add ht (mul_le_mul_of_nonneg_right hcard (by positivity))

/-- Uniform samples with replacement give the exact vertex mean. On
samples with density at most p+2δ the entropy inequality applies once
the sample is feasible. -/
private lemma log_estimate {ζ : ℝ} (H : Scalar.Profile h) {G : SimpleGraph V}
    [DecidableRel G.Adj] {a : V → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hs : ∀ r ∈ Icc 1 m, ((badCliques G a r).card : ℝ) ≤ ζ * (Fintype.card V:ℝ)^r)
    (hG : density G ≤ p+δ) (hδ : 0 < δ) (hx : p+2*δ ∈ Set.Ioc (0:ℝ) 1)
    (hc : 0 ≤ h (p+2*δ)) (hm : 0 < m) (hR : 0 < R)
    (h₁ : 6 / ((m:ℝ)*δ^2) ≤ η) (h₂ : (∑ r ∈ Icc 1 m, (m:ℝ)^r) * ζ ≤ η) :
    (∑ i, log (normalize m R a i)) / Fintype.card V ≤ -h (p+2*δ) + 2*η*h (p+2*δ) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let P := univ.filter (fun f : Fin m → V ↦ density G + δ < density (G.comap f))
  let Q := univ.filter (fun f : Fin m → V ↦ ¬ Feasible (G.comap f) (a ∘ f))
  let u (v : V) := log (normalize m R a v)
  have hmu : ∀ f : Fin m → V, (∑ i, u (f i)) ≤ 0 := by
    intro f
    refine sum_nonpos fun i _ ↦ ?_
    have ht := normalize_mem hm hR ha (f i)
    exact log_nonpos ht.1.le ht.2
  have hg (f : Fin m → V) (hp : f ∉ P) (hq : f ∉ Q) :
      (∑ i, u (f i)) ≤ -((m:ℝ)*h (p+2*δ)) := by
    have hv : density (G.comap f) ≤ density G + δ :=
      le_of_not_gt fun h ↦ hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hfe : Feasible (G.comap f) (a ∘ f) :=
      by_contra fun h ↦ hq (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hl := sum_log_le H (G := G.comap f) (z := normalize m R a ∘ f)
      (fun i ↦ (normalize_mem hm hR ha (f i)).1) (normalize_feasible hfe)
    rw [Fintype.card_fin] at hl
    have hv' : density (G.comap f) ≤ p+2*δ := by linarith only [hv,hG]
    have hh := H.anti ⟨positive_density _,hv'.trans hx.2⟩ hx hv'
    exact hl.trans (by
      rw [neg_mul]
      exact neg_le_neg
        (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)))
  have ht := mean_le P Q (fun f ↦ ∑ i, u (f i))
    (mul_nonneg (Nat.cast_nonneg m) hc) ((sample_density_tail G hm hδ).trans h₁)
    ((sample_infeasible_le hs).trans h₂) hmu hg
  rw [sample_mean m u] at ht
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by positivity)).mp
  exact ht.trans_eq (by ring)

omit [DecidableEq V] in
private lemma unscale {a : V → ℝ} (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hR : 0 < R)
    {B C : ℝ} (hm : (∑ i, log (normalize m R a i)) / Fintype.card V ≤ B)
    (hl : log (1+(m:ℝ)/R) ≤ C) :
    (∏ i, (a i + 1/(R:ℝ))) ≤ exp ((Fintype.card V:ℝ) * (B + C)) := by
  have hp (i : V) : 0 < a i + 1/(R:ℝ) := add_pos_of_nonneg_of_pos (ha i).1 (by positivity)
  have he (i : V) : log (normalize m R a i) =
      log (a i + 1/(R:ℝ)) - log (1+(m:ℝ)/R) := log_div (hp i).ne' (by positivity)
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← log_le_iff_le_exp (prod_pos fun i _ ↦ hp i), log_prod fun i _ ↦ (hp i).ne']
  simp_rw [he] at hm
  rw [div_le_iff₀ hn,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hl hn.le]

end BoxProduct

open BoxProduct
/-- Uniform polynomial covers of the clique polytope by positive boxes
of exponentially bounded volume. The tolerance δ and exponent K are
independent of the graph and its number of vertices. -/
theorem box_product {h : ℝ → ℝ} (H : Scalar.Profile h) {p ε : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∃ K : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], density G ≤ p+δ →
      ∃ A : Finset (V → ℝ), A.card ≤ (Fintype.card V+1)^K ∧
        (∀ x, Feasible G x → (∀ i, 0 ≤ x i) → ∃ a ∈ A, ∀ i, x i ≤ a i) ∧
        ∀ a ∈ A, (∀ i, 0 < a i) ∧ ∏ i, a i ≤ exp ((Fintype.card V:ℝ)*(-h p + ε)) := by
  obtain ⟨δ,η,hδ,hη,hx,hc,he⟩ := parameters H hp hp' hε
  obtain ⟨m,R,ζ,hm,hR,hζ,h₁,h₂,hl⟩ := parameters_discrete hδ hη hε
  obtain ⟨K,hK⟩ := box_cover (m := m) hR hζ
  refine ⟨δ,hδ,K,?_⟩
  intro V _ _ _ G _ hG
  obtain ⟨A,hcard,hcover,hs⟩ := hK V G
  let enlarge (a : V → ℝ) (i : V) := a i + 1/(R:ℝ)
  refine ⟨A.image enlarge,card_image_le.trans hcard,?_,?_⟩
  · intro x hx h₀
    obtain ⟨a,ha,hle⟩ := hcover x hx h₀
    exact ⟨enlarge a,mem_image_of_mem enlarge ha,hle⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hb',hs'⟩ := hs b hb
    refine ⟨fun i ↦ add_pos_of_nonneg_of_pos (hb' i).1 (by positivity),?_⟩
    have hu := log_estimate H hb' hs' hG hδ hx hc hm hR h₁ h₂
    exact (unscale hb' hR hu hl).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))

end
end KiwiLean.P6a
