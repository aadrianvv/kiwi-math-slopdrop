module

public import KiwiLean.P6a.GridUpper
public import KiwiLean.P6a.GridVolume

/-! Transfer stability of a bounded graph statistic from feasible vectors
to graph volume, using uniform sampling and a polynomial box cover. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Filter Real BoxProduct
open scoped Classical
noncomputable section

abbrev GraphStatistic := ∀ {V : Type} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj], ℝ

namespace Statistic

variable {h : ℝ → ℝ} {S : GraphStatistic} {p a B ε δ η c d q ζ : ℝ}
    {m R : ℕ} {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- On good samples the entropy bound can be strengthened by a linear
penalty for a statistic exceeding its target. The coefficient is small
enough that the entire penalty fits in the strict entropy gap. -/
private lemma penalty (H : Scalar.Profile h) (hp : 0 < p) (hp' : p < 1)
    (hq : q ∈ Set.Ioc (0:ℝ) 1) (hpq : p ≤ q) (hc : 0 < c)
    (hgap : c*(B-a) ≤ d)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : density G ≤ q)
    {z : V → ℝ} (hz : ∀ i, 0 < z i) (hf : Feasible G z)
    (hb : S G ≤ B)
    (hg : -(∑ i, log (z i)) ≤ (Fintype.card V:ℝ)*(h p+d) → S G ≤ a) :
    (∑ i, log (z i)) + Fintype.card V*c*(S G-B) ≤
      -((Fintype.card V:ℝ)*(h q+c*(B-a))) := by
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hs : S G ≤ a
  · have hh := H.anti ⟨positive_density _,hG.trans hq.2⟩ hq hG
    linarith only [sum_log_le H hz hf, mul_le_mul_of_nonneg_left hh hn.le,
      mul_le_mul_of_nonneg_left hs (mul_pos hn hc).le]
  have hh := H.anti ⟨hp,hp'.le⟩ hq hpq
  have hu := lt_of_not_ge (mt hg hs)
  linarith only [hu,mul_le_mul_of_nonneg_left hh hn.le,mul_le_mul_of_nonneg_left hgap hn.le,
    mul_le_mul_of_nonneg_left hb (mul_pos hn hc).le]

private lemma estimate (S : GraphStatistic) (H : Scalar.Profile h)
    (hp : 0 < p) (hp' : p < 1) (hq : q ∈ Set.Ioc (0:ℝ) 1) (hpq : p ≤ q)
    (hq' : p+2*δ ≤ q) (hd : 2*δ ≤ d)
    (hc : 0 < c) (hgap : c*(B-a) ≤ d) (hC : 0 ≤ h q+c*(B-a))
    (hB : ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj], S G ≤ B)
    (hg : ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) [DecidableRel G.Adj], density G ≤ p+d →
      ∀ z : W → ℝ, (∀ i, 0 < z i) → Feasible G z →
      -(∑ i, log (z i)) ≤ (Fintype.card W:ℝ)*(h p+d) → S G ≤ a)
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hs : ∀ r ∈ Icc 1 m, ((badCliques G x r).card : ℝ) ≤ ζ * (Fintype.card V:ℝ)^r)
    (hG : density G ≤ p+δ) (hδ : 0 < δ) (hm : 0 < m) (hR : 0 < R)
    (h₁ : 6 / ((m:ℝ)*δ^2) ≤ η) (h₂ : (∑ r ∈ Icc 1 m, (m:ℝ)^r) * ζ ≤ η)
    (ht : a+ε ≤ (∑ f : Fin m → V, S (G.comap f))/(Fintype.card (Fin m → V) : ℝ)) :
    (∑ i, log (normalize m R x i)) / Fintype.card V ≤
      -h q - c*ε + 2*η*(h q+c*(B-a)) := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let P := univ.filter (fun f : Fin m → V ↦ density G + δ < density (G.comap f))
  let Q := univ.filter (fun f : Fin m → V ↦ ¬ Feasible (G.comap f) (x ∘ f))
  let u (v : V) := log (normalize m R x v)
  let t (f : Fin m → V) := (∑ i, u (f i)) + (m:ℝ)*c*(S (G.comap f)-B)
  have hmu : ∀ f, t f ≤ 0 := by
    intro f
    refine add_nonpos (sum_nonpos fun i _ ↦ ?_)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hB _ _)))
    have hu := normalize_mem hm hR hx (f i)
    exact log_nonpos hu.1.le hu.2
  have hgood (f : Fin m → V) (hP : f ∉ P) (hQ : f ∉ Q) :
      t f ≤ -((m:ℝ)*(h q+c*(B-a))) := by
    have hv : density (G.comap f) ≤ density G + δ :=
      le_of_not_gt fun h ↦ hP (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hfe : Feasible (G.comap f) (x ∘ f) :=
      by_contra fun h ↦ hQ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hv' : density (G.comap f) ≤ q := by linarith only [hv,hG,hq']
    have hv'' : density (G.comap f) ≤ p+d := by linarith only [hv,hG,hd]
    have hz (i) := (normalize_mem hm hR hx (f i)).1
    have hf := normalize_feasible (R := R) hfe
    have hu := penalty (S := S) H hp hp' hq hpq hc hgap hv' hz hf
      (hB _ _) (hg _ _ hv'' _ hz hf)
    rw [Fintype.card_fin] at hu
    exact hu
  have hu := mean_le P Q t (mul_nonneg (Nat.cast_nonneg m) hC)
    ((sample_density_tail G hm hδ).trans h₁) ((sample_infeasible_le hs).trans h₂) hmu hgood
  unfold t at hu
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    add_div, sample_mean m u, mul_div_assoc, sub_div, mul_div_cancel_left₀ _
      (by positivity : (Fintype.card (Fin m → V):ℝ) ≠ 0)] at hu
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by positivity)).mp
  change (m:ℝ)*((∑ i, u i)/Fintype.card V) ≤ _
  linarith only [hu,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (m:ℝ)*c)]


/-- The gap at the level of one box survives summation over the cover. -/
private lemma strict_volume {G : SimpleGraph V} [DecidableRel G.Adj]
    {τ u : ℝ} (hτ : 0 < τ) (hδ : δ ≤ τ) (hR : 0 < R)
    (hl : log (1+(m:ℝ)/R) ≤ τ/4)
    {A : Finset (V → ℝ)}
    (hcard : (A.card:ℝ) ≤ exp ((Fintype.card V:ℝ)*τ))
    (hcover : ∀ x, Feasible G x → (∀ i, 0 ≤ x i) → ∃ a ∈ A, ∀ i, x i ≤ a i+1/(R:ℝ))
    (hb : ∀ x ∈ A, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∑ i, log (normalize m R x i)) / Fintype.card V ≤ -u - 4*τ) :
    gridVolume G < exp ((Fintype.card V:ℝ)*(-u-δ)) := by
  let enlarge (x : V → ℝ) (i : V) := x i + 1/(R:ℝ)
  let A' := A.image enlarge
  have hc : ∀ x, Feasible G x → (∀ i, 0 ≤ x i) → ∃ y ∈ A', ∀ i, x i ≤ y i := by
    intro x hx h₀
    obtain ⟨y,hy,hle⟩ := hcover x hx h₀
    exact ⟨enlarge y,mem_image_of_mem enlarge hy,hle⟩
  have hp : ∀ y ∈ A', ∀ i, 0 < y i := by
    intro y hy i
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact add_pos_of_nonneg_of_pos ((hb x hx).1 i).1 (by positivity)
  have he (y) (hy : y ∈ A') : ∏ i, y i ≤ exp ((Fintype.card V:ℝ)*(-u-4*τ+τ/4)) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact unscale (hb x hx).1 hR (hb x hx).2 hl
  have hn : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine lt_of_le_of_lt (gridUpper_of_cover hc hp (sum_le_card_nsmul A' _ _ he)).volume_le ?_
  rw [nsmul_eq_mul]
  have hcard' : (A'.card:ℝ) ≤ exp ((Fintype.card V:ℝ)*τ) :=
    (Nat.cast_le.mpr card_image_le).trans hcard
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcard' (exp_pos _).le)
  rw [← exp_add,exp_lt_exp,← mul_add]
  exact mul_lt_mul_of_pos_left (by linarith only [hδ,hτ]) hn

/-- Choose a sample large enough for both the prescribed statistic
and the exceptional density estimate. -/
private lemma discrete {τ C : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hC : 0 ≤ C) (M : ℕ) :
    ∃ (m R : ℕ) (ζ η : ℝ), M ≤ m ∧ 0 < m ∧ 0 < R ∧ 0 < ζ ∧
      6 / ((m:ℝ)*δ^2) ≤ η ∧ (∑ r ∈ Icc 1 m, (m:ℝ)^r) * ζ ≤ η ∧
      log (1+(m:ℝ)/R) ≤ τ/4 ∧ 2*η*C ≤ τ := by
  let η := min (τ/(2*(C+1))) (6/(((M:ℝ)+1)*δ^2))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨m,R,ζ,hm,hR,hζ,h₁,h₂,hl⟩ := parameters_discrete hδ hη hτ
  refine ⟨m,R,ζ,η,?_,hm,hR,hζ,h₁,h₂,hl,?_⟩
  · have h := h₁.trans (min_le_right _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hδ)).mp
    linarith only [h,sq_pos_of_pos hδ]
  · have h : η ≤ τ/(2*(C+1)) := min_le_left _ _
    linarith only [(le_div_iff₀ (by positivity)).mp h,hη]

end Statistic

/-- Transfer a stability bound for any bounded graph statistic which in
expectation does not decrease appreciably under uniform sampling. -/
theorem volume_statistic {h : ℝ → ℝ} (H : Scalar.Profile h) {p : ℝ}
    (hp : 0 < p) (hp' : p < 1) (S : GraphStatistic) {a B : ℝ}
    (hB : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], S G ≤ B)
    (hs : ∀ η > 0, ∀ᶠ m : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      S G - η ≤ (∑ f : Fin m → V, S (G.comap f))/(Fintype.card (Fin m → V) : ℝ))
    (hg : ∀ η > 0, ∃ d > 0, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], density G ≤ p+d →
      ∀ z : V → ℝ, (∀ i, 0 < z i) → Feasible G z →
      -(∑ i, log (z i)) ≤ (Fintype.card V:ℝ)*(h p+d) → S G ≤ a+η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      exp ((Fintype.card V:ℝ)*(-h p-δ)) ≤ gridVolume G → S G ≤ a+ε := by
  obtain ⟨d,hd,hg⟩ := hg (ε/4) (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hs (ε/4) (by positivity))
  let t := a + ε/4
  let b := max B (a+ε)
  have hbt : 0 < b-t := by unfold b t; linarith only [le_max_right B (a+ε),hε]
  let c := d/(b-t)
  have hc : 0 < c := by unfold c; positivity
  have hgap : c*(b-t) ≤ d := (div_mul_cancel₀ _ hbt.ne').le
  let τ := c*ε/16
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨r,s,hr,hs',hq,h₀,he⟩ := parameters H hp hp' hτ
  let q := p+2*r
  let δ := min τ (min r (d/2))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδτ : δ ≤ τ := min_le_left _ _
  have hδr : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hC : 0 ≤ h q + c*(b-t) := add_nonneg h₀ (mul_pos hc hbt).le
  obtain ⟨m,R,ζ,η,hMm,hm,hR,hζ,h₁,h₂,hl,he'⟩ := Statistic.discrete hδ hτ hC M
  obtain ⟨K,hK⟩ := box_cover (m := m) hR hζ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (polynomial_exp K hτ)
  refine ⟨δ,hδ,N,?_⟩
  intro V _ _ _ G _ hn hG hvol
  by_contra! hbad
  obtain ⟨A,hcard,hcover,hx⟩ := hK V G
  have hcard' : (A.card:ℝ) ≤ ((Fintype.card V:ℝ)+1)^K := by exact_mod_cast hcard
  apply hvol.not_gt
  refine Statistic.strict_volume hτ hδτ hR hl (hcard'.trans (hN _ hn)) hcover ?_
  intro x hx'
  obtain ⟨hx₀,hx₁⟩ := hx x hx'
  have ht := le_trans (show t+ε/2 ≤ S G - ε/4 by unfold t; linarith only [hbad]) (hM m hMm V G)
  have hu := Statistic.estimate S H hp hp' hq (by linarith only [hr]) (by linarith only [hδr])
    (by linarith only [hδd]) hc hgap hC
    (fun W _ _ _ F _ => (hB W F).trans (le_max_left _ _)) hg hx₀ hx₁ hG hδ hm hR h₁ h₂ ht
  refine ⟨hx₀,hu.trans ?_⟩
  have hq' : -h q ≤ -h p + τ := by
    unfold q
    linarith only [he,hτ,mul_nonneg hs'.le h₀]
  change -h q - c*(ε/2) + 2*η*(h q + c*(b-t)) ≤ _
  have ht' : c*ε = 16*τ := by unfold τ; ring
  linarith only [ht',hq',he',hτ]

end
end KiwiLean.P6a
