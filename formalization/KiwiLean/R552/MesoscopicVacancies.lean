import KiwiLean.R552.VacancyDeletion

/-! # The mesoscopic vacancy scale in actual bounded deletions

Uniform near-regular degree bounds and the exact one-vertex recurrence
control the extreme vacancy probabilities. No independence assumptions
are used. Constants suffice for the ABSOLUTE §1 estimates.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

theorem freeProbability_pos {x : ℝ} (hx : 0 ≤ x) (A : Finset V) :
    0 < freeProbability G x A := by
  rw [freeProbability_eq_partition_ratio]
  exact div_pos (matchValue_pos _ hx) (matchValue_pos _ hx)

variable [DecidableRel G.Adj]

theorem freeProbability_reciprocal_bounds {x : ℝ} (hx : 0 ≤ x) (u : V) :
    freeProbability G x {u} * (1-x + x*vacancyMean G x (G.neighborFinset u)) ≤ 1 ∧
    1 ≤ freeProbability G x {u} * (1+x + x*vacancyMean G x (G.neighborFinset u)) := by
  have hn : u ∉ G.neighborFinset u := by simp
  have hD := vacancyMean_one_deletion G hx (G.neighborFinset u) hn
  have hp := freeProbability_nonneg G hx {u}
  have ⟨hl,hu⟩ := abs_le.mp hD
  have hr := freeProbability_reciprocal G hx u
  rw [← vacancyMean_eq] at hr
  constructor
  · have H := mul_le_mul_of_nonneg_left
      (show vacancyMean G x (G.neighborFinset u)-1 ≤
        vacancyMean (avoidVertices G {u}) x (G.neighborFinset u) from by linarith only [hl,hp]) hx
    calc
      _ ≤ freeProbability G x {u} * (1+x * vacancyMean (avoidVertices G {u}) x (G.neighborFinset u)) :=
        mul_le_mul_of_nonneg_left (by linarith only [H]) hp
      _ = _ := hr.symm
  · have H := mul_le_mul_of_nonneg_left
      (show vacancyMean (avoidVertices G {u}) x (G.neighborFinset u) ≤
        vacancyMean G x (G.neighborFinset u)+1 from by linarith only [hu,hp]) hx
    calc
      _ = freeProbability G x {u} * (1+x * vacancyMean (avoidVertices G {u}) x (G.neighborFinset u)) := hr
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [H]) hp

/-- Two explicit inequalities at the extreme vertices of a closed
near-regular part, retaining the mesoscopic error terms. -/
theorem vacancy_degree_window {x d : ℝ} (hx : 0 ≤ x) (U : Finset V) (hne : U.Nonempty)
    (hclosed : ∀ u ∈ U, G.neighborFinset u ⊆ U)
    (hdegree : ∀ u ∈ U, d-5 ≤ (G.degree u:ℝ) ∧ (G.degree u:ℝ) ≤ d) :
    ∃ p q : ℝ, 0 < p ∧ q ≤ 1 ∧
      (∀ u ∈ U, p ≤ freeProbability G x {u} ∧ freeProbability G x {u} ≤ q) ∧
      1 ≤ p*(1+x) + x*d*p*q ∧ q*(1-6*x) + x*d*p*q ≤ 1 := by
  let f (u : V) := freeProbability G x {u}
  obtain ⟨a,ha,hA⟩ := Finset.exists_min_image U f hne
  obtain ⟨b,hb,hB⟩ := Finset.exists_max_image U f hne
  let p := f a
  let q := f b
  have hp : 0 < p := freeProbability_pos G hx _
  have hq : 0 ≤ q := freeProbability_nonneg G hx _
  have hp1 : p ≤ 1 := freeProbability_le_one G hx _
  refine ⟨p,q,hp,freeProbability_le_one G hx _,fun u hu => ⟨hA u hu,hB u hu⟩,?_,?_⟩
  · have HE : vacancyMean G x (G.neighborFinset a) ≤ d*q := calc
      _ = ∑ u ∈ G.neighborFinset a, f u := vacancyMean_eq G x _
      _ ≤ ∑ _u ∈ G.neighborFinset a, q := Finset.sum_le_sum fun u hu => hB u (hclosed a ha hu)
      _ = (G.degree a:ℝ)*q := by simp [nsmul_eq_mul,G.card_neighborFinset_eq_degree]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdegree a ha).2 hq
    have H := (freeProbability_reciprocal_bounds G hx a).2
    change 1 ≤ p*(1+x+x*vacancyMean G x (G.neighborFinset a)) at H
    calc
      _ ≤ p*(1+x+x*vacancyMean G x (G.neighborFinset a)) := H
      _ ≤ p*(1+x+x*(d*q)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left HE hx) _) hp.le
      _ = _ := by ring
  · have HE : (d-5)*p ≤ vacancyMean G x (G.neighborFinset b) := calc
      _ ≤ (G.degree b:ℝ)*p := mul_le_mul_of_nonneg_right (hdegree b hb).1 hp.le
      _ = ∑ _u ∈ G.neighborFinset b, p := by simp [nsmul_eq_mul,G.card_neighborFinset_eq_degree]
      _ ≤ ∑ u ∈ G.neighborFinset b, f u := Finset.sum_le_sum fun u hu => hA u (hclosed b hb hu)
      _ = _ := (vacancyMean_eq G x _).symm
    have H := (freeProbability_reciprocal_bounds G hx b).1
    change q*(1-x+x*vacancyMean G x (G.neighborFinset b)) ≤ 1 at H
    have HX := mul_le_mul_of_nonneg_left HE hx
    have HX' := mul_le_mul_of_nonneg_left hp1 hx
    calc
      _ = q*(1-6*x + x*(d*p)) := by ring
      _ ≤ q*(1-x+x*vacancyMean G x (G.neighborFinset b)) := by
        apply mul_le_mul_of_nonneg_left _ hq
        linarith only [HX,HX']
      _ ≤ _ := H

omit [DecidableRel G.Adj] in
private theorem vacancy_extreme_scale {x d θ p q : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hd : 0 < d) (hθ : 0 < θ) (hθU : θ ≤ 1/4) (hscale : x*d*θ^2 = 1)
    (hp : 0 < p) (hPQ : p ≤ q)
    (hL : 1 ≤ p*(1+x) + x*d*p*q) (hU : q*(1-6*x) + x*d*p*q ≤ 1) :
    θ/2 ≤ p ∧ q ≤ 2*θ := by
  have hq : 0 ≤ q := hp.le.trans hPQ
  have hRel : q*(1-6*x) ≤ p*(1+x) := by linarith only [hL,hU]
  have h1 := mul_le_mul_of_nonneg_left (by linarith : 3/4 ≤ 1-6*x) hq
  have h2 := mul_le_mul_of_nonneg_left (by linarith : 1+x ≤ 25/24) hp.le
  have hRel' : q ≤ (3/2)*p := by linarith only [h1,hRel,h2,hp.le]
  have hProdU : x*d*p*q ≤ 1 := by
    have hh := mul_nonneg hq (by linarith : 0 ≤ 1-6*x)
    linarith only [hU,hh]
  have hPP : p^2 ≤ θ^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hx hd)
    rw [hscale]
    calc
      _ = (x*d*p)*p := by ring
      _ ≤ (x*d*p)*q := mul_le_mul_of_nonneg_left hPQ (by positivity)
      _ ≤ _ := hProdU
  have hpθ : p ≤ θ := by
    by_contra hn
    have HH := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (by linarith only [hp,hθ] : 0 < p+θ)
    nlinarith only [HH,hPP]
  have hP1 : p*(1+x) ≤ 1/2 := calc
    _ ≤ θ*(1+x) := mul_le_mul_of_nonneg_right hpθ (by positivity)
    _ ≤ (1/4)*(25/24) := mul_le_mul hθU (by linarith) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num
  have hProdL : 1/2 ≤ x*d*p*q := by linarith only [hL,hP1]
  refine ⟨?_,by linarith only [hpθ,hRel',hθ]⟩
  by_contra hn
  have hp' : p ≤ θ/2 := (lt_of_not_ge hn).le
  have hq' : q ≤ 3*θ/4 := by linarith only [hRel',hp']
  have HS : p*q ≤ (θ/2)*(3*θ/4) := mul_le_mul hp' hq' hq (by positivity)
  have HT := mul_le_mul_of_nonneg_left HS (by positivity : 0 ≤ x*d)
  have HT' : x*d*p*q ≤ 3/8 := calc
    _ = x*d*(p*q) := by ring
    _ ≤ x*d*((θ/2)*(3*θ/4)) := HT
    _ = (3/8)*(x*d*θ^2) := by ring
    _ = _ := by rw [hscale,mul_one]
  linarith only [HT',hProdL]

theorem avoidVertices_neighborFinset {A : Finset V} {u : V} (hu : u ∉ A) :
    (avoidVertices G A).neighborFinset u = G.neighborFinset u \ A := by
  ext v
  rw [SimpleGraph.mem_neighborFinset,Finset.mem_sdiff,SimpleGraph.mem_neighborFinset]
  change (G.Adj u v ∧ u ∉ A ∧ v ∉ A) ↔ G.Adj u v ∧ v ∉ A
  tauto

theorem vacancy_after_small_deletion {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {x θ : ℝ} (hx : 0 < x) (hxU : x ≤ 1/24)
    (hθ : 0 < θ) (hθU : θ ≤ 1/4) (hscale : x*d*θ^2 = 1)
    (A : Finset V) (hA : A.card ≤ 5) {u : V} (hu : u ∉ A) :
    θ/2 ≤ freeProbability (avoidVertices G A) x {u} ∧
      freeProbability (avoidVertices G A) x {u} ≤ 2*θ := by
  classical
  let U : Finset V := Finset.univ \ A
  have huU : u ∈ U := by simp [U,hu]
  let F := avoidVertices G A
  have hC (a : V) (ha : a ∈ U) : F.neighborFinset a ⊆ U := by
    have haA : a ∉ A := (Finset.mem_sdiff.mp ha).2
    rw [avoidVertices_neighborFinset G haA]
    exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
  have hD (a : V) (ha : a ∈ U) : (d:ℝ)-5 ≤ (F.degree a:ℝ) ∧ (F.degree a:ℝ) ≤ d := by
    have haA : a ∉ A := (Finset.mem_sdiff.mp ha).2
    rw [← F.card_neighborFinset_eq_degree,avoidVertices_neighborFinset G haA]
    have HC := G.card_neighborFinset_eq_degree a
    rw [hreg a] at HC
    have hlow : d ≤ (G.neighborFinset a \ A).card+A.card := by
      have hh := Finset.card_sdiff_add_card_inter (G.neighborFinset a) A
      have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset a) (s₂ := A))
      omega
    have hHi : (G.neighborFinset a \ A).card ≤ d := by
      rw [← HC]
      exact Finset.card_le_card Finset.sdiff_subset
    have hL : d ≤ (G.neighborFinset a \ A).card+5 := by omega
    constructor
    · have hL' : (d:ℝ) ≤ ((G.neighborFinset a \ A).card:ℝ)+5 := by exact_mod_cast hL
      linarith only [hL']
    · exact_mod_cast hHi
  obtain ⟨p,q,hp,_,hF,hL,hU⟩ := vacancy_degree_window F hx.le U ⟨u,huU⟩ hC hD
  have H := vacancy_extreme_scale hx hxU (by exact_mod_cast hd) hθ hθU hscale hp
    ((hF u huU).1.trans (hF u huU).2) hL hU
  exact ⟨H.1.trans (hF u huU).1,(hF u huU).2.trans H.2⟩

#print axioms vacancy_after_small_deletion

end KiwiLean.R552
