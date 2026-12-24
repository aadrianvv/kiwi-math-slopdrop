module

public import KiwiLean.P6a.Entropy
public import KiwiLean.P6a.ProfileSupport

/-! Uniform finite reduction of a probability vector with near-optimal
smoothed entropy. The cutoff is independent of the requested accuracy. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar
open Real Finset
noncomputable section

namespace Clip
variable {I : Type} [Fintype I] {K : ℕ} {x : I → ℝ} {M b δ τ Q : ℝ}

private def mass (x : I → ℝ) (c : I → Fin K) (j : Fin K) :=
  ∑ i ∈ univ.filter (fun i => c i = j), x i

private lemma regroup (x : I → ℝ) (c : I → Fin K) (f : Fin K → ℝ) :
    ∑ j, mass x c j * f j = ∑ i, x i * f (c i) := by
  rw [← sum_fiberwise univ c (fun i => x i * f (c i))]
  refine sum_congr rfl fun j _ => ?_
  rw [mass, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

private lemma nonneg (hx : ∀ i, 0 ≤ x i) (c : I → Fin K) (j : Fin K) :
    0 ≤ mass x c j := sum_nonneg fun i _ => hx i

private lemma total (hs : ∑ i, x i = 1) (c : I → Fin K) :
    ∑ j, mass x c j = 1 := (sum_fiberwise univ c x).trans hs

private lemma le_mass (hx : ∀ i, 0 ≤ x i) (c : I → Fin K) (i : I) :
    x i ≤ mass x c (c i) :=
  single_le_sum (f := x) (fun j _ => hx j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

private lemma large [Nonempty I] {H : ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (ht : 0 < τ) (hm : M = exp (-H - 1) / 2) (htm : τ ≤ M) (hd : δ ≤ 1)
    (he : -(∑ i, x i * log (x i + τ)) ≤ H + δ) : ∃ i, M ≤ x i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  have hh : ∑ j, x j * log (x j + τ) ≤ log (x i + τ) := by
    refine (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left
      (log_le_log (add_pos_of_nonneg_of_pos (hx j) ht)
        (add_le_add_left (hi j hj) τ)) (hx j))).trans_eq ?_
    rw [← sum_mul, hs, one_mul]
  have hl := (le_log_iff_exp_le (add_pos_of_nonneg_of_pos (hx i) ht)).mp
    (show -H - 1 ≤ log (x i + τ) by linarith)
  exact ⟨i, by linarith⟩

private lemma choose_labels (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hb : 0 < b) (hk : 1 / b ≤ (K : ℝ)) {r : I} (hr : b ≤ x r) :
    ∃ c : I → Fin K, (∀ i, x i < b → c i = c r) ∧
      ∀ i j, b ≤ x i → b ≤ x j → c i = c j → i = j := by
  let S := univ.filter (fun i => b ≤ x i)
  have hc : (S.card : ℝ) ≤ K := by
    refine le_trans ((le_div_iff₀ hb).mpr ?_) hk
    have hh := S.card_nsmul_le_sum x b (fun _ hi => (mem_filter.mp hi).2)
    rw [nsmul_eq_mul] at hh
    exact hh.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => hx i)).trans_eq hs)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin K)
    (by rw [Fintype.card_fin,Fintype.card_coe]; exact_mod_cast hc)
  let c (i : I) := if h : b ≤ x i then e ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    else e ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  refine ⟨c,fun i hi => by simp [c, hi.not_ge,hr],fun i j hi hj he => ?_⟩
  simp only [c,hi,hj,↓reduceDIte] at he
  exact congrArg Subtype.val (e.injective he)

private def tail (x : I → ℝ) (b : ℝ) := univ.filter (fun i => x i < b)

/-- Merging the light entries can increase the collision probability by
at most twice their mass. -/
private lemma collision [DecidableEq I] (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (c : I → Fin K) (hc : ∀ i j, b ≤ x i → b ≤ x j → c i = c j → i = j) :
    ∑ j, mass x c j ^ 2 ≤ ∑ i, x i ^ 2 + 2 * ∑ i ∈ tail x b, x i := by
  let T := ∑ i ∈ tail x b, x i
  have ht : 0 ≤ T := sum_nonneg fun i _ => hx i
  have hi (i : I) : x i * mass x c (c i) ≤ x i ^ 2 + x i * T +
      (if x i < b then x i else 0) := by
    by_cases h : x i < b
    · have h1 := single_le_sum (f := mass x c) (fun j _ => nonneg hx c j) (mem_univ (c i))
      rw [total hs] at h1
      rw [ite_eq_left h]
      exact (mul_le_of_le_one_right (hx i) h1).trans
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (hx i) ht)))
    · have hsub : univ.filter (fun j => c j = c i) ⊆ insert i (tail x b) := by
        intro j hj
        rcases lt_or_ge (x j) b with hj' | hj'
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hj'⟩)
        · exact mem_insert.mpr (.inl (hc j i hj' (le_of_not_gt h) (mem_filter.mp hj).2))
      have hh := sum_le_sum_of_subset_of_nonneg hsub (f := x) (fun j _ _ => hx j)
      rw [sum_insert (show i ∉ tail x b by simp [tail,h])] at hh
      rw [ite_eq_right h, add_zero, sq, ← mul_add]
      exact mul_le_mul_of_nonneg_left hh (hx i)
  simp_rw [sq (mass x c _)]
  rw [regroup]
  refine (sum_le_sum fun i _ => hi i).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hs, one_mul, ← sum_filter]
  change _ + T + T = _ + 2*T
  ring

/-- For each light entry we gain at least `Q` in the logarithm by merging
into the large entry. The smoothing cost on the other entries is at most `δ`. -/
private lemma reduction (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1)
    (hb : 0 < b) (hbM : 2 * b = M * exp (-Q)) (hm : 0 < M) {r : I} (hr : M ≤ x r)
    (hd : 0 < δ) (ht : 0 < τ) (htb : τ ≤ b) (htd : τ ≤ b * δ)
    (c : I → Fin K) (hc : ∀ i, x i < b → c i = c r) :
    -(∑ j, mass x c j * log (mass x c j)) + Q * ∑ i ∈ tail x b, x i ≤
      -(∑ i, x i * log (x i + τ)) + δ := by
  have hi (i : I) : x i * log (x i + τ) ≤ x i * log (mass x c (c i)) +
      x i * δ - Q * (if x i < b then x i else 0) := by
    have hp := add_pos_of_nonneg_of_pos (hx i) ht
    by_cases h : x i < b
    · have h1 : M ≤ mass x c (c i) := by rw [hc i h]; exact hr.trans (le_mass hx c r)
      have h2 : log (x i + τ) ≤ log (mass x c (c i)) - Q := by
        rw [log_le_iff_le_exp hp, sub_eq_add_neg, exp_add, exp_log (hm.trans_le h1)]
        exact le_trans (show x i + τ ≤ 2 * b by linarith) (hbM.trans_le
          (mul_le_mul_of_nonneg_right h1 (exp_pos _).le))
      rw [ite_eq_left h]
      linarith only [mul_le_mul_of_nonneg_left h2 (hx i), mul_nonneg (hx i) hd.le]
    · have h1 := le_mass hx c i
      have h2 : log (x i + τ) ≤ log (mass x c (c i)) + δ := by
        rw [log_le_iff_le_exp hp, exp_add, exp_log ((hb.trans_le (le_of_not_gt h)).trans_le h1)]
        calc
          _ ≤ x i * (δ + 1) := by
            linarith only [htd, mul_le_mul_of_nonneg_right (le_of_not_gt h) hd.le]
          _ ≤ _ := mul_le_mul h1 (add_one_le_exp _) (by positivity) (nonneg hx _ _)
      rw [ite_eq_right h, mul_zero, sub_zero, ← mul_add]
      exact mul_le_mul_of_nonneg_left h2 (hx i)
  have he := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hs, one_mul, ← mul_sum, ← sum_filter] at he
  rw [regroup x c (fun j => log (mass x c j))]
  unfold tail
  linarith

private lemma control {h : ℝ → ℝ} (H : Profile h) {p C T ε : ℝ} (hC : 0 < C)
    (hs : ∀ q ∈ Set.Ioc (0:ℝ) 1, h p ≤ h q + C * max (q-p) 0)
    (hd : 0 < δ) (he : (5 + 2*C) * δ ≤ ε) (ht : 0 ≤ T)
    (z : Fin K → ℝ) (hz : ∀ j, 0 ≤ z j) (hm : ∑ j, z j = 1)
    (hq : ∑ j, z j ^ 2 ≤ p + δ + 2*T)
    (hl : -(∑ j, z j * log (z j)) + (2*C+1) * T ≤ h p + 2*δ) :
    (∑ j, z j ^ 2) ≤ p + ε ∧ -(∑ j, z j * log (z j)) ≤ h p + ε := by
  have hi : ∑ j, z j ^ 2 ∈ Set.Ioc (0:ℝ) 1 := by
    constructor
    · refine sum_pos' (fun _ _ => sq_nonneg _) ?_
      by_contra! h
      have hh := sum_eq_zero (s := univ) (f := z) fun j hj =>
        le_antisymm (le_of_not_gt fun h' => (h j hj).not_gt (sq_pos_of_pos h')) (hz j)
      linarith
    · refine (sum_le_sum (g := z) fun j hj => ?_).trans_eq hm
      rw [sq]
      exact mul_le_of_le_one_left (hz j) ((single_le_sum (fun i _ => hz i) hj).trans_eq hm)
  have he' := le_trans (hs _ hi) (add_le_add (H.entropy z hz hm)
    (mul_le_mul_of_nonneg_left (max_le (show ∑ j, z j ^ 2 - p ≤ δ + 2*T by linarith)
      (by positivity)) hC.le))
  constructor
  · linarith only [he', he, hl, hq]
  · linarith only [hl, ht, he, mul_nonneg hC.le ht, mul_nonneg hC.le hd.le, hd]

end Clip
open Clip

variable {h : ℝ → ℝ} {p : ℝ}

/-- At fixed collision parameter, one alphabet size suffices for every
accuracy. Map each heavy entry to a separate label and all remaining
entries to the label of one large entry. -/
theorem Profile.clip (H : Profile h) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
    ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (x : I → ℝ),
      (∀ i, 0 ≤ x i) → (∑ i, x i = 1) → (∑ i, x i ^ 2) ≤ p + δ →
      -(∑ i, x i * log (x i + τ)) ≤ h p + δ →
      ∃ c : I → Fin K, let z := fun j => ∑ i ∈ univ.filter (fun i => c i = j), x i
                       (∑ j, z j ^ 2) ≤ p + ε ∧ -(∑ j, z j * log (z j)) ≤ h p + ε := by
  obtain ⟨C,hC,hs⟩ := H.support (p := p) ⟨hp.1,hp.2.le⟩
  let M := exp (-h p - 1) / 2
  let b := M * exp (-(2*C+1)) / 2
  have hm : 0 < M := by unfold M; positivity
  have hb : 0 < b := by unfold b; positivity
  have hbm : b ≤ M := by
    have := mul_le_of_le_one_right hm.le
      (exp_le_one_iff.mpr (show -(2*C+1) ≤ 0 by linarith))
    unfold b
    linarith
  obtain ⟨K,hk⟩ := exists_nat_gt (1/b)
  refine ⟨K, Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 1/b).trans hk), ?_⟩
  intro ε he
  let δ := min 1 (ε / (5+2*C))
  let τ := min b (b * δ)
  have hd : 0 < δ := by unfold δ; positivity
  have ht : 0 < τ := by unfold τ; positivity
  have hde : (5 + 2*C) * δ ≤ ε :=
    (le_div_iff₀' (by positivity : 0 < 5+2*C)).mp (min_le_right _ _)
  refine ⟨τ,ht,δ,hd,?_⟩
  intro I _ _ _ x hx hx1 hxq hxl
  obtain ⟨r,hr⟩ := large hx hx1 ht (H := h p) (M := M) rfl
    ((min_le_left _ _).trans hbm) (min_le_left _ _) hxl
  obtain ⟨c,hc,hc'⟩ := choose_labels hx hx1 hb hk.le (hbm.trans hr)
  refine ⟨c, control H hC hs hd hde (T := ∑ i ∈ tail x b, x i)
    (sum_nonneg fun i _ => hx i) (mass x c) (nonneg hx c) (total hx1 c) ?_ ?_⟩
  · exact (collision hx hx1 c hc').trans (add_le_add_left hxq _)
  · have hh := reduction hx hx1 hb (Q := 2*C+1) (by unfold b; ring) hm hr
      hd ht (min_le_left _ _) (min_le_right _ _) c hc
    exact hh.trans (by linarith)

end
end KiwiLean.P6a.Scalar
