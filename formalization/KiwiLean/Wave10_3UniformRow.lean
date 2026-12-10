import KiwiLean.Wave10_3Partition
import KiwiLean.Wave10_3Threshold

/-! Wave 10.3: the uniform one-row bound for the actual matrix law. -/
namespace KiwiLean.Wave10_3UniformRow
open Finset Filter KiwiLean.Wave10_3SquareZero KiwiLean.Wave10_3Spread
  KiwiLean.Wave10_3Partition KiwiLean.Wave10_3Extract KiwiLean.Wave10_3OneRow KiwiLean.Wave10_3Threshold
open scoped Topology

theorem one_row_cutoff_bound {V : Type*} [Fintype V] [DecidableEq V]
    (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : (2 : ZMod p) ≠ 0)
    (g : Coeff V (ZMod p)) (S0 : Finset V) (hg : g S0 ≠ 0)
    {i j : V} (hne : i ≠ j) (hi : i ∉ S0) (hj : j ∉ S0)
    (w : V → ZMod p → ℝ) (wn : ∀ i x, 0 ≤ w i x) (wp : ∀ i, ∑ x, w i x = 1)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1) (wa : ∀ i x, w i x ≤ η)
    (a ell ε : ℝ) (a0 : 0 ≤ a) (ell0 : 0 < ell) (ell1 : ell ≤ 1)
    (hcoef : max (2/(p:ℝ)) η ≤ a*ell^2)
    (hn : 0 < scale (Fintype.card V))
    (hK : ((p-1 : ℕ):ℝ) ≤ (1-ell)*(scale (Fintype.card V):ℝ))
    (hc : ∀ s : ℕ, (scale (Fintype.card V)^2 < p^s → η^s ≤ ε) ∧
      (p^s ≤ scale (Fintype.card V)^2 →
        (s:ℝ)*(1-(p:ℝ)*((1-η)/p)^(p-1))^(scale (Fintype.card V)) ≤ ε)) :
    (∑ x : V → ZMod p, if mulForm g x = 0 then ∏ i, w i (x i) else 0) ≤
      a*coefficientCollisionDensity g + ε := by
  classical
  let v := mulVar g
  let U := Submodule.span (ZMod p) (Set.range v)
  let s := Module.finrank (ZMod p) U
  let n := Fintype.card V
  let m := scale n
  let rho : ℝ := 1-(p:ℝ)*((1-η)/p)^(p-1)
  have hn0 : 0 < (n:ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨i⟩)
  have HD : 0 ≤ coefficientCollisionDensity g := by unfold coefficientCollisionDensity; positivity
  by_cases hhigh : m^2 < p^s
  · exact (one_row_vanishing_rank g w wn wp η ηn wa).trans
      (((hc s).1 hhigh).trans (le_add_of_nonneg_left (mul_nonneg a0 HD)))
  have hlow : p^s ≤ m^2 := le_of_not_gt hhigh
  let K := m*(p-1)
  let T := frequentValues v K
  let S := (univ : Finset V).filter (fun k => v k ∈ T)
  let W := Submodule.span (ZMod p) T
  have K0 : 0 < K := by
    have H := (Fact.out : p.Prime).two_le
    exact Nat.mul_pos hn (by omega)
  have T_U : T ⊆ (U : Set (Coeff V (ZMod p))) := by
    intro y hy
    change K ≤ ((univ : Finset V).filter (fun k => v k = y)).card at hy
    obtain ⟨k,hk⟩ := card_pos.mp (K0.trans_le hy)
    exact (mem_filter.mp hk).2 ▸ Submodule.subset_span (Set.mem_range_self k)
  have W_U : W ≤ U := Submodule.span_le.mpr T_U
  let v' (k : V) : U := ⟨v k,Submodule.subset_span (Set.mem_range_self k)⟩
  let : Fintype U := Fintype.ofFinite U
  have Ucard : Fintype.card U = p^s := by
    rw [Fintype.card_congr (Module.finBasis (ZMod p) U).equivFun.toEquiv,
      Fintype.card_fun,Fintype.card_fin,ZMod.card]
  let R := (univ : Finset V).filter (fun k =>
    ((univ : Finset V).filter (fun l => v' l = v' k)).card < K)
  have HR : R = (univ : Finset V).filter (fun k => v k ∉ T) := by
    ext x
    simp [R,v',T,frequentValues,not_le,Subtype.ext_iff]
  have Hsum : S.card + R.card = n := by
    rw [HR]
    exact (card_filter_add_card_filter_not (s:=univ) (p:=fun k => v k ∈ T)).trans card_univ
  have Hrare : n-S.card ≤ (p-1)*m^3 := by
    have HRb := rare_count_le v' K
    change R.card ≤ Fintype.card U*K at HRb
    rw [Ucard] at HRb
    have Hk := HRb.trans (Nat.mul_le_mul_right K hlow)
    have E : m^2*K = (p-1)*m^3 := by dsimp [K]; ring
    rw [E] at Hk
    omega
  have Hret : ell*(n:ℝ) ≤ (S.card:ℝ) :=
    retained_fraction_le n S.card (p-1) ell1 (by omega) Hrare hK
  have hfreq : ∃ k, v k ∈ T := by
    have H : 0 < (S.card:ℝ) := (mul_pos ell0 hn0).trans_le Hret
    have H' : 0 < S.card := by exact_mod_cast H
    obtain ⟨k,hk⟩ := card_pos.mp H'
    exact ⟨k,(mem_filter.mp hk).2⟩
  have row := one_row_frequent_collision p g S0 hg h2 hne hi hj m hn w wn wp η ηn η1 wa hfreq
  have hd : Module.finrank (ZMod p) W ≤ s := Submodule.finrank_mono W_U
  have err : (Module.finrank (ZMod p) W:ℝ)*rho^m ≤ ε :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (pow_nonneg (dot_product_contraction p ηn η1).1 _)).trans
      ((hc s).2 hlow)
  refine row.trans (add_le_add ?_ err)
  exact normalized_collision_compare hn0 ell0 Hret (Nat.cast_nonneg _) a0 hcoef

/-- For each tolerance, one ambient-size threshold works for all finite
models, all nonzero prior products with two unused variables, and all
independent capped row laws. -/
theorem one_row_eventually_uniform
    (p : ℕ) [Fact p.Prime] [NeZero p] (h2 : (2 : ZMod p) ≠ 0)
    (η : ℝ) (ηn : 0 ≤ η) (η1 : η < 1)
    (a : ℝ) (ha : max (2/(p:ℝ)) η < a) (ε : ℝ) (ε0 : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
      ∀ (g : Coeff V (ZMod p)) (S0 : Finset V), g S0 ≠ 0 →
      ∀ {i j : V}, i ≠ j → i ∉ S0 → j ∉ S0 →
      ∀ (w : V → ZMod p → ℝ), (∀ i x, 0 ≤ w i x) → (∀ i, ∑ x, w i x = 1) →
        (∀ i x, w i x ≤ η) →
      (∑ x : V → ZMod p, if mulForm g x = 0 then ∏ i, w i (x i) else 0) ≤
        a*coefficientCollisionDensity g + ε := by
  have b0 : 0 ≤ max (2/(p:ℝ)) η := ηn.trans (le_max_right _ _)
  obtain ⟨ell,ell0,ell1,hcoef⟩ := choose_retention b0 ha
  have hr := dot_product_contraction p ηn η1
  obtain ⟨A,hA⟩ := eventually_atTop.mp (retention_eventually (p-1) ell1)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (cutoff_eventually_small (Fact.out : p.Prime).two_le
    ηn η1 hr.1 hr.2 ε0)
  refine ⟨max A B,fun V _ _ hV g S0 hg i j hij hi hj w wn wp wa => ?_⟩
  have H := hA (Fintype.card V) ((le_max_left _ _).trans hV)
  exact one_row_cutoff_bound p h2 g S0 hg hij hi hj w wn wp η ηn η1 wa
    a ell ε (b0.trans ha.le) ell0 ell1.le hcoef H.1 H.2
    (hB (Fintype.card V) ((le_max_right _ _).trans hV))

#print axioms one_row_eventually_uniform
#print axioms one_row_cutoff_bound
end KiwiLean.Wave10_3UniformRow
