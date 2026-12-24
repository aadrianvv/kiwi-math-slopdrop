import KiwiLean.P7a.CoreCut
import KiwiLean.P7a.Variance

/-! A bipartite core containing all vertices of degree at least two fifths of the order. -/
namespace KiwiLean.P7a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {b f : ℝ}

lemma bookBound_pos (hn : 0 < size V) (hsmall : 10^12 * f ≤ size V)
    (hB : BookBound G b) (hc : Covered G)
    (hm : size V ^ 2 / 4 - f * size V ≤ edges G) : 0 < b := by
  have he : 0 < edges G := by
    linarith only [hm, mul_le_mul_of_nonneg_right hsmall hn.le, mul_pos hn hn]
  have hne : G.edgeFinset.Nonempty := card_pos.mp (by unfold edges at he; exact_mod_cast he)
  obtain ⟨x, y, hxy⟩ := G.ne_bot_iff_exists_adj.mp (G.edgeFinset_nonempty.mp hne)
  exact lt_of_lt_of_le zero_lt_one ((hc x y hxy).trans (hB x y hxy))

omit [DecidableEq V] in
private lemma few_low (hn : 0 < size V)
    (hvar : (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ f * size V ^ 2)
    (S : Finset V) (hS : ∀ x ∈ S, deg G x ≤ 2 * size V / 5) :
    (S.card : ℝ) ≤ 100 * f := by
  have h : (S.card : ℝ) * (size V / 10) ^ 2 ≤ f * size V ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum (g := fun x => (deg G x - size V / 2) ^ 2) ?_)
      (le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)) hvar)
    intro x hx
    rw [← neg_sq (deg G x - size V / 2)]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hS x hx]) _
  apply (mul_le_mul_iff_left₀ (show 0 < size V ^ 2 by positivity)).mp
  linarith only [h]

/-- A vertex seeing a fifth of the graph on one side has few neighbors on the other. -/
private lemma few_opposite (hn : 0 < size V) (hb : 6 * b ≤ size V) (hB : BookBound G b)
    {X Y : Finset V} (hm : misses G X Y ≤ size V ^ 2 / 10^4)
    {v : V} (hy : size V / 5 ≤ degOn G v Y) :
    degOn G v X ≤ size V / 100 := by
  have hy' : size V / 100 ≤ degOn G v Y - b := by linarith
  have h := (mul_le_mul_of_nonneg_left hy' (degOn_nonneg G v X)).trans
    ((book_misses G hB v X Y).trans hm)
  apply (mul_le_mul_iff_left₀ hn).mp
  linarith only [h]

private lemma nonadj_of_large (hn : 0 < size V) (hb : 6 * b ≤ size V)
    (hB : BookBound G b) {X : Finset V} (hx : (X.card : ℝ) ≤ 51 * size V / 100)
    {x y : V} (h1 : 39 * size V / 100 ≤ degOn G x X)
    (h2 : 39 * size V / 100 ≤ degOn G y X) : ¬ G.Adj x y := by
  intro hxy
  linarith only [h1, h2, degOn_add_le G x y X, hB x y hxy, hx, hn, hb]

private lemma core_from_cut (hn : 0 < size V) (hb : 6 * b ≤ size V)
    (hB : BookBound G b) (hvar : (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ f * size V ^ 2)
    {X : Finset V} (hx : (X.card : ℝ) ≤ 51 * size V / 100)
    (hy : (Xᶜ.card : ℝ) ≤ 51 * size V / 100) (hm : misses G X Xᶜ ≤ size V ^ 2 / 10^4) :
    ∃ A B S : Finset V, Core G A B S f := by
  classical
  let H := univ.filter (fun v => 2 * size V / 5 ≤ deg G v)
  let p := fun v => size V / 5 ≤ degOn G v X
  have high (x : V) (h : x ∈ H) : 2 * size V / 5 ≤ deg G x := (mem_filter.mp h).2
  have low (x : V) (h : x ∈ Hᶜ) : deg G x ≤ 2 * size V / 5 := by
    exact le_of_not_ge fun h' => (mem_compl.mp h) (mem_filter.mpr ⟨mem_univ _, h'⟩)
  have left (x : V) (h : x ∈ H.filter p) : 39 * size V / 100 ≤ degOn G x X := by
    obtain ⟨hh, hp⟩ := mem_filter.mp h
    have hm' : misses G Xᶜ X ≤ size V ^ 2 / 10^4 := by rwa [misses_comm]
    have hsmall := few_opposite G hn hb hB hm' (v := x) hp
    linarith only [hsmall, high x hh, degOn_add_compl G x X]
  have right (x : V) (h : x ∈ H.filter (fun v => ¬ p v)) :
      39 * size V / 100 ≤ degOn G x Xᶜ := by
    obtain ⟨hh, hp⟩ := mem_filter.mp h
    have hlt : degOn G x X < size V / 5 := lt_of_not_ge hp
    have hlarge : size V / 5 ≤ degOn G x Xᶜ := by
      linarith only [hlt, high x hh, degOn_add_compl G x X]
    have hsmall := few_opposite G hn hb hB hm hlarge
    linarith only [hsmall, high x hh, degOn_add_compl G x X]
  refine ⟨H.filter p, H.filter (fun v => ¬ p v), Hᶜ, ?_, ?_, ?_, ?_, ?_, ?_,
    few_low G hn hvar _ low, low⟩
  · exact disjoint_left.mpr fun _ ha hb' => (mem_filter.mp hb').2 (mem_filter.mp ha).2
  · exact disjoint_left.mpr fun _ ha hs => (mem_compl.mp hs) (mem_filter.mp ha).1
  · exact disjoint_left.mpr fun _ hb' hs => (mem_compl.mp hs) (mem_filter.mp hb').1
  · rw [filter_union_filter_not_eq, union_compl]
  · exact fun x h1 y h2 => nonadj_of_large G hn hb hB hx (left x h1) (left y h2)
  · exact fun x h1 y h2 => nonadj_of_large G hn hb hB hy (right x h1) (right y h2)

/-- The bipartite core of §2, with explicit sufficient bounds on both small ratios. -/
theorem exists_core (hn : 0 < size V) (hf : 0 ≤ f)
    (hsmall : 10^12 * f ≤ size V) (hgap : 10^12 * f < size V - 6 * b)
    (hB : BookBound G b) (hc : Covered G)
    (hm : size V ^ 2 / 4 - f * size V ≤ edges G) :
    ∃ A B S : Finset V, Core G A B S f := by
  have hb : 6 * b ≤ size V := by linarith
  obtain ⟨hvar, htri⟩ :=
    variance_triangle_bounds G hB (bookBound_pos G hn hsmall hB hc hm) hb hm
  have hvar' : (∑ x : V, (deg G x - size V / 2) ^ 2) ≤ size V ^ 3 / 10^12 := by
    linarith only [hvar, mul_le_mul_of_nonneg_right hsmall (sq_nonneg (size V))]
  have htri' : (∑ x : V, ∑ y ∈ G.neighborFinset x, codeg G x y) ≤ size V ^ 3 / 10^12 := by
    apply (mul_le_mul_iff_right₀ (show 0 < size V - 6 * b by linarith)).mp
    have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ f * size V ^ 2 by positivity)
    have h' := mul_le_mul_of_nonneg_right hgap.le (show 0 ≤ size V ^ 3 by positivity)
    linarith only [htri, h, h']
  obtain ⟨X, hx, hy, hm'⟩ := exists_dense_cut G hn hvar' htri'
  exact core_from_cut G hn hb hB hvar hx hy hm'

end
end KiwiLean.P7a
