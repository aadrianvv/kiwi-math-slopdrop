import KiwiLean.R552.HighActivityObstruction
import KiwiLean.R552.SparseGraph
import KiwiLean.R552.OptimumGap

/-!
# The finite implication of LINEAR §§2–5

At any admissible scale P, the degree, the two local trace errors,
and the log discrepancy force strict coefficient comparison unless
the graph is the literal block union. This applies before taking
any subsequence and to any finite vertex type.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Rounding Switch High

variable {q d s : ℕ} {P : ℝ}

lemma High.edits_positive {H : SimpleGraph (Vert q d)} [DecidableRel H.Adj]
    (hd : 0 < d) (hr : H.IsRegularOfDegree d) (hg : ¬ IsBlockUnion H q d) :
    0 < edits H := by
  have hh : 0 < (wrong H).card := by
    by_contra! h
    have hu := Sparse.equal_additions hr (blockGraph_regular q d)
    have h₁ : wrong H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have h₂ : Sparse.additions (blockGraph q d) H = ∅ :=
      Finset.card_eq_zero.mp (hu.symm.trans (Nat.eq_zero_of_le_zero h))
    have he : H = blockGraph q d := by
      ext a b
      constructor
      · intro h'
        by_contra hn
        have h'' : s(a,b) ∈ wrong H := Sparse.mem_additions.mpr ⟨h',hn⟩
        rw [h₁] at h''
        exact Finset.notMem_empty _ h''
      · intro h'
        by_contra hn
        have h'' : s(a,b) ∈ Sparse.additions (blockGraph q d) H := Sparse.mem_additions.mpr ⟨h',hn⟩
        rw [h₂] at h''
        exact Finset.notMem_empty _ h''
    exact hg (by rw [he]; exact ⟨SimpleGraph.Iso.refl⟩)
  unfold edits
  positivity

lemma High.sparse_scale {H : SimpleGraph (Vert q d)} [DecidableRel H.Adj]
    (hr : H.IsRegularOfDegree d) (hg : ¬ IsBlockUnion H q d)
    (hq : 0 < q) (hp : 100000000 ≤ P) (hs : 1 + (s:ℝ) ≤ P) (hd : P^40 ≤ d)
    (hv : matchingCount (blockGraph q d) (q*d-s) ≤ matchingCount H (q*d-s)) :
    1 ≤ P^2 * edits H := by
  have hp₁ : 1 ≤ P := by linarith only [hp]
  have hdeg := (pow_le_pow_right₀ hp₁ (show 2 ≤ 40 by decide)).trans hd
  have hc : 4096 * (1+(s:ℝ)/q) ≤ P^2 := by
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have ht := div_le_self (Nat.cast_nonneg s : (0:ℝ) ≤ s) hq'
    linarith only [ht,hs,mul_le_mul_of_nonneg_right (show 4096 ≤ P by linarith only [hp])
      (show 0 ≤ P by linarith only [hp])]
  have hdeg' : 3*s ≤ d := by
    have hu := mul_le_mul_of_nonneg_right (show 3 ≤ P by linarith only [hp])
      (show 0 ≤ P by linarith only [hp])
    exact_mod_cast (show 3*(s:ℝ) ≤ d by linarith only [hs,hdeg,hu])
  have hd' : 0 < d := by
    exact_mod_cast (show (0:ℝ) < d from zero_lt_one.trans_le ((one_le_pow₀ hp₁).trans hdeg))
  have he := High.edits_positive hd' hr hg
  by_contra! hn
  have hs' := hdeg'.trans (Nat.le_mul_of_pos_left d hq)
  have he' : edits H ≤ 1/(4096 * (1+(s:ℝ)/q)) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right hc he.le).trans hn.le
  unfold edits wrong at he he'
  rw [Sparse.additions_card] at he he'
  exact not_lt.mpr hv (sparse_perturbation hr hs' he he')

theorem uniform_rigidity :
    ∃ C : ℝ, 100000000 ≤ C ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {q d s : ℕ},
      0 < q → Fintype.card V = 2*q*d → G.IsRegularOfDegree d →
      ∀ {P U z : ℝ}, C ≤ P → 1+(s:ℝ) ≤ P → 1 ≤ U → U ≤ P → 2*(d:ℝ)/U ≤ z →
        P^40 ≤ d → errorRatio G d * P^40 ≤ 1/1000000 →
        logDiscrepancy G q d z * P^40 ≤ 1 →
        matchingCount (blockGraph q d) (q*d-s) ≤ matchingCount G (q*d-s) →
        IsBlockUnion G q d := by
  classical
  obtain ⟨C,hC,h⟩ := high_activity_obstruction
  refine ⟨C,hC,?_⟩
  intro V _ _ G _ q d s hq hn hr P U z hp hs hU hu hz hd hw hD hv
  have hp' := hC.trans hp
  have hp₀ : 0 < P := by linarith only [hp']
  have hd' : 0 < (d:ℝ) := lt_of_lt_of_le (pow_pos hp₀ 40) hd
  have ht : 100000 * errorRatio G d < 1 := by
    by_contra! ht
    have hh := one_le_pow₀ (show 1 ≤ P by linarith only [hp']) (n := 40)
    linarith only [hw,ht,mul_le_mul_of_nonneg_right hh
      (show 0 ≤ errorRatio G d by linarith only [ht])]
  let e := optimum G hn
  let H := G.comap e
  have he : H ≃g G := SimpleGraph.Iso.comap e G
  have hr' : H.IsRegularOfDegree d := regular_reindex G hr e
  have hm : minimizes H (Equiv.refl _) := stable_after_reindex G (optimum_min G hn)
  have hw' : P^40 * edits H ≤ d := by
    have hh : ((wrong H).card:ℝ)/(d:ℝ)^2 ≤ 4024*errorRatio G d := by
      rw [wrong,Sparse.additions_card]
      exact minimum_near G hn ⟨hr,hd',ht⟩
    rw [edits,← mul_div_assoc,div_le_iff₀ hd']
    have hv' := mul_le_mul_of_nonneg_right ((div_le_iff₀ (pow_pos hd' 2)).mp hh)
      (pow_nonneg hp₀.le 40)
    linarith only [hv',mul_le_mul_of_nonneg_right hw (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]
  by_contra hg
  have hg' : ¬ IsBlockUnion H q d := fun ⟨f⟩ => hg ⟨he.symm.trans f⟩
  have hv' := hv.trans_eq (matchingCount_iso he _).symm
  have hl := High.sparse_scale hr' hg' hq hp' hs hd hv'
  rw [← logDiscrepancy_iso he] at hD
  exact not_lt.mpr hD (h H hr' hm hp hU hu hz hd hw' hl)

#print axioms uniform_rigidity
end KiwiLean.R552
