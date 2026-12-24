module

public import KiwiLean.P6a.VolumeStatistic
public import KiwiLean.P6a.PathDefect

/-! The density of ordered induced two-edge paths in the complement
is stable under uniform sampling, with only the repeated positions
contributing to the error. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Filter Real Function
open scoped Classical
noncomputable section

namespace PathSample
variable {V : Type} [Fintype V] {m : ℕ}

def rate : GraphStatistic := fun {V} _ _ G _ =>
  ((badPaths G).card:ℝ) / (Fintype.card V:ℝ)^3

private def ind (G : SimpleGraph V) (x y z : V) : ℝ :=
  if (x,y,z) ∈ badPaths G then 1 else 0

private lemma total (G : SimpleGraph V) :
    ∑ i, ∑ j, ∑ k, ind G i j k = ((badPaths G).card:ℝ) := by
  have he : (∑ p : V × V × V, if p ∈ badPaths G then (1:ℝ) else 0) = (badPaths G).card := by
    simp [badPaths]
  rw [Fintype.sum_prod_type] at he
  simp_rw [Fintype.sum_prod_type] at he
  exact he

private lemma sample_total (G : SimpleGraph V) (f : Fin m → V) :
    ∑ i, ∑ j, ∑ k, ind G (f i) (f j) (f k) = ((badPaths (G.comap f)).card:ℝ) := by
  rw [← total]
  simp [ind]


/-- At three distinct positions the sample is exactly uniform on ordered triples. -/
private lemma distinct (G : SimpleGraph V) {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    (Fintype.card V:ℝ)^3 * (∑ f : Fin m → V, ind G (f i) (f j) (f k)) =
      (Fintype.card (Fin m → V):ℝ) * (badPaths G).card := by
  rw [pow_succ,sq,mul_assoc,mul_assoc,resample i,sum_comm,mul_sum]
  simp_rw [resample j]
  rw [mul_sum]
  have step (x : V) :
      (Fintype.card V:ℝ) * (∑ f : Fin m → V, ∑ y,
        ind G (update (update f j y) i x i) (update (update f j y) i x j)
          (update (update f j y) i x k)) =
      (Fintype.card (Fin m → V):ℝ) * ∑ y, ∑ z, ind G x y z := by
    rw [sum_comm,mul_sum]
    simp_rw [resample k]
    simp only [update_self,update_of_ne hij.symm,update_of_ne hik.symm,
      update_of_ne hjk.symm,sum_const,nsmul_eq_mul,card_univ,mul_sum]
  simp_rw [step]
  rw [← mul_sum, total]

private def hits (i j k : Fin m) : ℝ :=
  (if i = j then 1 else 0) + (if i = k then 1 else 0) + (if j = k then 1 else 0)

private lemma hits_sum (m : ℕ) :
    (∑ i, ∑ j, ∑ k : Fin m, hits i j k) = 3*(m:ℝ)^2 := by
  simp only [hits,sum_add_distrib]
  simp
  ring

variable [Nonempty V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma rate_le : rate G ≤ 1 := by
  unfold rate
  rw [div_le_one (by positivity)]
  have hu := card_le_univ (badPaths G)
  rw [Fintype.card_prod,Fintype.card_prod,← mul_assoc,← sq,← pow_succ] at hu
  exact_mod_cast hu

private lemma pointwise (i j k : Fin m) :
    (Fintype.card (Fin m → V):ℝ) * (rate G - hits i j k) ≤
      ∑ f : Fin m → V, ind G (f i) (f j) (f k) := by
  by_cases hn : 1 ≤ hits i j k
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr ((rate_le G).trans hn))).trans
      (sum_nonneg fun _ _ => by unfold ind; split <;> norm_num)
  have he : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    unfold hits at hn
    split_ifs at hn <;> simp_all
  rw [hits,ite_eq_right he.1,ite_eq_right he.2.1,ite_eq_right he.2.2,add_zero,add_zero,sub_zero,
    rate,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ ((Fintype.card V:ℝ)^3)]
  exact (distinct G he.1 he.2.1 he.2.2).symm.le


/-- The expected sample rate loses at most the proportion of index triples
with a repeated position. -/
lemma rate_sample (hm : 0 < m) :
    rate G - 3/(m:ℝ) ≤
      (∑ f : Fin m → V, rate (G.comap f))/(Fintype.card (Fin m → V) : ℝ) := by
  have ht : (∑ i, ∑ j, ∑ k : Fin m, (Fintype.card (Fin m → V):ℝ) * (rate G - hits i j k)) ≤
      ∑ f : Fin m → V, ∑ i, ∑ j, ∑ k, ind G (f i) (f j) (f k) := by
    rw [sum_comm (s := (univ : Finset (Fin m → V)))]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin m → V)))]
    refine sum_le_sum fun j _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun k _ => pointwise G i j k
  simp only [← mul_sum, sum_sub_distrib, hits_sum, sample_total, sum_const, card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  rw [le_div_iff₀ (by positivity)]
  conv_rhs =>
    simp only [rate,Fintype.card_fin,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) ht
  unfold rate
  field_simp

end PathSample

/-- Near optimal graph volume forces a small number of induced paths in
the complement, with constants uniform over sufficiently large graphs. -/
theorem badPaths_volume {h : ℝ → ℝ} (H : Scalar.Profile h) {p ε : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      exp ((Fintype.card V:ℝ)*(-h p-δ)) ≤ gridVolume G →
      ((badPaths G).card:ℝ) ≤ ε*(Fintype.card V:ℝ)^3 := by
  suffices hx : ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
      exp ((Fintype.card V:ℝ)*(-h p-δ)) ≤ gridVolume G → PathSample.rate G ≤ 0+ε by
    obtain ⟨δ,hδ,N,hN⟩ := hx
    refine ⟨δ,hδ,N,?_⟩
    intro V _ _ _ G _ hn hG hvol
    have hu := hN V G hn hG hvol
    rwa [PathSample.rate,zero_add,div_le_iff₀ (by positivity)] at hu
  refine volume_statistic (a := 0) (B := 1) H hp hp' PathSample.rate
    (fun _ _ _ _ G _ => PathSample.rate_le G) ?_ ?_ hε
  · intro η hη
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3/η),
      eventually_gt_atTop 0] with m hm hm'
    intro V _ _ _ G _
    have ht : 3/(m:ℝ) ≤ η := by
      rwa [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hη]
    exact (sub_le_sub_left ht _).trans (PathSample.rate_sample G hm')
  · intro η hη
    obtain ⟨δ,hδ,hg⟩ := badPaths_stability H hp hp' hη
    refine ⟨δ,hδ,?_⟩
    intro V _ _ _ G _ hG z hz hf hlog
    rw [PathSample.rate,zero_add,div_le_iff₀ (by positivity)]
    exact hg V G hG z hz hf hlog

end
end KiwiLean.P6a
