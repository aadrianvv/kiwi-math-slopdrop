module

public import KiwiLean.P6a.GraphEntropy
public import KiwiLean.P6a.SampleDensity

/-! Regularized logarithmic mean of vertex nonadjacency fractions. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Real
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The nonneighbors of a vertex include the vertex itself. -/
def nonadjFrac (i : V) : ℝ :=
  (∑ j, TightLaw.absent G i j) / Fintype.card V

lemma nonadjFrac_nonneg (i : V) : 0 ≤ nonadjFrac G i := by
  unfold nonadjFrac TightLaw.absent
  rw [sum_boole]
  positivity

lemma nonadjFrac_le_one [Nonempty V] (i : V) : nonadjFrac G i ≤ 1 := by
  unfold nonadjFrac TightLaw.absent
  rw [sum_boole, div_le_one (by positivity)]
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq card_univ)

/-- Averaging the mass outside each neighborhood over tight cliques
shows that the optimal coordinate is at most the nonadjacency fraction. -/
lemma TightLaw.le_nonadjFrac [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} {w : Finset V → ℝ} (l : TightLaw G x w) (i : V) :
    x i ≤ nonadjFrac G i := by
  rw [nonadjFrac, ← l.support_average (TightLaw.absent G i)]
  calc
    _ = ∑ S ∈ TightLaw.support w, w S * x i := by rw [← sum_mul,l.support_sum,one_mul]
    _ ≤ _ := sum_le_sum fun S hS =>
      mul_le_mul_of_nonneg_left (l.outside hS i) (l.nonneg S)

/-- The regularizer makes the logarithm bounded below uniformly in the
number of vertices. -/
def degreeEntropy (τ : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -(∑ i, log (nonadjFrac G i + τ)) / Fintype.card V

variable [Nonempty V] {τ a : ℝ}

lemma degreeEntropy_le (hτ : 0 < τ) : degreeEntropy τ G ≤ -log τ := by
  have hh := sum_le_sum (s := univ) (fun i _ =>
    log_le_log hτ (le_add_of_nonneg_left (nonadjFrac_nonneg G i)))
  rw [sum_const,nsmul_eq_mul,card_univ] at hh
  rw [degreeEntropy,div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem degreeEntropy_le_of_feasible [DecidableEq V] (hτ : 0 < τ) {z : V → ℝ}
    (hz : ∀ i, 0 < z i) (hf : Feasible G z)
    (hs : -(∑ i, log (z i)) ≤ (Fintype.card V:ℝ)*a) :
    degreeEntropy τ G ≤ a := by
  obtain ⟨x,w,l⟩ := exists_tightLaw G
  have hh := (l.optimal hz hf).trans (sum_le_sum (s := univ) (fun i _ =>
    log_le_log (l.pos i) ((l.le_nonadjFrac i).trans (le_add_of_nonneg_right hτ.le))))
  rw [degreeEntropy,div_le_iff₀ (by positivity)]
  linarith only [hs,hh]

end
end KiwiLean.P6a
