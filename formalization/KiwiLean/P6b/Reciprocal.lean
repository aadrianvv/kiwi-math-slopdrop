import KiwiLean.P6b.ReciprocalMaximum

/-! P6b companion: exact leading constants at every reciprocal density.
All three limits use the true finite-order cap, including the diagonal.
No entropy profile, extremal hypothesis, or deletion estimate is assumed. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Extremes Filter
open scoped Topology
noncomputable section

def A (k n : ℕ) :=
  (2*Real.pi*n)^(((k:ℝ)-1)/2) * (k:ℝ)^(-(k:ℝ)/2) *
    ((k:ℝ)^n)⁻¹ * Real.exp (((k:ℝ)-1)/2)

theorem leading_eq_A (t n : ℕ) : leading t n = A (t+1) n := by
  simp only [leading,A,Nat.cast_add_one,add_sub_cancel_right]

/-- At p=1/k, the maximum extension fraction, reciprocal minimum
extension count, and maximum graph volume at p+(1-p)/n all have the
same sharp leading constant A(k,n). The graph maximum is attained. -/
theorem reciprocal_asymptotics (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((fPlus n (1-1/(k:ℝ)):ℝ)/n.factorial) / A k n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ (fMinus n (1/(k:ℝ)):ℝ) * A k n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ graphMaximum n (cap (1/(k:ℝ)) n) / A k n) atTop (𝓝 1) ∧
    ∀ᶠ n in atTop,
      (∃ G : SimpleGraph (Fin n), prob G ≤ cap (1/(k:ℝ)) n ∧
        gridVolume G = graphMaximum n (cap (1/(k:ℝ)) n)) ∧
      Envelope n (cap (1/(k:ℝ)) n) (graphMaximum n (cap (1/(k:ℝ)) n)) := by
  cases k with
  | zero => omega
  | succ t =>
    have ht : 1 ≤ t := by omega
    obtain ⟨_,hp,hm⟩ := reciprocal_limits ht
    have hg := graph_limit ht
    have ha := graph_attainment ht
    simp only [Nat.cast_succ]
    change Tendsto (fun n : ℕ ↦ ((fPlus n (1-pivot t):ℝ)/n.factorial) / leading t n) atTop (𝓝 1) at hp
    change Tendsto (fun n : ℕ ↦ (fMinus n (pivot t):ℝ) * leading t n) atTop (𝓝 1) at hm
    simp only [pivot,leading_eq_A] at hp hm
    try simp only [pivot,leading_eq_A] at hg
    try simp only [pivot] at ha
    exact ⟨hp,hm,hg,ha.mono fun _ h ↦ ⟨h.1,h.2.1⟩⟩

#print axioms reciprocal_asymptotics
end
end KiwiLean.P6b.Reciprocal
