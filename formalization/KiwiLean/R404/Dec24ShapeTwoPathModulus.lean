import KiwiLean.R404.Dec24ShapeIdentifyGrid
/-! Pairwise compactness uses only two paths. Choose the smaller of their
two radii of local uniformity, not a modulus uniform over all paths. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory Finset Metric
open scoped Topology BigOperators Real

theorem two_path_atom_modulus {v:ℝ} (vp:0<v) (M:Bool→ℕ→ℝ) (u:Bool→ℕ→ℕ→ℝ) (n:Bool→ℕ→ℕ)
    (mp:∀j i,0<M j i) (large:∀j,Tendsto (M j) atTop atTop)
    (size:∀j,Tendsto (fun i=>(n j i:ℝ)/M j i) atTop (𝓝 v))
    (window:∀j,∀ε>0,∃d>0,∀ᶠ i in atTop,∀ n k:ℕ,2≤n→2≤k→v/2*M j i≤n→(n:ℝ)≤(2*v)*M j i→
      v/2*M j i≤k→(k:ℝ)≤(2*v)*M j i→|(n:ℝ)/M j i-(k:ℝ)/M j i|≤d→|u j i n-u j i k|≤ε) :
    ∀ε>0,∃δ>0,∀j,∀ᶠ i in atTop,∀ k:ℕ, |(k:ℝ)/M j i-v|<δ →
      |u j i k-u j i (n j i)|≤ε := by
  intro ε ep
  choose d dp wd using (fun j=>window j ε ep)
  let δ:=min (v/4) ((min (d false) (d true))/2)
  have dp':0<δ:=lt_min (by positivity) (half_pos (lt_min (dp false) (dp true)))
  have dle : δ≤v/4:=min_le_left .. 
  have dd (j:Bool):2*δ≤d j:=by
    have H:=min_le_right (v/4) ((min (d false) (d true))/2)
    cases j
    · linarith only [H,min_le_left (d false) (d true)]
    · linarith only [H,min_le_right (d false) (d true)]
  refine ⟨δ,dp',fun j=>?_⟩
  have grow:=((large j).const_mul_atTop (half_pos vp)).eventually_ge_atTop (2:ℝ)
  filter_upwards [wd j,Metric.tendsto_nhds.mp (size j) δ dp',grow] with i regular centre many
  intro k hk
  rw [Real.dist_eq] at centre
  have loc (z:ℕ) (hz:|(z:ℝ)/M j i-v|<δ) : v/2 * M j i≤z ∧ (z:ℝ)≤(2*v)*M j i:=by
    have a:=abs_lt.mp hz
    exact ⟨(le_div_iff₀ (mp j i)).mp (by linarith only [a.1,dle,vp]),
      (div_le_iff₀ (mp j i)).mp (by linarith only [a.2,dle,vp])⟩
  have h₁:=loc k hk
  have h₂:=loc (n j i) centre
  apply regular k (n j i) (by exact_mod_cast many.trans h₁.1) (by exact_mod_cast many.trans h₂.1) h₁.1 h₁.2 h₂.1 h₂.2
  have H:=abs_sub_le ((k:ℝ)/M j i) v ((n j i:ℝ)/M j i)
  rw [abs_sub_comm v] at H
  exact H.trans (by linarith only [hk,centre,dd j])

#print axioms two_path_atom_modulus
end KiwiLean.R404.Shape
end
