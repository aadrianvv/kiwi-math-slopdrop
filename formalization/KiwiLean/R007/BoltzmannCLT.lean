import KiwiLean.R007.GeometricCLT
import KiwiLean.R007.TerminalAtom
/-! Variance-normalization and diffuseness derived for the literal
Boltzmann terminal block whose weights lie in [a M,b M]. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Topology

def rowVariance {d:ℕ} (p:Fin d→unitInterval) (w:Fin d→ℝ) : ℝ :=
  ∑i, w i^2*geoVar (p i)

theorem rowVariance_lower {d:ℕ} (p:Fin d→unitInterval) (hp:∀i,p i≠0) (w:Fin d→ℝ)
    {a ρ:ℝ} (ha:0≤a) (hρ:0≤ρ) (hr:∀i,ρ≤1-(p i:ℝ)) (hw:∀i,a≤w i) :
    (d:ℝ)*(a^2*ρ) ≤ rowVariance p w := by
  calc
    _ = ∑_i:Fin d,a^2*ρ := by simp
    _ ≤ _ := sum_le_sum fun i _=>mul_le_mul (pow_le_pow_left₀ ha (hw i) 2)
      ((hr i).trans (geoVar_lower _ (hp i))) hρ (sq_nonneg _)

theorem rowVariance_normalized {d:ℕ} (p:Fin d→unitInterval) (w:Fin d→ℝ)
    (h:0<rowVariance p w) :
    ∑i,(w i/Real.sqrt (rowVariance p w))^2*geoVar (p i)=1 := by
  calc
    _ = (∑i,w i^2*geoVar (p i))/rowVariance p w := by
      rw [sum_div];apply sum_congr rfl;intro i _
      rw [div_pow,Real.sq_sqrt h.le]; ring
    _ = 1 := div_self h.ne'

theorem bounded_geometric_rows {d:ℕ→ℕ} (Hd:∀n,0<d n) (hdn:Tendsto d atTop atTop)
    (p:∀n,Fin (d n)→unitInterval) (w:∀n,Fin (d n)→ℝ)
    {δ ρ a B:ℝ} (hδ:0<δ) (hρ:0<ρ) (ha:0<a) (hB:0≤B)
    (hp:∀n i,δ≤(p n i:ℝ)) (hr:∀n i,ρ≤1-(p n i:ℝ))
    (hw:∀n i,a≤w n i) (hW:∀n i,w n i≤B) (t:ℝ) :
    Tendsto (fun n=>∫ x,phase (t*centeredStatistic (p n)
      (fun i=>w n i/Real.sqrt (rowVariance (p n) (w n))) x) ∂blockLaw (p n))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ)) := by
  let L (n:ℕ) := (d n:ℝ)*(a^2*ρ)
  have Lp n : 0<L n := by dsimp [L];exact mul_pos (by exact_mod_cast Hd n) (by positivity)
  have H (n:ℕ) : L n ≤ rowVariance (p n) (w n) := by
    refine rowVariance_lower _ (fun i he=>?_) _ ha.le hρ.le (hr n) (hw n)
    have h := hp n i; rw [he] at h; exact not_lt_of_ge h hδ
  have P n := (Lp n).trans_le (H n)
  apply geometric_diffuse_row_tendsto p _ (fun n=>B/Real.sqrt (L n)) hδ hρ
  · intro n;exact div_nonneg hB (Real.sqrt_nonneg _)
  · apply tendsto_const_nhds.div_atTop
    apply Real.tendsto_sqrt_atTop.comp
    exact (tendsto_natCast_atTop_atTop.comp hdn).atTop_mul_const (by positivity : 0<a^2*ρ)
  · exact hp
  · exact hr
  · intro n i
    rw [abs_of_nonneg (div_nonneg ((hw n i).trans' ha.le) (Real.sqrt_nonneg _))]
    exact div_le_div₀ hB (hW n i) (Real.sqrt_pos.mpr (Lp n)) (Real.sqrt_le_sqrt (H n))
  · exact fun n=>rowVariance_normalized (p n) (w n) (P n)

/-- At the original tilt q=exp(-1/M), centering is by each geometric
mean and normalization by the computed total variance. No moment,
coupling, or Gaussian-convergence hypotheses. -/
theorem boltzmann_terminal_gaussian {d:ℕ→ℕ} (Hd:∀n,0<d n) (hdn:Tendsto d atTop atTop)
    (M:ℕ→ℝ) (hM:∀n,0<M n) (k:ℕ→ℕ) {a B:ℝ} (ha:0<a) (hB:0<B)
    (lower:∀n,a*M n≤((k n+1:ℕ):ℝ)) (upper:∀n,((k n+d n:ℕ):ℝ)≤B*M n)
    (t:ℝ) :
    let p (n:ℕ) (i:Fin (d n)) := geomSuccess (boltzTilt (M n) (hM n)) (k n+i.val)
    let w (n:ℕ) (i:Fin (d n)) := ((k n+i.val+1:ℕ):ℝ)/M n
    Tendsto (fun n=>∫ x,phase (t*centeredStatistic (p n)
      (fun i=>w n i / Real.sqrt (rowVariance (p n) (w n))) x) ∂blockLaw (p n))
      atTop (𝓝 (Real.exp (-(t^2/2)):ℂ)) := by
  intro p w
  have low (n) (i:Fin (d n)) : a≤w n i := by
    apply (le_div_iff₀ (hM n)).mpr
    exact (lower n).trans (by exact_mod_cast (show k n+1≤k n+i.val+1 by omega))
  have hi (n) (i:Fin (d n)) : w n i≤B := by
    apply (div_le_iff₀ (hM n)).mpr
    exact (by exact_mod_cast (show k n+i.val+1≤k n+d n by omega) :
      ((k n+i.val+1:ℕ):ℝ)≤((k n+d n:ℕ):ℝ)).trans (upper n)
  have pf n i : 1-(p n i:ℝ)=Real.exp (-w n i) := by
    change 1-(1-Real.exp (-1/M n)^(k n+i.val+1))=Real.exp (-w n i)
    rw [sub_sub_cancel,←Real.exp_nat_mul]
    congr 1; dsimp [w]; ring
  apply bounded_geometric_rows Hd hdn p w (δ:=1-Real.exp (-a)) (ρ:=Real.exp (-B)) (a:=a) (B:=B)
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))) (Real.exp_pos _) ha hB.le _ _ low hi t
  · intro n i; linarith only [pf n i, Real.exp_le_exp.mpr (neg_le_neg (low n i))]
  · intro n i; rw [pf]; exact Real.exp_le_exp.mpr (neg_le_neg (hi n i))

#print axioms bounded_geometric_rows
#print axioms boltzmann_terminal_gaussian
end KiwiLean.R007.BlockFourier
