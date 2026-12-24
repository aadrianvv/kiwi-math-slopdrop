import KiwiLean.P4a.MovingExpansion
import KiwiLean.P4a.BlockShift

/-! A killed operator with a geometric spectral gap controls all
exponentially small block perturbations and bounded terminal factors. -/
namespace KiwiLean.P4a.Moving
open Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem scaled_product (T : ℕ → V →L[ℝ] V) (c : ℝ) (n : ℕ) :
    BlockProduct.product (fun j => c • T j) n = c^n • BlockProduct.product T n := by
  induction n with
  | zero => simp [BlockProduct.product]
  | succ n ih =>
    rw [BlockProduct.product, BlockProduct.product, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, pow_succ]

variable [CompleteSpace V]

theorem operator_log_expansion (p : ℝ → ℝ) (T : ℕ → V →L[ℝ] V) (T₀ R M : V →L[ℝ] V)
    (x u : V) (v w : ℕ → ℝ → V) {θ a b K D C : ℝ}
    (hθ : 0 ≤ θ) (ha : 0 < a) (hb : 0 < b) (hb' : b < 1)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hA : ∀ n : ℕ, ‖(exp θ • T₀)^n-R‖ ≤ C*b^n)
    (hpow : ∀ n : ℕ, ‖(exp θ • T₀)^n‖ ≤ C)
    (hT : ∀ n : ℕ, ‖T n-T₀‖ ≤ K*exp (-a*n))
    (hM : R * M = R)
    (hv : ∀ n s, 0 ≤ s → s < 1 → ‖v n s‖ ≤ 1)
    (hw : ∀ n s, 0 ≤ s → s < 1 → R (w n s) = exp (-θ*s) • R u)
    {d : ℝ} (hd : 0 < d)
    (he : ∀ n s, 0 ≤ s → s < 1 → ‖M (v n s-w n s)‖ ≤ D*exp (-d*n))
    (hp : ∀ (n : ℕ) s, 0 < n → 0 ≤ s → s < 1 →
      p (n+s) = ⟪x,BlockProduct.product T n (v n s)⟫) :
    ∃ B δ L : ℝ, 0 ≤ B ∧ 0 < δ ∧
      ∀ᶠ t in atTop, |exp (θ*t) * p t - L| ≤ B*exp (-δ*t) := by
  let A := exp θ • T₀
  let E := fun n => exp θ • (T n-T₀)
  let r := exp (-a)
  let K' := exp θ*K
  let ρ := (1 + max r b)/2
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  have hmax : max r b < 1 := max_lt hr' hb'
  have hrρ : r < ρ := by dsimp [ρ]; linarith [le_max_left r b]
  have hbρ : b ≤ ρ := by dsimp [ρ]; linarith [le_max_right r b]
  have hρ : 0 < ρ := hr.trans hrρ
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  have hE (n : ℕ) : ‖E n‖ ≤ K'*r^n := by
    rw [show r^n = exp (-a*n) by simpa [r,mul_comm] using (Real.exp_nat_mul (-a) n).symm]
    dsimp [E,K']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos θ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hT n) (exp_nonneg _)
  let M₀ := C * exp (C * (K' * (1-r)⁻¹))
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hU (n : ℕ) : ‖BlockProduct.product (fun j => A + E j) n‖ ≤ M₀ := by
    simpa only [zero_add] using BlockProduct.shifted_uniform A E hC hK' hr.le hr' hpow hE 0 n
  let L := BlockProduct.projectedLimit A R E
  obtain ⟨B,hB,hlim⟩ :=
    BlockProduct.exponential_limit A R E hM₀ hK' hC hr.le hb.le hρ hρ' hrρ hbρ hU hE hA
  let Q := 1 + ∑' j, BlockProduct.product (fun k => A + E k) j * E j
  have hQ : BlockProduct.projectedLimit A R E = Q * R :=
    BlockProduct.projectedLimit_factor A R E hM₀ hr.le hr' hU hE
  have hlim' (n : ℕ) (hn : 0 < n) :
      ‖BlockProduct.product (fun j => A+E j) n-L‖ ≤ B * exp (-( -log ρ)*n) := by
    convert hlim n hn using 1
    rw [neg_neg, mul_comm (log ρ), Real.exp_nat_mul, Real.exp_log hρ]
  have hφ (j : ℕ) : A + E j = exp θ • T j := by
    dsimp [A,E]; rw [← smul_add, add_sub_cancel]
  have hm (n : ℕ) (s : ℝ) (_hs : 0 ≤ s) (_hs' : s < 1) :
      L (v n s-w n s) = L (M (v n s-w n s)) := by
    change (BlockProduct.projectedLimit A R E) _ = (BlockProduct.projectedLimit A R E) _
    rw [hQ]
    change Q (R _) = Q (R (M _))
    exact congrArg Q (congrArg (fun F : V →L[ℝ] V => F (v n s-w n s)) hM.symm)
  have hw' (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
      L (w n s) = exp (-θ*s) • L u := by
    change (BlockProduct.projectedLimit A R E) _ = exp (-θ*s) • (BlockProduct.projectedLimit A R E) _
    rw [hQ]
    change Q (R _) = exp (-θ*s) • Q (R u)
    rw [hw n s hs hs', map_smul]
  have hp' (n : ℕ) (s : ℝ) (hn : 0 < n) (hs : 0 ≤ s) (hs' : s < 1) :
      p (n+s) = exp (-θ*n) * ⟪x,BlockProduct.product (fun j => A+E j) n (v n s)⟫ := by
    rw [hp n s hn hs hs']
    simp only [hφ, scaled_product]
    change _ = exp (-θ*n) * ⟪x,(exp θ)^n • BlockProduct.product T n (v n s)⟫
    rw [real_inner_smul_right, ← mul_assoc, ← exp_nat_mul, ← exp_add]
    rw [show -θ*(n:ℝ)+(n:ℝ)*θ = 0 by ring,exp_zero,one_mul]
  obtain ⟨D',δ,hD',hδ,hh⟩ :=
    log_expansion p (BlockProduct.product (fun j => A+E j)) L M x u v w
      hθ (neg_pos.mpr (log_neg hρ hρ')) hd hB hD hlim' hv hm hw' he hp'
  exact ⟨D',δ,⟪x,L u⟫,hD',hδ,hh⟩

#print axioms operator_log_expansion
end
end KiwiLean.P4a.Moving
