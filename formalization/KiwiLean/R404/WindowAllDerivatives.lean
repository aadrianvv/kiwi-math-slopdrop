import KiwiLean.R404.WindowDiagonal
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! R404 §5: all nodal differences converge once the zeroth profile
is identified. The derivative chain is proved in the interior, and
its uniqueness also identifies the limits at window endpoints. -/

noncomputable section

open Set Filter Finset Function
open scoped ENNReal NNReal Classical Real BigOperators Topology BoundedContinuousFunction

namespace KiwiLean.R404

def WindowNodalBounds (a b : ℝ) (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) : Prop :=
  ∀ j, ∃ A ≥ 0, ∀ i k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊+1 →
    |scaled (M i) (C i) j (q i) k| ≤ A

theorem windowNodalBounds_of_eventually {a b : ℝ} (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    (h : ∀ j, ∃ A ≥ 0, ∀ᶠ i in atTop, ∀ k, ⌊M i*a⌋₊ ≤ k → k ≤ ⌊M i*b⌋₊+1 →
      |scaled (M i) (C i) j (q i) k| ≤ A) :
    WindowNodalBounds a b M C q := by
  intro j
  obtain ⟨A,hA,hEv⟩ := h j
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEv
  let T (i : ℕ) := ∑ k ∈ Finset.range (⌊M i*b⌋₊+2), |scaled (M i) (C i) j (q i) k|
  have hT (i : ℕ) : 0 ≤ T i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let E := ∑ i ∈ Finset.range N, T i
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => hT _
  refine ⟨A+E,add_nonneg hA hE,?_⟩
  intro i k hlo hhi
  by_cases hi : N ≤ i
  · exact (hN i hi k hlo hhi).trans (le_add_of_nonneg_right hE)
  · have hmem : k ∈ Finset.range (⌊M i*b⌋₊+2) := Finset.mem_range.mpr (by omega)
    have h₁ : |scaled (M i) (C i) j (q i) k| ≤ T i :=
      Finset.single_le_sum (f := fun l => |scaled (M i) (C i) j (q i) l|) (fun _ _ => abs_nonneg _) hmem
    have h₂ : T i ≤ E := Finset.single_le_sum (f := T) (fun u _ => hT u) (Finset.mem_range.mpr (lt_of_not_ge hi))
    exact h₁.trans (h₂.trans (le_add_of_nonneg_left hA))

def WindowDerivativeChain {a b : ℝ} (hab : a ≤ b) (F : ℕ → Icc a b →ᵇ ℝ) : Prop :=
  ∀ j x, x ∈ Ioo a b →
    HasDerivAt (fun y : ℝ => F j (projIcc a b hab y)) (F (j+1) (projIcc a b hab x)) x

theorem windowDerivativeChain_unique {a b : ℝ} (hab : a < b) {F G : ℕ → Icc a b →ᵇ ℝ}
    (hF : WindowDerivativeChain hab.le F) (hG : WindowDerivativeChain hab.le G)
    (h0 : F 0 = G 0) : ∀ j, F j = G j := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have H : EqOn (fun x : ℝ => F (j+1) (projIcc a b hab.le x))
        (fun x : ℝ => G (j+1) (projIcc a b hab.le x)) (Ioo a b) := by
      intro x hx
      exact (hF j x hx).unique (by simpa only [ih] using hG j x hx)
    have H' := H.closure ((F (j+1)).continuous.comp continuous_projIcc)
      ((G (j+1)).continuous.comp continuous_projIcc)
    rw [closure_Ioo hab.ne] at H'
    ext x
    simpa only [projIcc_of_mem hab.le x.2,Subtype.coe_eta] using H' x.2

theorem floor_uniform_of_interpolation_uniform {a b : ℝ} (ha : 0 ≤ a)
    (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop) (bounds : WindowNodalBounds a b M C q)
    (j : ℕ) (F : Icc a b →ᵇ ℝ)
    (hF : TendstoUniformly (fun i (x : Icc a b) => flooredInterpolation (M i) (C i) j (q i) x) F atTop) :
    TendstoUniformly (fun i (x : Icc a b) =>
      scaled (M i) (C i) j (q i) ⌊M i*(x:ℝ)⌋₊) F atTop := by
  obtain ⟨B,hB,h⟩ := bounds (j+1)
  have hsmall : Tendsto (fun i => B*(M i)⁻¹) atTop (𝓝 0) := by
    have I : Tendsto (fun i => (M i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp diverges
    simpa only [mul_zero] using I.const_mul B
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hF (ε/2) (half_pos hε),
    hsmall.eventually_lt_const (half_pos hε)] with i hi hi'
  intro x
  have hx : 0 ≤ (x:ℝ) := ha.trans x.2.1
  have lo : ⌊M i*a⌋₊ ≤ ⌊M i*(x:ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left x.2.1 (hM i).le)
  have up : ⌊M i*(x:ℝ)⌋₊ ≤ ⌊M i*b⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left x.2.2 (hM i).le)
  have hErr := interpolation_error (hM i) hx j (q i) (h i _ lo (up.trans (Nat.le_succ _)))
  exact (dist_triangle (F x) (flooredInterpolation (M i) (C i) j (q i) x) _).trans_lt (by
    have H := hi x
    have H' : dist (flooredInterpolation (M i) (C i) j (q i) x)
        (scaled (M i) (C i) j (q i) ⌊M i*(x:ℝ)⌋₊) ≤ B*(M i)⁻¹ := hErr
    linarith only [H,H',hi'])

theorem windowDerivativeChain_of_nodal_limits {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop) (bounds : WindowNodalBounds a b M C q)
    (F : ℕ → Icc a b →ᵇ ℝ)
    (hF : ∀ j, TendstoUniformly (fun i (x : Icc a b) =>
      scaled (M i) (C i) j (q i) ⌊M i*(x:ℝ)⌋₊) (F j) atTop) :
    WindowDerivativeChain hab.le F := by
  intro j x hx
  let r := min (x-a) (b-x)/2
  have hr : 0 < r := div_pos (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)) (by norm_num)
  have hr₁ : r ≤ x-a := by
    have H := min_le_left (x-a) (b-x)
    dsimp [r]
    linarith only [H,hx.1]
  have hr₂ : r ≤ b-x := by
    have H := min_le_right (x-a) (b-x)
    dsimp [r]
    linarith only [H,hx.2]
  have hrx : r ≤ x := by linarith only [hr₁,ha]
  have hBall (y : ℝ) (hy : y ∈ Metric.ball x r) : y ∈ Icc a b := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hy
    exact ⟨by linarith only [hr₁,hy.1],by linarith only [hr₂,hy.2]⟩
  obtain ⟨B,hB,h⟩ := bounds (j+2)
  apply hasDerivAt_of_floored_limits hr hrx hB j M C q hM diverges
  · intro y hy
    rw [projIcc_of_mem hab.le (hBall y hy)]
    exact (hF j).tendsto_at ⟨y,hBall y hy⟩
  · rw [projIcc_of_mem hab.le (Ioo_subset_Icc_self hx)]
    exact (hF (j+1)).tendsto_at ⟨x,Ioo_subset_Icc_self hx⟩
  · intro y hy
    apply Eventually.of_forall
    intro i k hlo hhi
    have helper (z : ℝ) (hz : z ∈ Icc a b) :
        ⌊M i*a⌋₊ ≤ ⌊M i*z⌋₊ ∧ ⌊M i*z⌋₊ ≤ ⌊M i*b⌋₊ := by
      constructor <;> apply Nat.floor_mono <;> exact mul_le_mul_of_nonneg_left
        (by first | exact hz.1 | exact hz.2) (hM i).le
    have h₁ := helper x (Ioo_subset_Icc_self hx)
    have h₂ := helper y (hBall y hy)
    exact h i k ((le_min h₁.1 h₂.1).trans hlo)
      (hhi.le.trans ((max_le h₁.2 h₂.2).trans (Nat.le_succ _)))

theorem window_profiles_derivative_subseq {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop) (bounds : WindowNodalBounds a b M C q) :
    ∃ (F : ℕ → Icc a b →ᵇ ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
      (∀ j, TendstoUniformly (fun i (x : Icc a b) => flooredInterpolation
        (M (sub i)) (C (sub i)) j (q (sub i)) x) (F j) atTop) ∧
      WindowDerivativeChain hab.le F := by
  choose A hA hBound using bounds
  let B (j : ℕ) : ℝ≥0 := ⟨A (j+1),hA _⟩
  obtain ⟨F,sub,hSub,hLim⟩ := window_profiles_diagonal (fun _ => a) (fun _ => b) (fun _ => ha)
    (fun _ => A) (fun _ => B) M C q hM
    (fun _ j i k hlo hhi => hBound j i k hlo hhi)
    (fun _ j i k hlo hhi => hBound (j+1) i k hlo (hhi.trans (Nat.le_succ _)))
  have hb : WindowNodalBounds a b (M ∘ sub) (C ∘ sub) (q ∘ sub) := by
    intro j
    exact ⟨A j,hA j,fun i k hlo hhi => hBound j (sub i) k hlo hhi⟩
  refine ⟨F 0,sub,hSub,hLim 0,?_⟩
  exact windowDerivativeChain_of_nodal_limits hab ha (M ∘ sub) (C ∘ sub) (q ∘ sub)
    (fun i => hM (sub i)) (diverges.comp hSub.tendsto_atTop) hb (F 0)
    (fun j => floor_uniform_of_interpolation_uniform ha _ _ _ (fun i => hM (sub i))
      (diverges.comp hSub.tendsto_atTop) hb j _ (hLim 0 j))

theorem window_all_orders_of_zeroth {a b : ℝ} (hab : a < b) (ha : 0 ≤ a)
    (M C : ℕ → ℝ) (q : ℕ → ℕ → ℝ) (hM : ∀ i, 0 < M i)
    (diverges : Tendsto M atTop atTop) (bounds : WindowNodalBounds a b M C q)
    (G : Icc a b →ᵇ ℝ)
    (hG : TendstoUniformly (fun i (x : Icc a b) => flooredInterpolation (M i) (C i) 0 (q i) x) G atTop) :
    ∃ F : ℕ → Icc a b →ᵇ ℝ, F 0 = G ∧ WindowDerivativeChain hab.le F ∧
      ∀ j, TendstoUniformly (fun i (x : Icc a b) =>
        scaled (M i) (C i) j (q i) ⌊M i*(x:ℝ)⌋₊) (F j) atTop := by
  obtain ⟨F,s,hs,hFs,hDer⟩ := window_profiles_derivative_subseq hab ha M C q hM diverges bounds
  have hBase : F 0 = G := by
    ext x
    exact tendsto_nhds_unique ((hFs 0).tendsto_at x) ((hG.tendsto_at x).comp hs.tendsto_atTop)
  refine ⟨F,hBase,hDer,fun j => floor_uniform_of_interpolation_uniform ha M C q hM diverges bounds j _ ?_⟩
  choose A hA hBound using bounds
  obtain ⟨u,hu,_⟩ := window_profiles_compact ha (⟨A (j+1),hA _⟩ : ℝ≥0) j M C q hM
    (hBound j) (fun i k hlo hhi => hBound (j+1) i k hlo (hhi.trans (Nat.le_succ _)))
  have H : Tendsto u atTop (𝓝 (F j)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    have hb : WindowNodalBounds a b (M ∘ ns) (C ∘ ns) (q ∘ ns) := by
      intro k
      exact ⟨A k,hA k,fun i k' hlo hhi => hBound k (ns i) k' hlo hhi⟩
    obtain ⟨V,ms,hms,hV,hVD⟩ := window_profiles_derivative_subseq hab ha
      (M ∘ ns) (C ∘ ns) (q ∘ ns) (fun i => hM (ns i)) (diverges.comp hns) hb
    have hB : V 0 = G := by
      ext x
      exact tendsto_nhds_unique ((hV 0).tendsto_at x)
        ((hG.tendsto_at x).comp (hns.comp hms.tendsto_atTop))
    have hEq := windowDerivativeChain_unique hab hVD hDer (hB.trans hBase.symm) j
    refine ⟨ms,?_⟩
    apply BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
    have eq : (fun i (x : Icc a b) => u (ns (ms i)) x) = fun i (x : Icc a b) =>
        flooredInterpolation (M (ns (ms i))) (C (ns (ms i))) j (q (ns (ms i))) x := by
      funext i x; exact hu (ns (ms i)) x
    simpa only [comp_def,show (fun i => ⇑(u (ns (ms i)))) = _ from eq,hEq] using hV j
  have eq : (fun i (x : Icc a b) => u i x) =
      fun i (x : Icc a b) => flooredInterpolation (M i) (C i) j (q i) x := by
    funext i x; exact hu i x
  exact eq ▸ BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp H

#print axioms window_all_orders_of_zeroth

end KiwiLean.R404

