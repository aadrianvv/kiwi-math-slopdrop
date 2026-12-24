import KiwiLean.R007.WindowLimit
/-! Passage from factorized, positive-width endpoint rectangles to the
true finite-interval endpoint laws. The marks may have zero limiting mass;
neither positivity nor log-concavity of a marked event is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology

theorem marked_pin_limit {Z : ℝ → ℝ} {B : ℕ → ℝ → ℝ} {b r : ℕ → ℝ}
    (zero : 0 ≤ b 0) (err : Tendsto r atTop (𝓝 0))
    (lim : ∀ n, Tendsto (B n) atTop (𝓝 (b n)))
    (bounds : ∀ n, ∀ᶠ t in atTop, B n t ≤ Z t ∧ Z t ≤ B n t + r n) :
    ∃ c : ℝ, Tendsto Z atTop (𝓝 c) ∧ Tendsto b atTop (𝓝 c) := by
  obtain ⟨d,_,hd⟩ := narrow_windows (Z:=fun t => Z t+1)
    (L:=fun n t => B n t+1) (U:=fun n t => B n t+r n+1)
    (c:=fun n => b n+1) (d:=fun n => b n+r n+1)
    (fun n => (bounds n).mono fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩)
    (fun n => (lim n).add_const _) (fun n => ((lim n).add_const _).add_const _)
    (by linarith) (fun ε h => by
      obtain ⟨n,hn⟩ := (err.eventually (gt_mem_nhds h)).exists
      exact ⟨n,by linarith⟩)
  have hz : Tendsto Z atTop (𝓝 (d-1)) := by
    simpa only [add_sub_cancel_right] using hd.sub_const 1
  refine ⟨d-1,hz,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [err.eventually (gt_mem_nhds he)] with n hn
  have l := le_of_tendsto_of_tendsto (lim n) hz ((bounds n).mono fun _ h => h.1)
  have u := le_of_tendsto_of_tendsto hz ((lim n).add_const (r n)) ((bounds n).mono fun _ h => h.2)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- Uniform pin errors vanishing as the pin width shrinks preserve
factorization for the four combinations of no mark / one endpoint mark.
The base mass can then be divided out if positive. -/
theorem marked_rank_one {Z : Bool → Bool → ℝ → ℝ} {B : Bool → Bool → ℕ → ℝ → ℝ}
    {b : Bool → Bool → ℕ → ℝ} {r : ℕ → ℝ}
    (zero : ∀ i j, 0 ≤ b i j 0) (err : Tendsto r atTop (𝓝 0))
    (lim : ∀ i j n, Tendsto (B i j n) atTop (𝓝 (b i j n)))
    (bounds : ∀ i j n, ∀ᶠ t in atTop, B i j n t ≤ Z i j t ∧ Z i j t ≤ B i j n t+r n)
    (factor : ∀ n, b true true n * b false false n = b true false n * b false true n) :
    ∃ c : Bool → Bool → ℝ, (∀ i j, Tendsto (Z i j) atTop (𝓝 (c i j))) ∧
      c true true * c false false = c true false * c false true := by
  choose c hz hb using fun i j => marked_pin_limit (zero i j) err (lim i j) (bounds i j)
  refine ⟨c,hz,?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((hb true true).mul (hb false false))
    ((hb true false).mul (hb false true)) (Eventually.of_forall factor)

#print axioms marked_pin_limit
#print axioms marked_rank_one
end KiwiLean.R007.Gaussian
