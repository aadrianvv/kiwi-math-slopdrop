import KiwiLean.R404.MomentCondition

/-! # A criterion on ordinary conditional probabilities

Condition on independent single-site exits in disjoint fixed disks.
The remaining comparison concerns only numbers in the unit interval.
The absolute normalization is supplied by the single-disk law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

theorem across_mul {f a b x y : ℕ → ℝ} {c : ℝ} (cp : 0 ≤ c)
    (conv : Tendsto f atTop (𝓝 c)) (cmp : leAcross a b)
    (pa : ∀ i, a i ∈ Icc (0:ℝ) 1) (pb : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (eq : ∀ᶠ i in atTop, x i = f i * a i ∧ y i = f i * b i) : leAcross x y := by
  have shift : Tendsto (fun i => |f i-c|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (conv.sub_const c).abs
  have top : Tendsto (fun p : ℕ × ℕ => c*max (a p.1-b p.2) 0 +
      |f p.1-c| + |f p.2-c|) atTop (𝓝 0) := by
    unfold leAcross at cmp
    simpa only [mul_zero,add_zero,Function.comp_apply] using
      ((cmp.const_mul c).add (shift.comp left_mesh)).add (shift.comp right_mesh)
  apply tendsto_const_nhds.squeeze' top (Eventually.of_forall fun _ => le_max_right ..)
  filter_upwards [left_mesh.eventually eq,right_mesh.eventually eq] with p l r
  apply max_le
  · rw [l.1,r.2]
    have up := mul_le_mul (le_abs_self (f p.1-c)) (pa p.1).2 (pa p.1).1 (abs_nonneg _)
    have down := mul_le_mul (neg_le_abs (f p.2-c)) (pb p.2).2 (pb p.2).1 (abs_nonneg _)
    have main := mul_le_mul_of_nonneg_left (le_max_left (a p.1-b p.2) 0) cp
    linarith only [up,down,main]
  exact add_nonneg (add_nonneg (mul_nonneg cp (le_max_right ..)) (abs_nonneg _)) (abs_nonneg _)

def ConditionalTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ (Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) ∧
        leAcross (conditional e γ ρ S B y t) (conditional e γ ρ S B y u)

theorem fixed_of_conditional {c : ℝ} (cp : 0 < c)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    {e : ℝ} (input : ConditionalTests e) : FixedTests e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono fun γ g B k t u tp tu u1 => ?_
  have gp : 0 < γ := g.2
  filter_upwards [g.1 B k t u tp tu u1] with y test
  intro inj
  obtain ⟨ρ,pos,small,dist,ok⟩ := test inj
  exact across_mul (by positivity) ((normalized_limit sharp gp pos).pow k) ok
    (conditional_range _ _ _ _ _ _ _) (conditional_range _ _ _ _ _ _ _)
    ((conditional_eq gp pos small dist).mono fun _ eq => ⟨eq S B t,eq S B u⟩)

theorem snapshot_of_conditional {c : ℝ} (cp : 0 < c)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), ConditionalTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_fixed cp sharp.powerOrder (input.mono fun _ h => fixed_of_conditional cp sharp h)

#print axioms snapshot_of_conditional
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
