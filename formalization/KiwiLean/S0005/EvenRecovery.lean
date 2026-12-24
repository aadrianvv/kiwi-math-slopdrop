import KiwiLean.S0005.EvenPairs

/-! S0005. Recover the reflection-invariant Fourier data from a
single coordinate of the unit direction in the plane. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

namespace DynkinMoments

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {o : Observations Ω} {g : Ω → Y}

def block (v : Mode → Mode → Lp ℂ 2 μ) (i j : Mode) : Lp ℂ 2 μ :=
  v i j + v i.bar j.bar + v i j.bar + v i.bar j

theorem block_ae (v : Mode → Mode → Lp ℂ 2 μ) (i j : Mode) :
    ⇑(block v i j) =ᵐ[μ] fun ω =>
      v i j ω + v i.bar j.bar ω + v i j.bar ω + v i.bar j ω := by
  filter_upwards [Lp.coeFn_add (v i j + v i.bar j.bar + v i j.bar) (v i.bar j),
    Lp.coeFn_add (v i j + v i.bar j.bar) (v i j.bar),
    Lp.coeFn_add (v i j) (v i.bar j.bar)] with ω a b c
  rw [block,a,Pi.add_apply,b,Pi.add_apply,c,Pi.add_apply]

private theorem shrink {c : ℝ} (hc : 1 ≤ c) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (v : X) : ‖(c:ℂ)⁻¹ • v‖ ≤ ‖v‖ := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hc.trans (le_abs_self _)))

variable [IsProbabilityMeasure μ] (h : DynkinMoments μ o)

def evenR (i j : Mode) : Lp ℂ 2 μ := (i.link j:ℂ)⁻¹ • block h.rawR i j

def evenE (i j : Mode) : Lp ℂ 2 μ := (i.link j:ℂ)⁻¹ •
  (block h.rawE i j + h.tailU i j.bar + h.tailU i.bar j)

theorem evenR_bound (i j : Mode) (link : 1 ≤ i.link j) :
    ‖h.evenR i j‖^2 ≤ (4 * Real.sqrt (o.pairCost μ i.p j.p i.p j.p))^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  refine (shrink link _).trans ?_
  unfold block
  refine (norm_add_le ..).trans ?_
  have t := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (h.rawR_bound i j) (h.rawR_bound i.bar j.bar)))
    (h.rawR_bound i j.bar))
  refine (add_le_add t (h.rawR_bound i.bar j)).trans ?_
  simp only [bar]
  linarith

theorem raw_block_decay (a b : Mode) {i j : ℕ → Mode} {p q : ℕ}
    (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (gi : Tendsto (fun n => (i n).scale) atTop atTop)
    (gj : Tendsto (fun n => (j n).scale) atTop atTop) :
    Tendsto (fun n => inner ℂ (h.rawR a b) (block h.rawR (i n) (j n))) atTop (𝓝 0) := by
  have bi : ∀ n, (i n).bar.p = p := hi
  have bj : ∀ n, (j n).bar.p = q := hj
  have x := tendsto_zero_iff_norm_tendsto_zero.mpr (h.pair_decay a.bar b.bar hi hj gi gj)
  have y := tendsto_zero_iff_norm_tendsto_zero.mpr
    (h.pair_decay a.bar b.bar bi bj (bar_grows gi) (bar_grows gj))
  have z := tendsto_zero_iff_norm_tendsto_zero.mpr (h.pair_decay a.bar b.bar hi bj gi (bar_grows gj))
  have w := tendsto_zero_iff_norm_tendsto_zero.mpr (h.pair_decay a.bar b.bar bi hj (bar_grows gi) gj)
  simp only [block,inner_add_right,h.rawR_inner]
  simpa only [add_zero] using ((x.add y).add z).add w

theorem evenR_decay (a b : Mode) {i j : ℕ → Mode} {p q : ℕ}
    (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (link : ∀ n, 1 ≤ (i n).link (j n))
    (gi : Tendsto (fun n => (i n).scale) atTop atTop)
    (gj : Tendsto (fun n => (j n).scale) atTop atTop) :
    Tendsto (fun n => inner ℂ (h.evenR a b) (h.evenR (i n) (j n))) atTop (𝓝 0) := by
  have v (x y : Mode) := h.raw_block_decay x y hi hj gi gj
  have t : Tendsto (fun n => inner ℂ (block h.rawR a b) (block h.rawR (i n) (j n))) atTop (𝓝 0) := by
    conv in block _ a b => unfold block
    simp only [inner_add_left]
    simpa only [add_zero] using
      (((v a b).add (v a.bar b.bar)).add (v a b.bar)).add (v a.bar b)
  have w : Tendsto (fun n => inner ℂ (h.evenR a b) (block h.rawR (i n) (j n))) atTop (𝓝 0) := by
    simp only [evenR,inner_smul_left]
    simpa only [mul_zero] using t.const_mul ((starRingEnd ℂ) ((a.link b:ℂ)⁻¹))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp w)
  intro n
  rw [evenR,evenR,inner_smul_right,←smul_eq_mul]
  exact shrink (link n) _

theorem evenE_decay {i j : ℕ → Mode} {p q : ℕ}
    (hi : ∀ n, (i n).p = p) (hj : ∀ n, (j n).p = q)
    (link : ∀ n, 1 ≤ (i n).link (j n))
    (gi : Tendsto (fun n => (i n).scale) atTop atTop)
    (gj : Tendsto (fun n => (j n).scale) atTop atTop)
    (gd : Tendsto (fun n => ((i n).join (j n).bar).scale) atTop atTop) :
    Tendsto (fun n => h.evenE (i n) (j n)) atTop (𝓝 0) := by
  have bi : ∀ n, (i n).bar.p = p := hi
  have bj : ∀ n, (j n).bar.p = q := hj
  have bd : Tendsto (fun n => ((i n).bar.join (j n)).scale) atTop atTop := by
    have e (n : ℕ) : (i n).bar.join (j n) = ((i n).join (j n).bar).bar := by
      rw [←join_bar,bar_bar]
    simp_rw [e,scale_bar]
    exact gd
  have a := h.rawE_decay hi hj gi gj
  have b := h.rawE_decay bi bj (bar_grows gi) (bar_grows gj)
  have c := h.rawE_decay hi bj gi (bar_grows gj)
  have d := h.rawE_decay bi hj (bar_grows gi) gj
  have t := ((((a.add b).add c).add d).add (h.tailU_decay hi bj gd)).add (h.tailU_decay bi hj bd)
  simp only [add_zero] at t
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => shrink (link n) _) (tendsto_zero_iff_norm_tendsto_zero.mp t))

theorem even_seen (i j : Mode) (link : 1 ≤ i.link j)
    (si : Recoverable μ g (fun ω => o.U i ω + o.U i.bar ω))
    (sj : Recoverable μ g (fun ω => o.U j ω + o.U j.bar ω)) :
    Recoverable μ g (fun ω => (o.U (i.join j) ω + o.U (i.join j).bar ω) +
      h.evenR i j ω + h.evenE i j ω) := by
  let c := (i.link j:ℂ)⁻¹
  let f := block h.rawE i j
  apply ((Recoverable.const (c * factor i j)).mul (si.mul sj)).congr
  filter_upwards [h.raw_identity i j,h.raw_identity i.bar j.bar,
    h.raw_identity i j.bar,h.raw_identity i.bar j,block_ae h.rawR i j,
    block_ae h.rawE i j,h.tailU_ae i j.bar,h.tailU_ae i.bar j,
    Lp.coeFn_smul c (block h.rawR i j),
    Lp.coeFn_smul c (f + h.tailU i j.bar + h.tailU i.bar j),
    Lp.coeFn_add (f + h.tailU i j.bar) (h.tailU i.bar j),
    Lp.coeFn_add f (h.tailU i j.bar)] with ω a b d e r s u v x y z w
  change _ = _ + (c • block h.rawR i j) ω + (c • (f + h.tailU i j.bar + h.tailU i.bar j)) ω
  rw [x,y,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,z,Pi.add_apply,w,Pi.add_apply]
  unfold f
  rw [r,s,u,v]
  have fb : factor i.bar j.bar = factor i j := by simp [factor]
  have fi : factor i.bar j = factor i j := by simp [factor]
  have fj : factor i j.bar = factor i j := by simp [factor]
  rw [fb,join_bar,link_bar] at b
  rw [fj] at d
  rw [fi] at e
  have nc : c * (i.link j:ℂ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast (zero_lt_one.trans_le link).ne')
  linear_combination c * a + c * b + c * d + c * e +
    (o.U (i.join j) ω + o.U (i.join j).bar ω) * nc

include h in
theorem recover_even (base : ∀ k : ℤ,
    Recoverable μ g (fun ω => o.U ⟨0,k⟩ ω + o.U (Mode.bar ⟨0,k⟩) ω)) (i : Mode) :
    Recoverable μ g (fun ω => o.U i ω + o.U i.bar ω) := by
  obtain ⟨p,k⟩ := i
  induction p generalizing k with
  | zero => exact base _
  | succ p ih =>
    have u : ∀ n, (high k n).p = 0 := fun _ => rfl
    have v : ∀ n, (low p k n).p = p := fun _ => rfl
    refine Recoverable.average (fun n => h.evenR (high k n) (low p k n))
      (fun n => h.evenE (high k n) (low p k n))
      ((4 * Real.sqrt (o.pairCost μ 0 p 0 p))^2)
      (fun n => h.evenR_bound _ _ (high_link p k n))
      (fun n => h.evenR_decay _ _ u v (high_link p k) (high_grows k) (low_grows p k))
      (h.evenE_decay u v (high_link p k) (high_grows k) (low_grows p k)
        (difference_grows p k)) ?_
    intro n
    have t := h.even_seen (high k n) (low p k n) (high_link p k n) (base _) (ih _)
    rw [high_low] at t
    exact t

end DynkinMoments
#print axioms DynkinMoments.recover_even
end KiwiLean.S0005
