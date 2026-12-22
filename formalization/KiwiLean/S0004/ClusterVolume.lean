import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cluster integral in S0004, §4. Nonnegative slope drops in
a Green matrix whose entries converge to a single positive number have a
limiting volume obtained by dilating the standard positive-orthant simplex.
A two-sided deterministic squeeze works also when the limiting ceiling is
zero and avoids moving boundaries in a dominated-convergence argument. -/
namespace KiwiLean.S0004

open MeasureTheory Set Filter
open scoped BigOperators Pointwise Topology

variable {ι : Type*} [Fintype ι]

/-- Simplex of nonnegative slope drops with bounded sum. -/
def dropSimplex (r : ℝ) : Set (ι → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ ∑ i, d i ≤ r}

/-- The feasible slope-drop vectors for one chain, in Green coordinates. -/
def dropPolytope (G : ι → ι → ℝ) (U : ι → ℝ) : Set (ι → ℝ) :=
  {d | (∀ i, 0 ≤ d i) ∧ ∀ i, ∑ j, G i j * d j ≤ U i}

private lemma index_le_sum {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (i : ι) :
    d i ≤ ∑ j, d j := Finset.single_le_sum (f := d) (fun j _ => hd j) (Finset.mem_univ i)

lemma dropSimplex_subset_cube (r : ℝ) :
    dropSimplex (ι := ι) r ⊆ Icc (fun _ => 0) (fun _ => r) := by
  intro d hd
  exact ⟨hd.1,fun i => (index_le_sum hd.1 i).trans hd.2⟩

lemma dropSimplex_volume_ne_top (r : ℝ) :
    volume (dropSimplex (ι := ι) r) ≠ ⊤ := by
  apply ne_of_lt
  exact (measure_mono (dropSimplex_subset_cube r)).trans_lt isCompact_Icc.measure_lt_top

lemma smul_dropSimplex_one {r : ℝ} (hr : 0 ≤ r) :
    r • dropSimplex (ι := ι) 1 = dropSimplex r := by
  ext d
  constructor
  · rintro ⟨e,he,rfl⟩
    refine ⟨fun i => mul_nonneg hr (he.1 i), ?_⟩
    change ∑ i, r * e i ≤ r
    rw [← Finset.mul_sum]
    simpa using mul_le_mul_of_nonneg_left he.2 hr
  · intro hd
    rcases hr.eq_or_lt with rfl | hr
    · have hdz : d = 0 := by
        funext i
        exact le_antisymm ((index_le_sum hd.1 i).trans hd.2) (hd.1 i)
      refine ⟨0, ?_, ?_⟩
      · simp [dropSimplex]
      · simp [hdz]
    · refine ⟨fun i => d i / r, ⟨fun i => div_nonneg (hd.1 i) hr.le, ?_⟩, ?_⟩
      · rw [← Finset.sum_div, div_le_iff₀ hr, one_mul]
        exact hd.2
      · funext i
        change r * (d i / r) = d i
        field_simp

lemma dropSimplex_volume {r : ℝ} (hr : 0 ≤ r) :
    volume.real (dropSimplex (ι := ι) r) =
      r ^ Fintype.card ι * volume.real (dropSimplex (ι := ι) 1) := by
  conv_lhs => rw [← smul_dropSimplex_one hr]
  simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hr, Module.finrank_pi,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr _)]

/-- The factor left uncomputed by the squeeze is positive in every dimension;
normalizing it to 1/k! is not needed for strict comparison. -/
lemma unit_dropSimplex_volume_pos : 0 < volume.real (dropSimplex (ι := ι) 1) := by
  classical
  let c : ℝ := ((Fintype.card ι : ℝ)+1)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hbox : Icc (fun _ : ι => (0 : ℝ)) (fun _ => c) ⊆ dropSimplex 1 := by
    intro d hd
    refine ⟨hd.1, (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hd.2 i)).trans ?_⟩
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul, c]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hpos : 0 < volume.real (Icc (fun _ : ι => (0 : ℝ)) (fun _ => c)) := by
    rw [measureReal_def,Real.volume_Icc_pi_toReal (fun _ => hc.le)]
    exact Finset.prod_pos fun _ _ => by simpa using hc
  exact hpos.trans_le (measureReal_mono hbox (dropSimplex_volume_ne_top 1))

/-- Doubly bounded matrix entries enclose the entire slope-drop polytope
between scaled simplices. One row suffices for the upper estimate. -/
theorem dropPolytope_sandwich [Nonempty ι] (G : ι → ι → ℝ) (U : ι → ℝ)
    {gLow gHigh uLow uHigh : ℝ} (hgl : 0 < gLow) (hgh : 0 < gHigh)
    (hg : ∀ i j, gLow ≤ G i j ∧ G i j ≤ gHigh)
    (hu : ∀ i, uLow ≤ U i ∧ U i ≤ uHigh) :
    dropSimplex (uLow/gHigh) ⊆ dropPolytope G U ∧
      dropPolytope G U ⊆ dropSimplex (uHigh/gLow) := by
  constructor
  · intro d hd
    refine ⟨hd.1,fun i => ?_⟩
    calc
      ∑ j, G i j * d j ≤ ∑ j, gHigh * d j := Finset.sum_le_sum
        fun j _ => mul_le_mul_of_nonneg_right (hg i j).2 (hd.1 j)
      _ = (∑ j, d j) * gHigh := by rw [← Finset.mul_sum,mul_comm]
      _ ≤ uLow := (le_div_iff₀ hgh).mp hd.2
      _ ≤ U i := (hu i).1
  · intro d hd
    let i : ι := Classical.choice inferInstance
    refine ⟨hd.1,(le_div_iff₀ hgl).mpr ?_⟩
    calc
      (∑ j, d j) * gLow = ∑ j, gLow * d j := by rw [← Finset.mul_sum,mul_comm]
      _ ≤ ∑ j, G i j * d j := Finset.sum_le_sum
        fun j _ => mul_le_mul_of_nonneg_right (hg i j).1 (hd.1 j)
      _ ≤ U i := hd.2 i
      _ ≤ uHigh := (hu i).2

/-- Local matrix convergence collapsed to a single uniform error.  This
squeeze explicitly includes degenerate limiting height h=0. -/
theorem tendsto_dropPolytope_volume_of_error [Nonempty ι]
    {α : Type*} {l : Filter α} (G : α → ι → ι → ℝ) (U : α → ι → ℝ)
    (γ h : ℝ) (hg : 0 < γ) (hh : 0 ≤ h) (e : α → ℝ)
    (he : Tendsto e l (𝓝 0)) (he0 : ∀ t, 0 ≤ e t)
    (hG : ∀ t i j, |G t i j - γ| ≤ e t)
    (hU : ∀ t i, |U t i - h| ≤ e t) (hU0 : ∀ᶠ t in l, ∀ i, 0 ≤ U t i) :
    Tendsto (fun t => volume.real (dropPolytope (G t) (U t))) l
      (𝓝 ((h/γ)^(Fintype.card ι) * volume.real (dropSimplex (ι := ι) 1))) := by
  let C := volume.real (dropSimplex (ι := ι) 1)
  let rL := fun t => max 0 (h-e t) / (γ+e t)
  let rH := fun t => (h+e t) / (γ-e t)
  have hlo : Tendsto rL l (𝓝 (h/γ)) := by
    have H := (tendsto_const_nhds (x := (0 : ℝ))).max
      ((tendsto_const_nhds (x := h)).sub he)
    simpa [rL,max_eq_right hh,Pi.div_def] using H.div ((tendsto_const_nhds (x := γ)).add he)
      (by simpa using hg.ne')
  have hhi : Tendsto rH l (𝓝 (h/γ)) := by
    simpa [rH,Pi.div_def] using ((tendsto_const_nhds (x := h)).add he).div
      ((tendsto_const_nhds (x := γ)).sub he) (by simpa using hg.ne')
  have cut : ∀ᶠ t in l, e t < γ := he.eventually_lt_const hg
  have sandwich : ∀ᶠ t in l,
      (rL t)^Fintype.card ι * C ≤ volume.real (dropPolytope (G t) (U t)) ∧
      volume.real (dropPolytope (G t) (U t)) ≤ (rH t)^Fintype.card ι * C := by
    filter_upwards [cut,hU0] with t ht ht0
    have hgl := sub_pos.mpr ht
    have hgh := add_pos_of_pos_of_nonneg hg (he0 t)
    have hG' (i j : ι) : γ-e t ≤ G t i j ∧ G t i j ≤ γ+e t := by
      have hh' := abs_le.mp (hG t i j)
      constructor <;> linarith [hh'.1,hh'.2]
    have hU' (i : ι) : max 0 (h-e t) ≤ U t i ∧ U t i ≤ h+e t := by
      have hh' := abs_le.mp (hU t i)
      refine ⟨max_le (ht0 i) ?_,?_⟩ <;> linarith [hh'.1,hh'.2]
    obtain ⟨hL,hH⟩ := dropPolytope_sandwich (G t) (U t) hgl hgh hG' hU'
    have hfin := dropSimplex_volume_ne_top (ι := ι) (rH t)
    have hf' : volume (dropPolytope (G t) (U t)) ≠ ⊤ :=
      ((measure_mono hH).trans_lt hfin.lt_top).ne
    have hl0 : 0 ≤ rL t := div_nonneg (le_max_left _ _) hgh.le
    have hh0 : 0 ≤ rH t := div_nonneg (add_nonneg hh (he0 t)) hgl.le
    change (rL t)^Fintype.card ι * volume.real (dropSimplex (ι := ι) 1) ≤ _ ∧
      _ ≤ (rH t)^Fintype.card ι * volume.real (dropSimplex (ι := ι) 1)
    rw [← dropSimplex_volume hl0, ← dropSimplex_volume hh0]
    exact ⟨measureReal_mono hL hf', measureReal_mono hH hfin⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((hlo.pow _).mul_const C) ((hhi.pow _).mul_const C) (sandwich.mono fun _ h' => h'.1)
      (sandwich.mono fun _ h' => h'.2)

/-- The general constant-matrix limit from coordinate convergence alone,
not premised on a formula for the limiting volumes. -/
theorem tendsto_dropPolytope_volume [Nonempty ι]
    {α : Type*} {l : Filter α} (G : α → ι → ι → ℝ) (U : α → ι → ℝ)
    {γ h : ℝ} (hg : 0 < γ) (hh : 0 ≤ h)
    (hG : ∀ i j, Tendsto (fun t => G t i j) l (𝓝 γ))
    (hU : ∀ i, Tendsto (fun t => U t i) l (𝓝 h)) (hU0 : ∀ᶠ t in l, ∀ i, 0 ≤ U t i) :
    Tendsto (fun t => volume.real (dropPolytope (G t) (U t))) l
      (𝓝 ((h/γ)^(Fintype.card ι) * volume.real (dropSimplex (ι := ι) 1))) := by
  let A := fun t => ∑ i, ∑ j, |G t i j - γ|
  let B := fun t => ∑ i, |U t i - h|
  have hA0 (t : α) : 0 ≤ A t :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hB0 (t : α) : 0 ≤ B t := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hA : Tendsto A l (𝓝 0) := by
    have hi (i j : ι) : Tendsto (fun t => |G t i j - γ|) l (𝓝 0) := by
      simpa using ((hG i j).sub (tendsto_const_nhds (x := γ))).abs
    have hj (i : ι) : Tendsto (fun t => ∑ j, |G t i j - γ|) l (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun j _ => hi i j)
    simpa [A] using tendsto_finsetSum Finset.univ (fun i _ => hj i)
  have hB : Tendsto B l (𝓝 0) := by
    have hi (i : ι) : Tendsto (fun t => |U t i - h|) l (𝓝 0) := by
      simpa using ((hU i).sub (tendsto_const_nhds (x := h))).abs
    simpa [B] using tendsto_finsetSum Finset.univ (fun i _ => hi i)
  apply tendsto_dropPolytope_volume_of_error G U γ h hg hh (fun t => A t + B t)
      (by simpa using hA.add hB) (fun t => add_nonneg (hA0 t) (hB0 t)) _ _ hU0
  · intro t i j
    have h₁ := index_le_sum (d := fun j => |G t i j - γ|) (fun _ => abs_nonneg _) j
    have h₂ := index_le_sum (d := fun i => ∑ j, |G t i j - γ|)
      (fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _) i
    exact h₁.trans (h₂.trans (le_add_of_nonneg_right (hB0 t)))
  · intro t i
    exact (index_le_sum (d := fun i => |U t i - h|) (fun _ => abs_nonneg _) i).trans
      (le_add_of_nonneg_left (hA0 t))

/-- The Dirichlet Green kernel for an interval with zero boundary heights. -/
noncomputable def chainGreen (a b x y : ℝ) : ℝ :=
  (min x y-a)*(b-max x y)/(b-a)

/-- Actual S0004 kernels for abscissae coalescing at the interior point s.
No strict positivity of the limiting ceiling is needed. -/
theorem tendsto_clustered_green_volume [Nonempty ι]
    {α : Type*} {l : Filter α} (x U : α → ι → ℝ) {a s b h : ℝ} (has : a < s) (hsb : s < b)
    (hh : 0 ≤ h) (hx : ∀ i, Tendsto (fun t => x t i) l (𝓝 s))
    (hU : ∀ i, Tendsto (fun t => U t i) l (𝓝 h)) (hU0 : ∀ᶠ t in l, ∀ i, 0 ≤ U t i) :
    Tendsto (fun t => volume.real (dropPolytope (fun i j => chainGreen a b (x t i) (x t j)) (U t))) l
      (𝓝 ((h/((s-a)*(b-s)/(b-a)))^(Fintype.card ι) * volume.real (dropSimplex (ι := ι) 1))) := by
  have hba := sub_pos.mpr (has.trans hsb)
  have hsa := sub_pos.mpr has
  have hbs := sub_pos.mpr hsb
  refine tendsto_dropPolytope_volume _ _ (by positivity) hh (fun i j => ?_) hU hU0
  simpa [chainGreen] using ((((hx i).min (hx j)).sub (tendsto_const_nhds (x := a))).mul
    ((tendsto_const_nhds (x := b)).sub ((hx i).max (hx j)))).div_const (b-a)

end KiwiLean.S0004
