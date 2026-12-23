import KiwiLean.S0006.CrossoverClipLower
import KiwiLean.S0006.CrossoverHull

/-! Reduction of the near-full-dimensional distance estimate to explicit
lower/upper bounds for the axial normalization integral. This is purely
deterministic and does not assume any probabilistic asymptotic. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal symmDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]

/-- At the near-critical parameter α=1/2+κ/√n, the numerator estimates
combine with a two-sided n^-1/4 mass estimate to give the sharp order
κ^(5/2). No asymptotic hypotheses on κ are needed. -/
theorem crossover_relative_distance_from_mass_bounds
    (n : ℕ) (hn : 100≤n) (hd : Module.finrank ℝ F=n-1)
    (κ A B : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) (hA : 0<A) (hB : 0<B)
    (hlo : A*((volume : Measure F).real (closedBall 0 1)/Real.sqrt (Real.sqrt (n:ℝ))) ≤
      (volume : Measure (ℝ × F)).real (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ))))
    (hhi : (volume : Measure (ℝ × F)).real (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ))) ≤
      B*((volume : Measure F).real (closedBall 0 1)/Real.sqrt (Real.sqrt (n:ℝ)))) :
    (∀ D : Set (ℝ × F), Convex ℝ D →
      ENNReal.ofReal ((κ^2*Real.sqrt κ/(240*B))*
        (volume : Measure (ℝ × F)).real (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ)))) ≤
        volume (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ)) ∆ D)) ∧
    ∃ D : Set (ℝ × F), Convex ℝ D ∧
      D=convexHull ℝ (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ))) ∧
      volume (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ)) ∆ D) ≠ ⊤ ∧
      (volume : Measure (ℝ × F)).real (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ)) ∆ D) ≤
        ((64*Real.exp 8/A)*(κ^2*Real.sqrt κ))*
        (volume : Measure (ℝ × F)).real (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ))) := by
  let α : ℝ := 1/2+κ/Real.sqrt (n:ℝ)
  let p:=2*α-1
  let u:=Real.sqrt (Real.sqrt (n:ℝ))
  let V:ℝ := volume.real (closedBall (0:F) 1)
  let M:ℝ := volume.real (crossOriginalProduct F α)
  let d:ℕ := Module.finrank ℝ F
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hu : 0<u := Real.sqrt_pos.mpr hs
  have hα : 1/2<α := by dsimp [α]; linarith [div_pos hκ hs]
  have hs10 : (10:ℝ)≤Real.sqrt (n:ℝ) := by
    rw [←Real.sqrt_sq (by norm_num : (0:ℝ)≤10)]
    apply Real.sqrt_le_sqrt
    norm_num
    exact_mod_cast hn
  have hα1 : α≤3/5 := by
    dsimp [α]
    have h : κ/Real.sqrt (n:ℝ)≤(1/10:ℝ) := (div_le_iff₀ hs).mpr (by linarith)
    linarith
  have hp : 0<p := by dsimp [p]; linarith
  have hpdef : p=2*κ/Real.sqrt (n:ℝ) := by dsimp [p,α]; ring
  have hp2 : p^2=4*κ^2/(n:ℝ) := by rw [hpdef,div_pow,Real.sq_sqrt hn0.le]; ring
  have hpS : Real.sqrt p=Real.sqrt 2*Real.sqrt κ/u := by
    rw [hpdef,Real.sqrt_div (by positivity),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have hdle : (d:ℝ)≤n := by dsimp [d]; rw [hd]; exact_mod_cast (Nat.sub_le n 1)
  have hdge : (n:ℝ)/2≤d := by
    dsimp [d]
    rw [hd,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have hn' : 2≤(n:ℝ) := by exact_mod_cast (show 2≤n by omega)
    linarith
  have hdn0 : 0≤(d:ℝ)/(n:ℝ) := by positivity
  have hdnlo : (1/2:ℝ)≤(d:ℝ)/(n:ℝ) := (le_div_iff₀ hn0).mpr (by linarith)
  have hdnhi : (d:ℝ)/(n:ℝ)≤1 := (div_le_iff₀ hn0).mpr (by simpa using hdle)
  have hκsq : κ^2≤1 := by simpa using pow_le_pow_left₀ hκ.le hκ1 2
  have hpBound : (d:ℝ)*p^2≤4 := by
    rw [hp2]
    have heq : (d:ℝ)*(4*κ^2/(n:ℝ))=4*κ^2*((d:ℝ)/(n:ℝ)) := by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hdnhi (show 0≤4*κ^2 by positivity)]
  have hs2lo : 1≤Real.sqrt 2 := by simp
  have hs2hi : Real.sqrt 2≤2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hV : 0≤V := measureReal_nonneg
  have hcore : (d:ℝ)*p^2*Real.sqrt p*V =
      (4*(Real.sqrt 2)*((d:ℝ)/(n:ℝ)))*(κ^2*Real.sqrt κ)*(V/u) := by
    rw [hp2,hpS]
    ring
  have hcoreLo : 2*(κ^2*Real.sqrt κ)*(V/u)≤(d:ℝ)*p^2*Real.sqrt p*V := by
    rw [hcore]
    have hfac : 2≤4*(Real.sqrt 2)*((d:ℝ)/(n:ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hdnlo (Real.sqrt_nonneg 2),mul_le_mul_of_nonneg_right hs2lo (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) (div_nonneg hV hu.le)
  have hcoreHi : (d:ℝ)*p^2*Real.sqrt p*V≤8*(κ^2*Real.sqrt κ)*(V/u) := by
    rw [hcore]
    have hfac : 4*(Real.sqrt 2)*((d:ℝ)/(n:ℝ))≤8 := by
      nlinarith [mul_le_mul_of_nonneg_left hdnhi (Real.sqrt_nonneg 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity)) (div_nonneg hV hu.le)
  have hM : 0≤M := measureReal_nonneg
  change A*(V/u)≤M at hlo
  change M≤B*(V/u) at hhi
  constructor
  · intro D hD
    have h := cross_distance_lower_numerator α hα hα1 hD
    change ENNReal.ofReal ((d:ℝ)*p^2*Real.sqrt p/480*V)≤volume (crossOriginalProduct F α ∆ D) at h
    apply le_trans _ h
    apply ENNReal.ofReal_le_ofReal
    change (κ^2*Real.sqrt κ/(240*B))*M ≤ _
    have hc : 0≤κ^2*Real.sqrt κ/(240*B) := by positivity
    have hm := mul_le_mul_of_nonneg_left hhi hc
    have heq : (κ^2*Real.sqrt κ/(240*B))*(B*(V/u))=(κ^2*Real.sqrt κ)*(V/u)/240 := by field_simp [hB.ne']
    rw [heq] at hm
    nlinarith
  · have hset : crossOriginalProduct F α ∆ crossClipProduct F α ⊆
        Icc (-(crossWaistEdge α)) (crossWaistEdge α) ×ˢ closedBall (0:F) (Real.sqrt (crossMaxSq α)) := by
        intro x hx
        have h := crossClip_difference_subset (F:=F) α hα (by linarith) hx
        exact ⟨h.1,h.2.1⟩
    have hfin : (volume : Measure (ℝ × F)) (crossOriginalProduct F α ∆ crossClipProduct F α)≠⊤ :=
      measure_ne_top_of_subset hset (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne
    refine ⟨crossClipProduct F α,crossClip_convex α (by linarith) (by linarith),
      crossClip_eq_convexHull α hα (by linarith), hfin, ?_⟩
    have hh := crossClip_volume_upper (F:=F) α hα hα1 (by exact hpBound)
    change volume.real (crossOriginalProduct F α ∆ crossClipProduct F α) ≤
      8*Real.exp 8*(d:ℝ)*p^2*Real.sqrt p*V at hh
    change _≤((64*Real.exp 8/A)*(κ^2*Real.sqrt κ))*M
    have hc : 0≤(64*Real.exp 8/A)*(κ^2*Real.sqrt κ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hlo hc
    have heq : ((64*Real.exp 8/A)*(κ^2*Real.sqrt κ))*(A*(V/u))=
      64*Real.exp 8*(κ^2*Real.sqrt κ)*(V/u) := by field_simp [hA.ne']
    rw [heq] at hm
    calc
      _ ≤ 8*Real.exp 8*(d:ℝ)*p^2*Real.sqrt p*V := hh
      _ = (8*Real.exp 8)*((d:ℝ)*p^2*Real.sqrt p*V) := by ring
      _ ≤ (8*Real.exp 8)*(8*(κ^2*Real.sqrt κ)*(V/u)) := mul_le_mul_of_nonneg_left hcoreHi (by positivity)
      _ = 64*Real.exp 8*(κ^2*Real.sqrt κ)*(V/u) := by ring
      _ ≤ _ := hm

end KiwiLean.S0006
