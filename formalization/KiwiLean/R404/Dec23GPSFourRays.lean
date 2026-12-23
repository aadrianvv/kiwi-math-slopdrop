import KiwiLean.R398.ArmDomain

/-! Four deterministic vertex-disjoint rays of alternating color and positive
cylinder mass under the *actual* iid site measure. The same geometry shows
that every tile meeting a square of half-width < 1/4 is the center tile. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace KiwiLean.R404.Triangular.GPSRays
open KiwiLean.R398.Arm

def ray (i : Fin 4) (k : ℕ) : Site :=
  match i.val with
  | 0 => ((k:ℤ)+1,0)
  | 1 => (0,(k:ℤ)+1)
  | 2 => (-((k:ℤ)+1),0)
  | _ => (0,-((k:ℤ)+1))

def color (z : Site) : Bool := decide (z.2 = 0)

theorem ray_colored (i : Fin 4) (k : ℕ) :
    ray i k ≠ 0 ∧ color (ray i k) = decide (i.val % 2 = 0) := by
  fin_cases i <;> simp [ray,color,Prod.ext_iff] <;> omega

theorem rays_disjoint : Pairwise (fun i j => Disjoint (range (ray i)) (range (ray j))) := by
  intro i j h
  apply Set.disjoint_left.mpr
  rintro x ⟨k,rfl⟩ ⟨m,hh⟩
  fin_cases i <;> fin_cases j <;> simp_all [ray,Prod.ext_iff] <;> omega

theorem ray_adjacent (i : Fin 4) (k : ℕ) : adjacent (ray i k) (ray i (k+1)) := by
  fin_cases i <;> simp [ray,adjacent]

theorem ray_walk (i : Fin 4) (k : ℕ) :
    Walk (range (ray i)) (ray i 0) (ray i k) := by
  induction k with
  | zero => exact Walk.refl ⟨0,rfl⟩
  | succ k ih => exact ih.tail (ray_adjacent i k) ⟨k+1,rfl⟩

theorem ray_radius (i : Fin 4) (k : ℕ) : euclideanRadius (ray i k) = (k:ℝ)+1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  change euclideanRadius (ray i k) ^ 2 = ((k:ℝ)+1)^2
  rw [euclideanRadius_sq]
  fin_cases i <;> simp [ray] <;> ring

/-- Finite assignments have strictly positive probability even when the
specified colors are not all the same. No independence of arm events. -/
theorem finite_bias_support {p : Icc (0:ℝ) 1} (hp : (p : ℝ) ∈ Ioo (0:ℝ) 1)
    {A : Set Config} (ω : Config) {S : Set Site} (hS : S.Finite)
    (hA : ∀ ν : Config, EqOn ω ν S → ν ∈ A) : 0 < (siteLaw p).real A := by
  let s := hS.toFinset
  let C := (s : Set Site).pi (fun z => ({ω z} : Set Bool))
  have sub : C ⊆ A := by
    intro ν hν
    apply hA
    intro z hz
    exact (hν z (by simpa only [s,Set.Finite.coe_toFinset] using hz)).symm
  have one (z : Site) : 0 < (bernoulliMeasure true false p).real {ω z} := by
    cases h : ω z with
    | true => rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp) (by simp)]; exact hp.1
    | false => rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) (by simp)]; exact sub_pos.mpr hp.2
  have hm : (siteLaw p) C ≠ 0 := by
    change (Measure.infinitePi fun _ : Site => bernoulliMeasure true false p)
      ((s : Set Site).pi (fun z => ({ω z} : Set Bool))) ≠ 0
    rw [Measure.infinitePi_pi _ (fun z _ => measurableSet_singleton (ω z))]
    exact Finset.prod_ne_zero_iff.mpr (fun z _ => (measureReal_ne_zero_iff (measure_ne_top (bernoulliMeasure true false p) {ω z})).mp (one z).ne')
  exact (lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff (measure_ne_top (siteLaw p) C)).mpr hm).symm).trans_le
    (measureReal_mono sub)

theorem separated_center {x : Site} (hx : x ≠ 0) : 1 ≤ ‖center x‖ := by
  rw [center_norm]
  let a := x.1
  let b := x.2
  have H : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    exact hx (Prod.ext h.1 h.2)
  have hQ : 0 < a^2+a*b+b^2 := by
    rcases H with ha|hb
    · nlinarith only [sq_pos_of_ne_zero ha,sq_nonneg b,sq_nonneg (a+b)]
    · nlinarith only [sq_nonneg a,sq_pos_of_ne_zero hb,sq_nonneg (a+b)]
  have hi : 1 ≤ a^2+a*b+b^2 := by omega
  have hc : (1:ℝ) ≤ (a:ℝ)^2 + (a:ℝ)*(b:ℝ)+(b:ℝ)^2 := by exact_mod_cast hi
  refine (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp ?_
  change (1:ℝ)^2 ≤ euclideanRadius x ^ 2
  rw [euclideanRadius_sq]
  simpa only [one_pow,a,b] using hc

theorem only_center_tile {z : ℂ} {s : Site} (hf : z ∈ tile s)
    (hz : max |z.re| |z.im| < 1/4) : s = 0 := by
  have cz : center 0 = 0 := norm_eq_zero.mp ((center_norm 0).trans euclideanRadius_zero)
  have h := hf 0
  rw [cz,dist_zero_right] at h
  have H := dist_triangle (center s) z 0
  rw [dist_zero_right,dist_zero_right,dist_comm (center s) z] at H
  by_contra nn
  linarith only [H,h,separated_center nn,Complex.norm_le_abs_re_add_abs_im z,
    lt_of_le_of_lt (le_max_left _ _) hz,lt_of_le_of_lt (le_max_right _ _) hz]

#print axioms ray_walk
#print axioms rays_disjoint
#print axioms finite_bias_support
#print axioms only_center_tile
end KiwiLean.R404.Triangular.GPSRays
