import KiwiLean.P5e.SpectralPositive

/-! A connected-chain comparison with a common constant over all
nonnegative profiles. In particular the ball masses of the dyadic
orbit are bounded below by an exponential, never superexponentially
small. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} {v x y : E}

def Rel (K : Set E) (x y : E) :=
  ∃ C > (0:ℝ), ∀ f : E → ℝ, Profile K f → f x ≤ C*f y

omit [Nontrivial E] in
theorem Rel.trans {z : E} (h : Rel K x y) (h' : Rel K y z) : Rel K x z := by
  obtain ⟨C,hC,hh⟩ := h
  obtain ⟨D,hD,hh'⟩ := h'
  refine ⟨C*D,mul_pos hC hD,fun f hf ↦ ?_⟩
  rw [mul_assoc]
  exact (hh f hf).trans (mul_le_mul_of_nonneg_left (hh' f hf) hC.le)

theorem close_rel {s : ℝ} (hs : 0 < s) (hy : closedBall y s ⊆ ball (0:E) 1 ∩ Kᶜ)
    (hx : dist x y < s/2) : Rel K x y := by
  let d := Module.finrank ℝ E
  refine ⟨s^d/(s/2)^d,by positivity,fun f hf ↦ ?_⟩
  have hh : closedBall y s ⊆ closedBall (0:E) 2 :=
    hy.trans (inter_subset_left.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (f x)]
  exact hf.compare (by positivity) hs hh (hy.trans inter_subset_right) (by linarith)

theorem harnack (hk : Pointed K) (hv : v ∈ K) (hn : v ≠ 0)
    (hx : x ∈ ball (0:E) 1 ∩ Kᶜ) (hy : y ∈ ball (0:E) 1 ∩ Kᶜ) :
    Rel K x y := by
  let A := ball (0:E) 1 ∩ Kᶜ
  let U := A ∩ {z | Rel K x z}
  let V := A ∩ {z | ¬ Rel K x z}
  have ha : IsOpen A := isOpen_ball.inter hk.closed.isOpen_compl
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨R,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (ha.mem_nhds hz.1)
    refine inter_mem (ha.mem_nhds hz.1) (mem_of_superset
      (ball_mem_nhds z (show 0 < R/4 by positivity)) ?_)
    intro w hw
    have hh := mem_ball.mp hw
    refine Rel.trans hz.2 (close_rel (s := R/2) (by positivity) ?_ ?_)
    · intro a ha'
      exact hu ((dist_triangle a w z).trans (by linarith only [hh,mem_closedBall.mp ha',hr]))
    rw [dist_comm]
    linarith only [hh]
  have ho' : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨R,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (ha.mem_nhds hz.1)
    refine inter_mem (ha.mem_nhds hz.1) (mem_of_superset (ball_mem_nhds z (half_pos hr)) ?_)
    exact fun w hw he ↦ hz.2 (Rel.trans he (close_rel hr hu hw))
  have hs : A ⊆ U ∪ V := by
    intro z hz
    by_cases h : Rel K x z
    · exact Or.inl ⟨hz,h⟩
    exact Or.inr ⟨hz,h⟩
  by_contra hh
  have hi : Rel K x x := ⟨1,one_pos,fun _ _ ↦ by rw [one_mul]⟩
  obtain ⟨z,_,hu,hv'⟩ := connected_inside hk hv hn U V ho ho' hs
    ⟨x,hx,hx,hi⟩ ⟨y,hy,hy,hh⟩
  exact hv'.2 hu.2

def orbit (f : E → ℝ) (i : ℕ) (x : E) := f (((2:ℝ)⁻¹)^i • x)
def weights (f : E → ℝ) (i : ℕ) := ∫ x in ball (0:E) 1, orbit f i x

variable {f : E → ℝ} (hk : Pointed K) (hf : Profile K f)
include hk hf

omit [Nontrivial E] in
theorem orbit_profile (i : ℕ) : Profile K (orbit f i) :=
  hf.shrink hk (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

omit hk hf [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem orbit_succ (f : E → ℝ) (i : ℕ) (x : E) :
    orbit f (i+1) x = orbit f i ((2:ℝ)⁻¹ • x) := by
  rw [orbit,orbit,smul_smul,pow_succ]

theorem weight_lower (hv : v ∈ K) (hn : v ≠ 0) (hx : x ∈ ball (0:E) 1)
    (hp : 0 < f x) : ∃ q > (0:ℝ), ∃ c > (0:ℝ), ∀ n : ℕ, c*q^n ≤ weights f n := by
  have hx' : x ∉ K := fun h ↦ hp.ne' (hf.zero x h)
  have hy : (2:ℝ)⁻¹ • x ∈ ball (0:E) 1 ∩ Kᶜ := by
    constructor
    · rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num)]
      rw [mem_ball,dist_zero_right] at hx
      linarith
    intro hh
    have he := hk.smul 2 (by norm_num) _ hh
    rw [smul_inv_smul₀ (by norm_num)] at he
    exact hx' he
  obtain ⟨C,hC,he⟩ := harnack hk hv hn (x := x) ⟨hx,hx'⟩ hy
  have hu (n : ℕ) : f x * (C⁻¹)^n ≤ orbit f n x := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      rw [orbit_succ,pow_succ',mul_left_comm,inv_mul_le_iff₀ hC]
      exact ih.trans (he _ (orbit_profile hk hf n))
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
  have h₀ : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  refine ⟨C⁻¹,by positivity,volume.real (ball x r) * f x,mul_pos h₀ hp,fun n ↦ ?_⟩
  rw [mul_assoc]
  have ht := orbit_profile hk hf n
  exact (mul_le_mul_of_nonneg_left (hu n) h₀.le).trans
    ((ht.sub_ball (hh.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))))).trans
    (setIntegral_mono_set (ht.ball_int 0 1) (ae_of_all _ ht.nonneg)
      (ae_of_all _ (ball_subset_closedBall.trans hh))))

#print axioms weight_lower
end
end KiwiLean.P5e.Cone.Caps
