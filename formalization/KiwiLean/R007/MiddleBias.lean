import KiwiLean.R007.MiddleEffect

/-! # A favorable middle block with an arbitrary fixed margin and bounded net charge -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m : ℕ} {M t K : ℝ}

def allowance := 8*prefixMomentConstant 2
def amplitude (K : ℝ) := 32*(K+2*allowance)
def blockFee (K : ℝ) := (32*amplitude K + 4*allowance)*amplitude K
def ceiling (K : ℝ) := max (2*amplitude K) (64*amplitude K^2)
def tolerance := 1+4*allowance

theorem allowance_pos : 0 < allowance := by unfold allowance prefixMomentConstant; positivity
theorem amplitude_pos (hk : 0 ≤ K) : 0 < amplitude K := by
  have := allowance_pos
  unfold amplitude
  positivity
theorem tolerance_pos : 0 < tolerance := by have := allowance_pos; unfold tolerance; positivity

def favorable (M K : ℝ) (m : ℕ) : Set (ArrayPair m) :=
  {v | (∀ k, factor m k*(K*√(m:ℝ)) ≤ effect M m v.1 k ∧
              effect M m v.2 k ≤ -(factor m k*(K*√(m:ℝ)))) ∧
        |effect M m v.1 (m+m)+effect M m v.2 (m+m)| ≤ tolerance*√(m:ℝ)}

theorem small_error (hM : 0 < M) (hm : 0 < m) {r : ℝ} (hr : 0 < r) (hr' : 1/2 ≤ r)
    {x : Fin m → ℕ} (hx : x ∈ calm (div_pos hM hr) m m allowance) (k : ℕ) :
    |effect M m x k - drift M m m r k| ≤ factor m k * (2*allowance*√(m:ℝ)) := by
  apply (effect_bound hM hr hm hx k).trans
  rw [div_le_iff₀ hr]
  have := allowance_pos
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hr' (mul_nonneg (factor_nonneg _ _) (by positivity)))

theorem favorable_of_calm (hM : 0 < M) (hm : 0 < m) (hm' : (2:ℝ)*m ≤ M)
    (hk : 0 ≤ K) (hc : ceiling K ≤ √(m:ℝ)) (ht : t = amplitude K / √(m:ℝ))
    (hp : 0 < 1-t) (hn : 0 < 1+t) (v : ArrayPair m)
    (hx : v.1 ∈ calm (div_pos hM hp) m m allowance)
    (hy : v.2 ∈ calm (div_pos hM hn) m m allowance) :
    v ∈ favorable M K m ∧
      t*(effect M m v.1 (m+m)-effect M m v.2 (m+m)) ≤ blockFee K := by
  have ha := amplitude_pos hk
  have hs : 0 < √(m:ℝ) := by positivity
  obtain ⟨hb,hd⟩ := max_le_iff.mp hc
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht2 : t ≤ 1/2 := by rw [ht,div_le_iff₀ hs]; linarith
  have hw : (m:ℝ)*t = amplitude K * √(m:ℝ) := by
    rw [ht]
    field_simp
    rw [sq_sqrt (Nat.cast_nonneg _)]
  have hw' : 64*t^2*m ≤ √(m:ℝ) := by
    rw [ht,div_pow,sq_sqrt (Nat.cast_nonneg _)]
    apply le_trans _ hd
    exact le_of_eq (by field_simp)
  have ex := small_error hM hm hp (by linarith) hx
  have ey := small_error hM hm hn (by linarith) hy
  have bx := ex (m+m)
  have by' := ey (m+m)
  have ef : factor m (m+m) = 1 :=
    min_eq_left ((one_le_div (by positivity)).mpr (by exact_mod_cast Nat.le_add_right m m))
  rw [ef,one_mul] at bx by'
  obtain ⟨_,hsum,ha',hdiff⟩ := drift_bounds hM hm hm' ht0 ht2 (m+m)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k
    obtain ⟨hl,hu,_,_⟩ := drift_bounds hM hm hm' ht0 ht2 k
    rw [hw,amplitude] at hl
    constructor <;> linarith only [hl,hu,abs_le.mp (ex k),abs_le.mp (ey k)]
  · rw [abs_le,tolerance]
    constructor <;> linarith only [hsum,hdiff,hw',hs.le,abs_le.mp bx,abs_le.mp by']
  have he : effect M m v.1 (m+m) - effect M m v.2 (m+m) ≤
      (32*amplitude K + 4*allowance)*√(m:ℝ) := by
    linarith only [hsum,ha',hw,abs_le.mp bx,abs_le.mp by']
  apply (mul_le_mul_of_nonneg_left he ht0).trans_eq
  rw [ht,blockFee]
  field_simp

#print axioms favorable_of_calm
end KiwiLean.R007.Switch.Low.Middle
