import KiwiLean.P5d.SmoothRelease
import KiwiLean.P5d.SmoothCascade

/-! Composition of the two auxiliary Gaussian perturbations and the
relative Lindeberg price. -/
namespace KiwiLean.P5d.Smooth
open MeasureTheory Real Filter Matrix Finset
noncomputable section

def Affine (p e x y : ℝ) : Prop := x ≤ (1+p)*y+e ∧ y ≤ (1+p)*x+e

theorem Affine.mono {x y p e u v : ℝ} (h : Affine p e x y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : p ≤ u) (hv : e ≤ v) : Affine u v x y :=
  ⟨h.1.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hu) hy) hv),
    h.2.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hu) hx) hv)⟩

private theorem three_steps {a b c d p e : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) (he : 0 ≤ e)
    (hd : 0 ≤ d) (ha : a ≤ (1+p)*b+e) (hb : b ≤ (1+p)*c+e) (hc : c ≤ (1+p)*d+e) :
    a ≤ (1+8*p)*d+8*e := by
  have hh := ha.trans (add_le_add (mul_le_mul_of_nonneg_left
    (hb.trans (add_le_add (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1+p)) le_rfl))
    (by positivity : 0 ≤ 1+p)) le_rfl)
  have h₂ : p^2 ≤ p := by nlinarith only [hp,hq]
  have h₃ : p^3 ≤ p := by nlinarith only [mul_le_mul_of_nonneg_right h₂ hp,h₂]
  have hu : (1+p)^3 ≤ 1+8*p := by linarith only [h₂,h₃,hp]
  have hv : (1+p)^2+(1+p)+1 ≤ 8 := by linarith only [h₂,hq]
  linarith only [hh,mul_le_mul_of_nonneg_right hu hd,mul_le_mul_of_nonneg_right hv he]

def small (k : ℕ) := ((k:ℝ)⁻¹)^5 / 8

def tiny (k : ℕ) := ((2:ℝ)⁻¹)^(6*k) / 8

structure Prepared (k : ℕ) (A c M R : ℝ) : Prop where
  width : 1 ≤ (k:ℝ)^10
  radius : 1 ≤ R
  cubic : cost (A*R) M / (k:ℝ)^10 ≤ small k
  local_bound : (A*R)/(k:ℝ)^10 ≤ c
  second : ((A*R)/(k:ℝ)^10)^2*M ≤ 1/2
  jitter : 2*((k:ℝ)+2)*(4*A*R*(R/(k:ℝ)^10)) ≤ small k
  window : (2*((k:ℝ)+2)+1)*((2:ℝ)^k * exp (-(c*R)) * M) ≤ tiny k
  remainder : 2*((2:ℝ)^k*((2:ℝ)^k * exp (-(c*R)) * M^2)) ≤ tiny k

variable {d k r : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {μ G : ProbabilityMeasure (VectorD d)} {c M R : ℝ}
    {I : Type} [Fintype I] {F : (I → VectorD d) → ℝ} {ε : I → ℝ}

theorem small_le (hk : 0 < k) : small k ≤ 1 := by
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  unfold small
  have h₁ := pow_le_one₀ (by positivity : 0 ≤ (k:ℝ)⁻¹) (inv_le_one_of_one_le₀ hh) (n := 5)
  linarith only [h₁]

theorem Prepared.release (hp : Prepared k (size S⁻¹) c M R) (hk : 0 < k)
    (hS : S.PosDef) (hG : Budget (stepLaw S) c M) (h : Test ((2:ℝ)^k) F)
    (J : Finset I) (hJ : J.card ≤ k+2) (hj : ∀ i ∉ J, ε i = 0)
    (hh : ∀ i, |ε i| ≤ 1) (μ : ProbabilityMeasure (VectorD d)) (r : ℕ) :
    Affine (small k) (tiny k) (localTrial μ (stepLaw S) k r ε F)
      (smoothSum μ (stepLaw S) r ((k:ℝ)^10) (observe (stepLaw S) ((k:ℝ)^10) ε F)) := by
  let G := stepLaw S
  let w := (k:ℝ)^10
  let D := R/w
  let g := observe G w ε F
  let a := 4*size S⁻¹*R*D
  let b := (2:ℝ)^k * exp (-(c*R)) * M
  have hR := zero_le_one.trans hp.radius
  have hA := zero_le_one.trans (size_one S⁻¹)
  have hM : 0 ≤ M := le_trans (integral_nonneg (fun _ ↦ by unfold weight; positivity)) hG.cost
  have hD : 0 ≤ D := by unfold D w; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hcard : (J.card:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast hJ
  have haj : 2*J.card*a ≤ small k :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ) ≤ 2))
      ha).trans hp.jitter
  have hh' : 2*size S⁻¹*R*D ≤ 1 := by
    have hu : a ≤ 2*((k:ℝ)+2)*a :=
      le_mul_of_one_le_left ha (by linarith only [Nat.cast_nonneg (α := ℝ) k])
    have hv := hu.trans (hp.jitter.trans (small_le hk))
    unfold a at hv
    linarith only [hv]
  have hj' : (J.card:ℝ)*a ≤ 1/2 := by linarith only [haj,small_le hk]
  have hl := observe_closeness h hS hG hp.width hR (D := D) rfl hh' J hj hh hj'
  have hg : Test ((2:ℝ)^k) g := test_observe h G w ε
  have hf := (hg.blur G w).total r
  have ho := hg.total r
  have hz : localTrial μ G k r ε F = ∫ v, g (∑ j, v j) ∂packet μ r := by
    unfold localTrial g observe w
    rw [show ((k:ℝ)^10)^2=(k:ℝ)^20 by ring]
  have hu : Affine (2*J.card*a) ((2*J.card+1)*b)
      (localTrial μ G k r ε F) (smoothSum μ G r w g) := by
    rw [hz]
    exact ⟨average_bound _ ho hf (fun v ↦ (hl (∑ j, v j)).2),
      average_bound _ hf ho (fun v ↦ (hl (∑ j, v j)).1)⟩
  refine hu.mono ?_ ?_ haj ?_
  · rw [hz]
    exact integral_nonneg ho.nonneg
  · exact integral_nonneg hf.nonneg
  · exact (mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left hcard (by norm_num : (0:ℝ) ≤ 2)) le_rfl) hb).trans hp.window

theorem Prepared.compare (hp : Prepared k (size S⁻¹) c M R) (hk : 0 < k)
    (hS : S.PosDef) (hμ : Budget μ c M) (hG : Budget (stepLaw S) c M)
    (hm : Moments μ S) (hr : r ≤ 2^k) {f : VectorD d → ℝ} (h : Test ((2:ℝ)^k) f) :
    Affine (small k) (tiny k) (smoothSum μ (stepLaw S) r ((k:ℝ)^10) f)
      (smoothSum (stepLaw S) (stepLaw S) r ((k:ℝ)^10) f) := by
  have hr' : (r:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hr
  have hw : 0 < (k:ℝ)^10 := by positivity
  have hu := hp.cubic.trans (small_le hk)
  have hc := (div_le_one hw).mp hu
  have hh := smooth_compare h hS hμ hG hm hp.width hp.radius rfl hp.local_bound hp.second hc r
  let p := cost (size S⁻¹*R) M / (k:ℝ)^10
  let e := (r:ℝ)*((2:ℝ)^k * exp (-(c*R)) * M^2)
  have hl : Affine p ((1+p)*e) (smoothSum μ (stepLaw S) r ((k:ℝ)^10) f)
      (smoothSum (stepLaw S) (stepLaw S) r ((k:ℝ)^10) f) :=
    ⟨hh.1.trans_eq (mul_add _ _ _),hh.2.trans_eq (mul_add _ _ _)⟩
  refine hl.mono (integral_nonneg (fun _ ↦ (h.blur _ _).nonneg _))
    (integral_nonneg (fun _ ↦ (h.blur _ _).nonneg _)) hp.cubic ?_
  have hp' : 1+p ≤ 2 := by unfold p; linarith only [hu]
  exact (mul_le_mul hp' (mul_le_mul_of_nonneg_right hr' (by positivity))
    (by positivity) (by norm_num)).trans hp.remainder

theorem Prepared.local_price (hp : Prepared k (size S⁻¹) c M R) (hk : 0 < k)
    (hS : S.PosDef) (hμ : Budget μ c M) (hG : Budget (stepLaw S) c M) (hm : Moments μ S) :
    LocalPrice μ (stepLaw S) k := by
  intro I _ ε hε hh r hr F hF h₀ h₁
  obtain ⟨J,hJ,hj⟩ := hε
  have ht : Test ((2:ℝ)^k) F := ⟨hF,h₀,h₁⟩
  have hv := test_observe ht (stepLaw S) ((k:ℝ)^10) ε
  have hx := hp.release hk hS hG ht J hJ hj hh μ r
  have hy := hp.release hk hS hG ht J hJ hj hh (stepLaw S) r
  have hz := hp.compare hk hS hμ hG hm hr hv
  have hn (ξ : ProbabilityMeasure (VectorD d)) : 0 ≤ localTrial ξ (stepLaw S) k r ε F :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ h₀ _
  have hs : 0 ≤ small k := by unfold small; positivity
  have he : 0 ≤ tiny k := by unfold tiny; positivity
  have hu := three_steps hs (small_le hk) he (hn (stepLaw S)) hx.1 hz.1 hy.2
  have hl := three_steps hs (small_le hk) he (hn μ) hy.1 hz.2 hx.2
  rw [show 8*small k = ((k:ℝ)⁻¹)^5 by unfold small; ring,
    show 8*tiny k = ((2:ℝ)⁻¹)^(6*k) by unfold tiny; ring] at hu hl
  exact ⟨hu,hl⟩

#print axioms Prepared.local_price
end
end KiwiLean.P5d.Smooth