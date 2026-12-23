import KiwiLean.R404.Dec23PhysicalPolychromatic
import KiwiLean.R398.ArmDomain

/-! No caller-supplied comparison of arbitrary order to alternating
arms is required here. Inputs are the critical physical polychromatic
P4/P6 estimates (Du–Gao–Li–Zhuang, (1.6) and Remark 2.7), and a
near-critical physical annulus comparison below a small fraction of
correlation length (Nolin). They are explicit priors, not imported
kernel proofs of those papers. -/
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.PhysicalArm
open KiwiLean.R404.PolyClip KiwiLean.R398.Arm

def weight (D : ℝ → Set Site) (p : Icc (0:ℝ) 1) (j : ℕ) (u v : ℝ) :=
  (siteLaw p).real (event D j u v)

/-- Exact critical estimates; four arms only with one fixed inner
radius, six arms with the inner radius allowed to vary. -/
structure CriticalPowers (D : ℝ → Set Site) (B C₄ C₆ β : ℝ) : Prop where
  beta_pos : 0 < β
  four : ∀ v, padding B < v → weight D critical 4 (padding B) v*v^(5/4:ℝ) ≤ C₄
  six : ∀ u v : ℝ, 1 ≤ u → u < v →
    weight D critical 6 u v ≤ C₆*(u/v)^(2+β)

/-- Nearcritical comparison is applied to the same *physical*
polychromatic events at both parameters, never to the target box events. -/
structure SmallMeshComparison (D : ℝ → Set Site) (e A : ℝ) : Prop where
  width : 0 < e
  cost : 0 ≤ A
  compare : ∀ j : ℕ, (j=4 ∨ j=6) → ∀ u v : ℝ, 1≤u → u<v →
    ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)| *v^(3/4:ℝ)≤e →
    weight D p j u v ≤ A * weight D critical j u v

private theorem smaller_window {k t e m : ℝ} (hk : 1≤k) (ht : 0≤t)
    (hm:0≤m) (small:m*t^(3/4:ℝ)≤e) : m*(t/k)^(3/4:ℝ)≤e := by
  have kp := zero_lt_one.trans_le hk
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ht kp.le)
    (div_le_self ht hk) (by norm_num)) hm).trans small

theorem four_window {D : ℝ → Set Site} {B C₄ C₆ β e A : ℝ} (disks : DiskMasks D B)
    (crit : CriticalPowers D B C₄ C₆ β) (mesh : SmallMeshComparison D e A) :
    ∃ K≥1, ∀ t : ℕ, 1≤t → ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|Pivotal.FourBox ω 0 t} ≤ K*(t:ℝ)^(-(5/4:ℝ)) := by
  let k := padding B
  have k1 : 1≤k := (by norm_num : (1:ℝ)≤8).trans (padding_ge_eight disks.error_nonneg)
  have kp := zero_lt_one.trans_le k1
  let K := max 1 (max ((A*C₄)*k^(5/4:ℝ)) ((2*k^2)^(5/4:ℝ)))
  refine ⟨K,le_max_left _ _,?_⟩
  intro t ht p near
  have tp : 0<(t:ℝ) := by exact_mod_cast zero_lt_one.trans_le ht
  rw [Real.rpow_neg tp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos tp _)]
  by_cases wide : 2*k^2≤(t:ℝ)
  · have guard := safe_band (s:=1) disks.error_nonneg le_rfl (by simpa using wide)
    have sep : k<(t:ℝ)/k := by simpa only [mul_one] using guard.ordered
    have comp := mesh.compare 4 (Or.inl rfl) k ((t:ℝ)/k) k1 sep p
      (smaller_window k1 tp.le (abs_nonneg _) near)
    have central := crit.four ((t:ℝ)/k) sep
    have bound : weight D p 4 k ((t:ℝ)/k)*((t:ℝ)/k)^(5/4:ℝ) ≤ A*C₄ :=
      (mul_le_mul_of_nonneg_right comp (Real.rpow_nonneg (div_nonneg tp.le kp.le) _)).trans
        ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left central mesh.cost))
    exact (four_cost kp tp bound (four_prob disks p 0 wide)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have prob : (siteLaw p).real {ω|Pivotal.FourBox ω 0 t}≤1 := measureReal_le_one
    exact (mul_le_of_le_one_left (Real.rpow_nonneg tp.le _) prob).trans
      ((Real.rpow_le_rpow tp.le (lt_of_not_ge wide).le (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _)))

theorem six_window {D : ℝ → Set Site} {B C₄ C₆ β e A : ℝ} (disks : DiskMasks D B)
    (crit : CriticalPowers D B C₄ C₆ β) (mesh : SmallMeshComparison D e A) :
    ∃ K≥0, ∀ (z : Site) (s t : ℕ), 0<s → s<t → ∀ p : Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤e →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t} ≤ K*((s:ℝ)/(t:ℝ))^(2+β) := by
  let k := padding B
  have k1 : 1≤k := (by norm_num : (1:ℝ)≤8).trans (padding_ge_eight disks.error_nonneg)
  have kp := zero_lt_one.trans_le k1
  have ex : 0≤2+β := by linarith only [crit.beta_pos]
  refine ⟨max 1 (A*C₆)*(2*k^2)^(2+β),by positivity,?_⟩
  intro z s t sp st p near
  have sp' : 0<(s:ℝ) := by exact_mod_cast sp
  have tp : 0<(t:ℝ) := by exact_mod_cast sp.trans st
  apply six_cost k1 ex sp' tp measureReal_le_one
  intro wide
  have guard := safe_band disks.error_nonneg (by exact_mod_cast sp : (1:ℝ)≤s) wide
  have comp := mesh.compare 6 (Or.inr rfl) (k*(s:ℝ)) ((t:ℝ)/k) guard.enter guard.ordered p
    (smaller_window k1 tp.le (abs_nonneg _) near)
  have c := crit.six _ _ guard.enter guard.ordered
  exact (six_prob disks p z sp wide).trans (comp.trans
    ((mul_le_mul_of_nonneg_left c mesh.cost).trans_eq (mul_assoc _ _ _).symm))

private theorem choose_fraction {e Λ : ℝ} (ep : 0<e) (Λn : 0≤Λ) :
    ∃ d : ℝ, 0<d ∧ d≤1 ∧ Λ*d^(3/4:ℝ)≤e := by
  have lp : 0<Λ+1 := by linarith
  have yp : 0<e/(Λ+1) := div_pos ep lp
  let d := min 1 ((e/(Λ+1))^(4/3:ℝ))
  have p := Real.rpow_pos_of_pos yp (4/3:ℝ)
  have dp : 0<d := lt_min zero_lt_one p
  refine ⟨d,dp,min_le_left _ _,?_⟩
  have bound : d^(3/4:ℝ) ≤ e/(Λ+1) := by
    calc _ ≤ ((e/(Λ+1))^(4/3:ℝ))^(3/4:ℝ) :=
             Real.rpow_le_rpow dp.le (min_le_right _ _) (by norm_num)
         _ = _ := by rw [← Real.rpow_mul yp.le]; norm_num
  have f : (Λ+1)*(e/(Λ+1))=e := by field_simp
  exact (mul_le_mul_of_nonneg_left bound Λn).trans ((mul_le_mul_of_nonneg_right
    (by linarith : Λ≤Λ+1) yp.le).trans_eq f)

theorem local_six {D : ℝ → Set Site} {B C₄ C₆ β e A : ℝ} (disks : DiskMasks D B)
    (crit : CriticalPowers D B C₄ C₆ β) (mesh : SmallMeshComparison D e A) :
    ∀ Λ : ℝ, 0≤Λ → ∃ d C β' : ℝ, 0<d ∧ d≤1 ∧ 0≤C ∧ 0<β' ∧ ∀ᶠ R : ℝ in atTop,
      ∀ p : Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
      ∀ (z : Site) (s t : ℕ), 0<s → s<t → (t:ℝ)≤d*R →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤C*((s:ℝ)/(t:ℝ))^(2+β') := by
  obtain ⟨C,c0,S⟩ := six_window disks crit mesh
  intro Λ Λ0
  obtain ⟨d,dp,d1,de⟩ := choose_fraction mesh.width Λ0
  refine ⟨d,C,β,dp,d1,c0,crit.beta_pos,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  intro p near z s t sp st ht
  apply S z s t sp st p
  have re := Real.rpow_pos_of_pos rp (3/4:ℝ)
  calc |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)
      ≤ (Λ*R^(-(3/4:ℝ)))*(d*R)^(3/4:ℝ) := mul_le_mul near
         (Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num))
         (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ = Λ*d^(3/4:ℝ) := by
      rw [Real.rpow_neg rp.le,Real.mul_rpow dp.le rp.le]; field_simp
    _ ≤ e := de

#print axioms four_window
#print axioms six_window
#print axioms local_six
end KiwiLean.R404.Triangular.PhysicalArm
