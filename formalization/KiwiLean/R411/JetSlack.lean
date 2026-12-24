import KiwiLean.R411.SmoothRamp

/-! # Removing a local excess of slope

The signed jet plus the maximal linear slope is nondecreasing. Remove
its entire increase on [p,q], keeping both Lipschitz inequalities and
all earlier values unchanged.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

variable {V A H : ℝ → ℝ} {p q s σ L x y : ℝ}

def excess (H : ℝ → ℝ) (s σ t : ℝ) := σ*t+s*H t

def Cap (H : ℝ → ℝ) (σ L : ℝ) :=
  ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |H x-H y| ≤ σ*|x-y|

theorem Cap.mono (h : Cap H σ L) (hs : |s| = 1) :
    MonotoneOn (excess H s σ) (Icc 0 L) := by
  intro x hx y hy hxy
  have hh := h y hy x hx
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
  have ht := neg_le_abs (s*(H y-H x))
  rw [abs_mul,hs,one_mul] at ht
  unfold excess
  linarith

theorem cap_of_mono (hs : |s| = 1) (hm : MonotoneOn (excess H s σ) (Icc 0 L))
    (hm' : MonotoneOn (excess H (-s) σ) (Icc 0 L)) : Cap H σ L := by
  have he (x : ℝ) (hx : x ∈ Icc 0 L) (y : ℝ) (hy : y ∈ Icc 0 L) (hxy : x ≤ y) :
      |H y-H x| ≤ σ*|y-x| := by
    have hh := hm hx hy hxy
    have hh' := hm' hx hy hxy
    unfold excess at hh hh'
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),←one_mul |H y-H x|,←hs,←abs_mul,abs_le]
    constructor <;> linarith only [hh,hh']
  intro x hx y hy
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact he x hx y hy h
  · exact he y hy x hx h

def segment (p q t : ℝ) := max p (min t q)

theorem clip_increase (hm : MonotoneOn A (Icc 0 L)) (hp : 0 ≤ p) (hq : q ≤ L) (hpq : p ≤ q)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (hxy : x ≤ y) :
    0 ≤ A (segment p q y) - A (segment p q x) ∧
    A (segment p q y) - A (segment p q x) ≤ A y-A x := by
  have h₁ : p ∈ Icc 0 L := ⟨hp,hpq.trans hq⟩
  have h₂ : q ∈ Icc 0 L := ⟨hp.trans hpq,hq⟩
  have h₃ (t : ℝ) : segment p q t ∈ Icc 0 L :=
    ⟨hp.trans (le_max_left _ _),max_le h₁.2 ((min_le_right _ _).trans hq)⟩
  constructor
  · exact sub_nonneg.mpr (hm (h₃ _) (h₃ _) (max_le_max le_rfl (min_le_min hxy le_rfl)))
  by_cases h : y ≤ p
  · rw [segment,segment,max_eq_left ((min_le_left _ _).trans h),
      max_eq_left ((min_le_left _ _).trans (hxy.trans h)),sub_self]
    exact sub_nonneg.mpr (hm hx hy hxy)
  by_cases h' : q ≤ x
  · rw [segment,segment,min_eq_right (h'.trans hxy),min_eq_right h',sub_self]
    exact sub_nonneg.mpr (hm hx hy hxy)
  exact sub_le_sub (hm (h₃ _) hy (max_le (le_of_not_ge h) (min_le_left _ _)))
    (hm hx (h₃ _) (le_max_of_le_right (le_min le_rfl (le_of_not_ge h'))))

theorem remove_slack (hc : Continuous H) (h : Cap H σ L) (hs : |s| = 1)
    (hp : 0 ≤ p) (hq : q ≤ L) (hpq : p ≤ q)
    (hgap : excess H s σ p < excess H s σ q) :
    ∃ (V : ℝ → ℝ) (δ : ℝ), Transition V p q ∧ 0 < δ ∧
      Cap (fun t => H t-s*δ*V t) σ L := by
  let A := excess H s σ
  let δ := A q-A p
  let V (t : ℝ) := (A (segment p q t)-A p)/δ
  have hd : 0 < δ := sub_pos.mpr hgap
  have hm : MonotoneOn A (Icc 0 L) := h.mono hs
  have hh := h.mono (show |-s| = 1 by rwa [abs_neg])
  have he (t : ℝ) : δ*V t = A (segment p q t)-A p := mul_div_cancel₀ _ hd.ne'
  have hu (t : ℝ) : s*(s*δ*V t) = A (segment p q t)-A p := by
    rw [←he,←mul_assoc,←mul_assoc,←sq,←sq_abs,hs,one_pow,one_mul]
  refine ⟨V,δ,⟨?_,?_,?_,?_⟩,hd,?_⟩
  · unfold V A excess segment
    fun_prop
  · intro t
    have ht : segment p q t ∈ Icc p q := ⟨le_max_left _ _,max_le hpq (min_le_right _ _)⟩
    have ht' : segment p q t ∈ Icc 0 L := ⟨hp.trans ht.1,ht.2.trans hq⟩
    exact ⟨div_nonneg (sub_nonneg.mpr (hm ⟨hp,hpq.trans hq⟩ ht' ht.1)) hd.le,
      (div_le_one hd).mpr (sub_le_sub (hm ht' ⟨hp.trans hpq,hq⟩ ht.2) le_rfl)⟩
  · intro t ht
    simp [V,segment,max_eq_left ((min_le_left t q).trans ht)]
  · intro t ht
    unfold V δ
    rw [segment,min_eq_right ht,max_eq_right hpq,div_self hd.ne']
  · apply cap_of_mono hs
    · intro x hx y hy hxy
      have h₁ := (clip_increase hm hp hq hpq hx hy hxy).2
      unfold A excess at h₁ hu
      unfold excess
      linarith only [hu x,hu y,h₁]
    · intro x hx y hy hxy
      have h₁ := (clip_increase hm hp hq hpq hx hy hxy).1
      have h₂ := hh hx hy hxy
      unfold excess at h₂ ⊢
      linarith only [hu x,hu y,h₁,h₂]

#print axioms remove_slack
end KiwiLean.R411.Collar
