import KiwiLean.P4b.SlowDefect
import KiwiLean.P4b.RepairTail

/-! The exact comparison principle used in Section 4, kept separate
from its Gaussian proof. A fixed variance budget suffices after a cutoff. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def Transfers (θ : ℝ → ℝ) (l κ C : ℝ) : Prop :=
  ∀ a ∈ band l, ∀ b ∈ band l, ∀ u ∈ Icc (1:ℝ) 2, ∀ ε ∈ Ioo (0:ℝ) (1/2),
    0 ≤ 1-C*ε →
    (∀ t : ℝ, 0 ≤ t → R a t ≤ (1-ε)*R b (u*t)+ε*slow κ t) →
    (1-C*ε)*u*θ b ≤ θ a

def Principle (θ : ℝ → ℝ) : Prop :=
  ∀ l κ : ℝ, 0 < l → 0 < κ → ∃ C : ℝ, 0 < C ∧ Transfers θ l κ C

def charge (C : ℝ) := 1/(4*(1+C))
def dilation (d η L : ℝ) := d*η/(1+L)

variable {θ : ℝ → ℝ} {a b d l κ c C M t L η δ : ℝ}

theorem charge_pos (hC : 0 < C) : 0 < charge C := by unfold charge; positivity

theorem dilation_pos (hd : 0 < d) (he : 0 < η) (hL : 1 ≤ L) :
    0 < dilation d η L := by
  unfold dilation
  have : 0 < L := by linarith
  positivity

theorem dilation_le (hd : d ≤ 1) (he : 0 < η) (hL : 1 ≤ L) :
    dilation d η L ≤ η := by
  unfold dilation
  rw [div_le_iff₀ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right hd he.le, mul_pos he (show 0 < L by linarith)]

theorem charge_bounds (hC : 0 < C) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    charge C * δ ∈ Ioo (0:ℝ) (1/2) ∧ 0 ≤ 1-C*(charge C * δ) ∧
      1+δ/2 ≤ (1-C*(charge C * δ))*(1+δ) := by
  have hc : charge C ≤ 1/4 := by unfold charge; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have he := mul_pos (charge_pos hC) hδ
  have h₀ : C*(charge C*δ) ≤ δ/4 := by
    have hh : C * charge C ≤ 1/4 := by
      unfold charge
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith only [mul_le_mul_of_nonneg_right hh hδ.le]
  refine ⟨⟨he,?_⟩,by linarith,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hc hδ.le]
  linarith only [h₀, mul_le_mul_of_nonneg_left hδ' (mul_pos hC he).le]

theorem repaired_gain (hC : 0 < C) (htr : Transfers θ l κ C)
    (hrep : Repairs l κ c) (ha : a ∈ band l) (hb : b ∈ band l) (hp : 0 ≤ θ b)
    (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hy : ∀ t : ℝ, 0 ≤ t →
      R a t - R b ((1+δ)*t) ≤ charge C * δ * c * lagWeight κ t) :
    (1+δ/2)*θ b ≤ θ a := by
  obtain ⟨he,hz,hg⟩ := charge_bounds hC hδ hδ'
  have hu : 1+δ ∈ Icc (1:ℝ) 2 := ⟨by linarith,by linarith⟩
  refine (mul_le_mul_of_nonneg_right hg hp).trans (htr a ha b hb _ hu _ he hz ?_)
  intro r hr
  have h := mul_le_mul_of_nonneg_left (hrep b hb _ hu r hr) he.1.le
  linarith only [h,hy r hr]

theorem global_loss (hl : 0 < l) (hm : 0 < M) (hs : Shapes l M)
    (ha : a ∈ band l) (hb : b ∈ band l)
    (hδ : 0 < δ) (hδη : δ ≤ η) (he : η ≤ 1)
    (hx : |a-b| ≤ η) (ht : 0 ≤ t) :
    R a t - R b ((1+δ)*t) ≤ 3*M*η*(1+t)*lagWeight l t := by
  have hh := hurst_loss hl hs hb ha ht
  have hu := lag_loss hl hm hs hb hl hb.1 (by linarith [hb.2])
    (show 1 ≤ 1+δ by linarith) (by linarith) ht
  rw [add_sub_cancel_left] at hu
  have h₁ := mul_le_mul_of_nonneg_right hx
    (mul_nonneg (show 0 ≤ M*(1+t) by positivity) (weight_nonneg l t))
  have h₂ := mul_le_mul_of_nonneg_right hδη
    (mul_nonneg (show 0 ≤ M*(1+t) by positivity) (weight_nonneg l t))
  linarith only [h₁,h₂,(le_abs_self _).trans hh,(neg_le_abs _).trans hu]

#print axioms repaired_gain
#print axioms global_loss
end
end KiwiLean.P4b
