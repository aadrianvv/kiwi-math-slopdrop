import KiwiLean.S0009.PairSpacing
import KiwiLean.S0009.SiteSquare
import KiwiLean.S0009.Retention

/-! A reusable lower estimate for peak events carrying extra
constraints, such as a restriction on the terminal position. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
structure Sites (V : Tilt) (x : ℝ) (N : ℕ) (g : ℕ → ℤ) : Prop where
  high : 24 ≤ x
  fine : V.speed*x ≤ 1/8
  card : (N:ℝ) ≤ x^2
  spaced : ∀ i j : ℕ, i < j → j < N →
    g j ≠ g i ∧ 12*↑(j-i:ℕ) ≤ x*V.dist (g j-g i) ∧ V.dist (g j-g i) ≤ x/48

namespace Sites
variable {V : Tilt} {x : ℝ} {N : ℕ} {g : ℕ → ℤ} (S : Sites V x N g)
include S

lemma upper_pair {μ : Measure Word} [IsFiniteMeasure μ]
    (single : ∀ a, μ.real {w | x ≤ V.height w a} ≤ exp (1-x))
    (both : ∀ a z, z ≠ a → μ.real (V.joint a z x x) ≤
      exp ((1-(x+x))/(1+V.corr (z-a))) / V.corr (z-a))
    {A : ℕ → Set Word} (mark : ∀ i < N, A i ⊆ {w | x ≤ V.height w (g i)})
    (i j : ℕ) (l : i ≤ j) (q : j < N) : μ.real (A i ∩ A j) ≤
        exp (1-x)*(exp (-1)^(j-i)+exp (-(x/8))) := by
  rcases l.eq_or_lt with rfl|u
  · rw [inter_self,Nat.sub_self,pow_zero]
    apply ((measureReal_mono (mark i q)).trans (single _)).trans
    exact le_mul_of_one_le_right (exp_pos _).le (le_add_of_nonneg_right (exp_pos _).le)
  obtain ⟨e,f,r⟩ := S.spaced i j u q
  have B : A i ∩ A j ⊆ V.joint (g i) (g j) x x :=
    fun _ hw => ⟨mark i (u.trans q) hw.1,mark j q hw.2⟩
  have p : V.speed ≤ 1/2 := by nlinarith [S.high,S.fine,V.speed_pos]
  exact ((measureReal_mono B).trans (both _ _ e)).trans (V.pair_loss S.high p f r)

theorem killed {A : ℕ → Set Word} {U : Set Word} {c : ℝ}
    (sub : ∀ i < N, A i ⊆ U) (cp : 0 < c)
    (low : ∀ i < N, c*exp (1-x) ≤ V.experiment.real (A i))
    (mark : ∀ i < N, A i ⊆ {w | x ≤ V.height w (g i)}) :
    c^2/516*(N*exp (1-x)) ≤ V.experiment.real U := by
  have xp : 0 < x := by linarith [S.high]
  apply site_lower xp.le S.card sub cp low
  apply S.upper_pair _ _ mark
  · intro a
    apply (V.reach_killed.marginal (fun z => (V.corr_pos z).le) a xp).trans
    exact mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ V.rp.le V.ru.le)
  intro a z e
  apply (V.killed_joint e (add_pos xp xp)).trans
  exact le_div_self (exp_pos _).le (V.corr_pos _) (pow_le_one₀ V.rp.le V.ru.le)

theorem drifted (h : ℕ) (good : ∀ i < N,
    0 < g i ∧ g i < h ∧ V.corr (h-g i)^2*x ≤ 1/8) :
    (exp (-2))^2/516*(N*exp (1-x)) ≤ (V.through h).real (V.Peak x) := by
  let A (i : ℕ) := {w | x ≤ V.height w (g i)}
  have xp : 0 < x := by linarith [S.high]
  have sub (i : ℕ) (_ : i < N) : A i ⊆ V.Peak x := fun _ hw => ⟨g i,hw⟩
  apply site_lower xp.le S.card sub (exp_pos (-2))
  · intro i hi
    obtain ⟨p,q,b⟩ := good i hi
    rw [←exp_add,show -2+(1-x) = -x-1 by ring]
    have D : (↑(g i).toNat:ℤ) = g i := by omega
    have T := V.drift_high (a := (g i).toNat) (h := h) (by omega) (by omega)
      (by linarith [S.high] : 1 ≤ x) S.fine (by rwa [D])
    rw [D] at T
    exact T
  apply S.upper_pair _ (fun _ _ e => V.drift_joint h e (add_pos xp xp)) (fun _ _ => Subset.rfl)
  intro a
  have R : V.Reaches (V.through h) (fun _ => 1) := V.reach_drift (pass_stop _)
  simpa only [one_mul] using R.marginal (fun _ => zero_le_one) a xp

end Sites
end Tilt
end KiwiLean.S0009
