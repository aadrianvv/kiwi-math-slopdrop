import KiwiLean.R404.LandedFromGates
import KiwiLean.R404.Dec23CenteredFourBox

/-! The centred gate may be priced at its own scale, with no comparison
to an ordered word at a different radius. Remove the two uncoloured
ends of a critical alternating word and use its four coloured paths in
the origin four-arm bound. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm

private theorem to_walk {x y : Site} (w : latticeWalkGraph.Walk x y) :
    Walk {z : Site | z ∈ w.support} x y := by
  induction w with
  | nil => exact .refl (by simp)
  | @cons a b c e w ih =>
    have step : Walk {z : Site | z ∈ (SimpleGraph.Walk.cons e w).support} a b :=
      (Walk.refl (by simp)).tail e (by simp [w.start_mem_support])
    exact step.trans (ih.mono (fun _ hz => List.mem_cons_of_mem _ hz))

theorem alternating_in_box (s : ℕ) :
    relaxedEvent alternatingFour 0 s ⊆ {ω | Pivotal.FourBox ω 0 (s-1)} := by
  rintro ω ⟨W⟩
  let slot : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim ![0,2] ![1,3]
  have inj : Function.Injective slot := by
    intro i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;> decide
  let idx := fun i => W.rot.symm (slot i)
  refine ⟨⟨fun i => {z | z ∈ (W.path (idx i)).support},fun i => W.x (idx i),fun i => W.y (idx i),
    ?_,?_,?_,?_,fun i => to_walk _⟩⟩
  · intro i j ne
    exact W.disjoint (fun h => ne (inj (W.rot.symm.injective h)))
  · intro i z hz
    obtain ⟨_,lt,col⟩ := W.colored (idx i) z hz
    rw [show W.rot (idx i) = slot i from W.rot.apply_symm_apply _] at col
    refine ⟨?_,?_⟩
    · rcases i with i|i <;> fin_cases i <;> exact col
    · change latticeDist 0 z ≤ s-1
      rw [latticeDist, sub_zero]
      omega
  · intro i
    change latticeDist 0 (W.x (idx i)) ≤ 1
    rw [latticeDist,sub_zero,(W.first _).2.2]
  · intro i
    rw [latticeDist,sub_zero]
    have := (W.last (idx i)).2.2
    omega

/-- Only one shape, one centre and one scale occur in this remaining
lower bound. The square guard stops at the outer tips of the gates. -/
def GateLower (ε : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ r : ℕ in atTop, ∀ p : Icc (0:ℝ) 1, 0 < (p:ℝ) → (p:ℝ) < 1/2 →
    NoEarlier ε p (4*r+1) → a ≤ (siteLaw p).real (cross r (4*r) (4*r)) * (r:ℝ)^(5/4:ℝ)

theorem centered_of_gate {ε E K : ℝ} (Ep : 0 < E) (Kp : 0 < K) (win : Clock.Window E K)
    (low : GateLower ε) : CenteredComparison ε := by
  obtain ⟨a,ap,law⟩ := low
  obtain ⟨R,ready⟩ := eventually_atTop.mp law
  refine ⟨a/K,div_pos ap Kp,?_⟩
  filter_upwards [eventually_ge_atTop (8*R+8)] with s big p pp pc guard
  let r := s/8
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by dsimp [r]; omega)
  have enough := ready r (by dsimp [r]; omega) p pp pc guard
  have box := win (s-1) (by omega) critical (by simpa using Ep.le)
  have price : weight critical alternatingFour 0 s ≤ K * (r:ℝ)^(-(5/4:ℝ)) := by
    refine ((measureReal_mono (alternating_in_box s)).trans box).trans ?_
    apply mul_le_mul_of_nonneg_left _ Kp.le
    exact Real.rpow_le_rpow_of_nonpos rp (by exact_mod_cast (show r ≤ s-1 by dsimp [r]; omega))
      (by norm_num)
  apply (mul_le_mul_of_nonneg_left price (div_pos ap Kp).le).trans
  rw [← mul_assoc,div_mul_cancel₀ _ Kp.ne',Real.rpow_neg rp.le,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos rp _)).mpr enough

theorem landed_of_gate {ε E K : ℝ} (ep : 0 < ε) (eh : ε < 1/2) (Ep : 0 < E)
    (Kp : 0 < K) (win : Clock.Window E K) (low : GateLower ε) : LandedLowerComparison ε :=
  landed_of_centered ep eh (centered_of_gate Ep Kp win low)

#print axioms alternating_in_box
#print axioms landed_of_gate
end KiwiLean.R404.Triangular.Nolin.Gates
