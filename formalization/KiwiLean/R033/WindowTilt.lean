import KiwiLean.R033.WindowHistoryStationary

/-! A bounded change of conditioning away from the terminal end. The
density may change with the window. Only fixed prefix updates eventually
need to preserve the new law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

structure WindowTilt (F : FBM.{0} (1/2)) (Q : ℕ → ProbabilityMeasure ReverseHistory)
    (s : ℝ) (l : ℕ → ℝ) (K : ℕ → ℕ) (g : ℕ → ℝ → ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  grow : Tendsto l atTop atBot
  dom : ∃ P, WindowHistories F P s l K g ∧ ∀ i m, ∀ B : Set C(ℝ,ℝ), MeasurableSet B →
    ((Q i).map (reverseAt m) : Measure C(ℝ,ℝ)).real B ≤
      M * ((P i).map (reverseAt m) : Measure C(ℝ,ℝ)).real B
  stationary : ∀ m : ℕ, 0 < m → ∀ᶠ n in atTop,
    prefixUpdateKernel (reverseProposals F s m) (reverseAccept m (Icc (l n) s) (g n)) ∘ₘ
      (Q n : Measure _).map (reverseSplit m) = (Q n : Measure _).map (reverseSplit m)

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s C M : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowTilt.comp (p : WindowTilt F P s l K g M) {k : ℕ → ℕ}
    (mono : StrictMono k) :
    WindowTilt F (P ∘ k) s (l ∘ k) (K ∘ k) (g ∘ k) M := by
  obtain ⟨Q,q,dom⟩ := p.dom
  exact ⟨p.pos,p.grow.comp mono.tendsto_atTop,
    ⟨Q ∘ k,q.comp mono,fun i => dom (k i)⟩,
    fun m hm => mono.tendsto_atTop.eventually (p.stationary m hm)⟩

theorem WindowHistories.tilt (p : WindowHistories F P s l K g) (big : 1 ≤ M) :
    WindowTilt F P s l K g M := by
  refine ⟨one_pos.trans_le big,p.grow,⟨P,p,?_⟩,?_⟩
  · intro i m B _
    exact le_mul_of_one_le_left measureReal_nonneg big
  · intro m _
    filter_upwards [p.grow.eventually_le_atBot (reverseClock s m)] with n hn
    exact p.stationary n hn

theorem WindowTilt.test_prices (mp : 0 < M) {C ε : ℝ} (cp : 0 ≤ C) (bound : WindowHeightBound F C)
    (ep : 0 < ε) :
    ∃ j₀ D : ℝ, 0 ≤ j₀ ∧ 0 < D ∧ ∀ {P : ℕ → ProbabilityMeasure ReverseHistory}
      {s : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}, WindowTilt F P s l K g M →
      ∀ (i m : ℕ) (J : ℝ) (n : ℕ), j₀ ≤ J → l i ≤ reverseClock s m-J-n →
      ((P i).map (reverseAt m) : Measure C(ℝ,ℝ)).real
        (reverseTests (reverseClock s m) s J D (g i) (fun y t => y t) n)ᶜ ≤ ε := by
  obtain ⟨j₀,D,jp,dp,H⟩ := WindowHistories.test_prices cp bound (div_pos ep mp)
  refine ⟨j₀,D,jp,dp,?_⟩
  intro P s l K g p i m J n hj span
  obtain ⟨Q,q,dom⟩ := p.dom
  have closed := reverseTests_closed (reverseClock s m) s J D (g i)
    (fun y : C(ℝ,ℝ) => ⇑y) (fun _ => by fun_prop) n
  exact (dom i m _ closed.measurableSet.compl).trans
    ((le_div_iff₀' mp).mp (H q i m J n hj span))

#print axioms WindowTilt.test_prices
end KiwiLean.R033
