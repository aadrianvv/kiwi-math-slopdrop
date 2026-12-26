import KiwiLean.R033.SecondDriftMesh

/-! Charge a marked configuration against the two retained tests.
The discarded signs receive their deterministic, possibly very
large, continuous upper barriers before the comparison. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss

def secondGrades (n : ℕ) (μ p D : ℝ) (c : KacTag (terminalCut n) → Option ℕ)
    (i : Fin 4) (t : ℝ) :=
  secondBase n μ p D i t +
    sharpAdded (selectedLevels c) (levelUpper (escapeLevel (terminalCut n) p) c)
      (tagCenter (terminalCut n)) i t

theorem secondGrades_cont (n : ℕ) (μ p D : ℝ) (c : KacTag (terminalCut n) → Option ℕ)
    (i : Fin 4) : Continuous (secondGrades n μ p D c i) :=
  gradeWall_cont (secondBase_cont n μ p D i) (escapeLevel (terminalCut n) p) c i

theorem secondGrades_nonneg {μ D : ℝ} (mp : 0 ≤ μ) (dp : 0 ≤ D) (n : ℕ) (p : ℝ)
    (c : KacTag (terminalCut n) → Option ℕ) (i : Fin 4) (t : ℝ) (ht : t ∈ escapeWindow (terminalCut n)) :
    0 ≤ secondGrades n μ p D c i t :=
  gradeWall_nonneg (fun t _ => secondBase_nonneg mp dp n p i t)
    (escapeLevel_pos (terminalCut n) p) c i t ht

theorem second_gaussian_price (L : PathLaw stationary)
    (cap : ∃ b : ℝ, b ≤ 1/4 ∧ HasRate L.samples L.μ b)
    (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {n : ℕ}, 2 ≤ terminalCut n →
      ∀ {μ : ℝ}, 0 ≤ μ → ∀ {p D : ℝ}, 0 ≤ D →
      let h := terminalCut n
      let v := escapeLevel h p
      let V := Measure.pi fun _ : Fin 3 => W
      (∀ i : Fin 4, ∀ t ∈ escapeWindow h,
        sharpAdded univ (fun j => 3*v j) (tagCenter h) i t ≤ escapeCoat h p D t) →
      ∀ c : KacTag h → Option ℕ,
      V.real (escapeWall F h (secondGrades n μ p D c)) ≤
        (∏ i ∈ selectedLevels c, K*(1+levelUpper v c i)^(13/8:ℝ)) *
          V.real (secondPowerEvent F h p (secondCost μ*D)) := by
  obtain ⟨K,kp,price⟩ := four_price_of_rate_cap L cap
  refine ⟨K,kp,?_⟩
  intro n wh μ mp p D dp h v V mesh c
  have vp (i) : 0 < v i := escapeLevel_pos ..
  have cost : 0 ≤ ∏ i ∈ selectedLevels c, K*(1+levelUpper v c i)^(13/8:ℝ) :=
    Finset.prod_nonneg (fun j _ => mul_nonneg kp.le
      (rpow_nonneg (add_nonneg zero_le_one (level_upper_pos v vp c j)) _))
  apply le_trans _ (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=V)
    (secondBase_subset F mp wh mesh)) cost)
  let e := fun (i : ℕ) (z : DyadicWorld F) => (z i).1
  have I : iIndepFun e W :=
    ind.comp (fun i (x : SignBlock F (2^i)) => x.1) (fun _ => measurable_fst)
  obtain ⟨Q,wall⟩ := actual_coupled_four_law F W e I noise h
  let S := fun _ : Fin 4 => escapeWindow h
  have ne (i : Fin 4) : (S i).Nonempty := escapeWindow_nonempty h
  unfold V escapeWall
  rw [(wall S _ ne (secondGrades_cont n μ p D c)).2,(wall S _ ne (secondBase_cont n μ p D)).2]
  apply price (by norm_num : (0:ℝ)<2)
    (by exact_mod_cast (show 2*2 ≤ h+2 by omega) : 2*2 ≤ (h:ℝ)+2)
    (fun _ => Q) S ne (fun _ => escapeWindow_band h) (selectedLevels c)
    (levelUpper v c) (tagCenter h) tagFlip (level_upper_pos v vp c) _
    (secondBase n μ p D) (secondBase_cont n μ p D)
    (fun i t _ => secondBase_nonneg mp dp n p i t)
  intro j i hi t ht
  rw [tag_terminal j i hi]
  exact ht.2

#print axioms second_gaussian_price
end KiwiLean.R033
