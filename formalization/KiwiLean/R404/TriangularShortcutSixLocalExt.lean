import KiwiLean.R404.TriangularShortcutSixWindow

/-! R404: extend a six-arm bound from a fixed positive near-critical
scale fraction to the unit window. Exact truncation preserves all six
disjoint witnessed paths. When the inner radius is already beyond the
comparison window, the probability-one bound supplies the same power. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

theorem AnnularShortcutSixArms.of_outer_le {ω : Config} {c : Site} {r t u : ℕ}
    (h : AnnularShortcutSixArms ω c r t) (hru : r ≤ u) (hut : u ≤ t) :
    AnnularShortcutSixArms ω c r u := by
  rcases hut.lt_or_eq with hut | rfl
  · obtain ⟨A⟩ := h
    classical
    have H (i : Fin 4 ⊕ Fin 2) : ∃ z, latticeDist c z = u ∧
        Walk (A.region i ∩ boxAround c u) (A.source i) z := by
      apply walk_first_hit_radius_prefix (A.walk i)
        (show A.source i ∈ boxAround c u from
          (show latticeDist c (A.source i) ≤ r from A.starts i).trans hru)
      intro hin
      have hIn : latticeDist c (A.target i) ≤ u := hin
      exact (not_le_of_gt hut) ((A.ends i).symm.trans_le hIn)
    choose v hv hWalk using H
    exact ⟨⟨fun i => A.region i ∩ boxAround c u, A.source, v,
      fun i j hij => (A.disjoint hij).mono inter_subset_left inter_subset_left,
      fun i x hx => ⟨(A.colored i hx.1).1, hx.2⟩, A.starts, hv, hWalk⟩⟩
  · exact h

theorem MultipointShortcutSixPower.of_local_window {ι σ : Type*}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (localBound : ∀ j, ∃ d C β : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 ≤ C ∧ 0 < β ∧
      ∀ᶠ R : ℝ in atTop, ∀ (c : Site) (r t : ℕ), 0 < r → r < t → (t : ℝ) ≤ d*R →
        (siteLaw ((f j).p R)).real {ω | AnnularShortcutSixArms ω c r t} ≤
          C * (((r : ℝ)/(t : ℝ)))^(2+β)) :
    MultipointShortcutSixPower f := by
  intro j
  obtain ⟨d,C,β,hd,hd₁,hC,hβ,hsix⟩ := localBound j
  let A := max C 1
  let D := 2/d
  let p := 2+β
  have hD : 1 ≤ D := (le_div_iff₀ hd).mpr (by linarith)
  have hp : 0 ≤ p := by dsimp [p]; linarith only [hβ]
  have hDP : 1 ≤ D^p := Real.one_le_rpow hD hp
  have hA : 1 ≤ A := le_max_right _ _
  refine ⟨A*D^p,β,by positivity,hβ,?_⟩
  filter_upwards [hsix, eventually_ge_atTop (2/d)] with R hR hRd c r t hr hrt ht
  have hR₀ : 0 < R := (div_pos (by norm_num) hd).trans_le hRd
  have hLarge : 2 ≤ d*R := by have H := (div_le_iff₀ hd).mp hRd; linarith only [H]
  let u := ⌊d*R⌋₊
  have hu : (u : ℝ) ≤ d*R := Nat.floor_le (by positivity)
  have hu₁ : d*R < (u : ℝ)+1 := Nat.lt_floor_add_one _
  have hu₂ : d*R/2 ≤ (u : ℝ) := by linarith only [hu₁,hLarge]
  have ht₀ : 0 < (t : ℝ) := by exact_mod_cast (hr.trans hrt)
  have hu₀ : 0 < (u : ℝ) := by linarith only [hu₂,hLarge]
  let μ := siteLaw ((f j).p R)
  let ev (t : ℕ) := {ω | AnnularShortcutSixArms ω c r t}
  have hCore : (t : ℝ) ≤ D*(u : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ D from zero_le_one.trans hD)
    have hEq : D*(d*R/2) = R := by dsimp [D]; field_simp [hd.ne']
    rw [hEq] at H
    exact ht.trans H
  have htR : 0 ≤ (r : ℝ)/(t : ℝ) := by positivity
  change μ.real (ev t) ≤ A*D^p * ((r : ℝ)/(t : ℝ))^p
  by_cases htu : t ≤ u
  · have H : C ≤ A*D^p :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (zero_le_one.trans hA) hDP)
    exact (hR c r t hr hrt ((by exact_mod_cast htu : (t : ℝ) ≤ u).trans hu)).trans
      (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg htR _))
  · have huT : u ≤ t := (lt_of_not_ge htu).le
    by_cases hru : r < u
    · have hEvent : ev t ⊆ ev u := fun _ h => AnnularShortcutSixArms.of_outer_le h hru.le huT
      have hRatio : (r : ℝ)/(u : ℝ) ≤ D*((r : ℝ)/(t : ℝ)) := by
        apply (div_le_iff₀ hu₀).mpr
        have hRpos : 0 ≤ (r : ℝ)/(t : ℝ) := by positivity
        have H := mul_le_mul_of_nonneg_right hCore hRpos
        rw [mul_comm (t : ℝ), div_mul_cancel₀ _ ht₀.ne'] at H
        convert H using 1
        ring
      have hRatio' := Real.rpow_le_rpow (by positivity) hRatio hp
      calc
        _ ≤ μ.real (ev u) := measureReal_mono hEvent
        _ ≤ C*((r : ℝ)/(u : ℝ))^p := hR c r u hr hru hu
        _ ≤ A*(D*((r : ℝ)/(t : ℝ)))^p :=
          mul_le_mul (le_max_left _ _) hRatio' (by positivity) (zero_le_one.trans hA)
        _ = _ := by rw [Real.mul_rpow (zero_le_one.trans hD) htR]; ring
    · have huR : (u : ℝ) ≤ r := by exact_mod_cast (le_of_not_gt hru)
      have hOne : 1 ≤ D*((r : ℝ)/(t : ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ ht₀, one_mul]
        exact hCore.trans (mul_le_mul_of_nonneg_left huR (zero_le_one.trans hD))
      have hOne' := Real.one_le_rpow hOne hp
      calc
        _ ≤ 1 := measureReal_le_one
        _ ≤ A*(D*((r : ℝ)/(t : ℝ)))^p :=
          one_le_mul_of_one_le_of_one_le hA hOne'
        _ = _ := by rw [Real.mul_rpow (zero_le_one.trans hD) htR]; ring

#print axioms AnnularShortcutSixArms.of_outer_le
#print axioms MultipointShortcutSixPower.of_local_window

end KiwiLean.R404.Triangular
