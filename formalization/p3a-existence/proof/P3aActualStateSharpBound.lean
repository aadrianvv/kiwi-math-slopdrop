import MahlerStateEventuallyNonzero
import MahlerStateSharpBound
import MahlerRadialStateIdentity

namespace KiwiLean.P3a
open PowerSeries Polynomial Filter
open scoped BigOperators Classical

/-- The state-dependent analytic bound uses the actual eventual count and
holds at every unit-circle point fixed by a Mahler dilation. -/
theorem normalized_mahler_state_sharp_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N c : ℕ) (hc : 0 < c) (hcount : ∀ n ≥ N, repCount w A n = c)
    {β : ℕ} (hβ : 1 < β) (G : ℤ⟦X⟧) (K M P : ℤ[X]) (hP0 : P ≠ 0)
    (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) G)
    (hM : characteristicSeries A = (M:ℤ⟦X⟧)*G) (hP : MahlerReachable β K M P)
    {ζ : ℂ} (hζ1 : ‖ζ‖=1) (hζ : ζ^β = ζ) :
    ‖(K.map (algebraMap ℤ ℂ)).eval ζ /
      (((β : ℂ) * ζ^(β-1))^((P.map (algebraMap ℤ ℂ)).rootMultiplicity ζ))‖ ≤
      (β : ℝ)^((Fintype.card ι : ℝ)⁻¹) := by
  let f := algebraMap ℤ ℂ
  let P' := P.map f
  let m := P'.rootMultiplicity ζ
  have hP' : P' ≠ 0 := by
    intro he
    exact hP0 (Polynomial.map_injective f Int.cast_injective (by simpa [P'] using he))
  obtain ⟨T,htf,hT⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P' hP' ζ
  have ht0 : T.eval ζ ≠ 0 := fun h => hT (Polynomial.dvd_iff_isRoot.mpr h)
  have hβ0 : 0 < β := by omega
  obtain ⟨r,_,hr1,Cdata⟩ := actual_mahler_state_eventually_nonzero w hw A hA N c hc hcount hβ0
    G K M P hP0 hG hM hP
  obtain ⟨r₁,C,_,hr₁1,Hdata⟩ := normalized_mahler_state_radial_bound w hw A hA N c hc hcount hβ0
    G K M P hG hM hP
  have hOrb : Tendsto (fun n => ‖mahlerRadialOrbit β ζ n‖) atTop (nhds (1:ℝ)) := by
    simpa only [hζ1] using (mahlerRadialOrbit_tendsto hβ ζ).norm
  have hg (r : ℝ) (hr : r < 1) : ∀ᶠ n in atTop, r ≤ ‖mahlerRadialOrbit β ζ n‖ :=
    (hOrb.eventually (lt_mem_nhds hr)).mono fun _ h => le_of_lt h
  let F : ℤ⟦X⟧ := (P:ℤ⟦X⟧)*G
  have hBool : ∀ n, coeff n F = 0 ∨ coeff n F = 1 := by
    obtain ⟨k,a,_,hSub⟩ := reachable_state_subsequence hβ0 G K M P hG hP
    rw [←hM] at hSub
    intro n
    change coeff n ((P:ℤ⟦X⟧)*G) = 0 ∨ coeff n ((P:ℤ⟦X⟧)*G) = 1
    rw [hSub]
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split <;> simp
  have hFc (z : ℂ) (hz : ‖z‖<1) : P'.eval (z^β) * evalAbsSeries F z =
      (P'*(K.map f)).eval z * evalAbsSeries F (z^β) := by
    simpa only [P',f,Polynomial.map_mul] using
      boolean_mahler_state_eval (Nat.ne_of_gt hβ0) F G P K rfl hG hBool z hz
  change ‖(K.map f).eval ζ / ((↑β * ζ^(β-1))^m)‖ ≤ _
  apply factored_state_mahler_bound hβ Fintype.card_pos hζ1 hζ (evalAbsSeries F)
    P' T (K.map f) htf ht0 hFc C
  · exact (hg r hr1).mono fun n hn => Cdata _ hn (mahlerRadialOrbit_gap hβ hζ1 n).1
  · exact (hg r₁ hr₁1).mono fun n hn => Hdata _ hn (mahlerRadialOrbit_gap hβ hζ1 n).1

#print axioms normalized_mahler_state_sharp_bound
end KiwiLean.P3a
