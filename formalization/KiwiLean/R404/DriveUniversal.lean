import KiwiLean.R404.DriveDomainMean

/-! Pass from sequential convergence of test means to a uniform
large-radius law. Interleaving retains the bound on starting radii. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem radius_uniform {X : Type} (r v : X → ℝ) (R : ℝ)
    (limit : ∀ x : ℕ → X, (∀ n, R ≤ r (x n)) → Tendsto (fun n => r (x n)) atTop atTop →
      ∃ L, Tendsto (fun n => v (x n)) atTop (𝓝 L)) :
    ∃ L : ℝ, ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ x : X, B ≤ r x → dist (v x) L < e := by
  by_cases all : ∀ n : ℕ, ∃ x : X, max R (2*(n:ℝ)+1) ≤ r x
  · choose x size using all
    have high : Tendsto (fun n => r (x n)) atTop atTop :=
      tendsto_atTop_mono (fun n => le_trans (show (n:ℝ) ≤ 2*(n:ℝ)+1 by
        linarith [Nat.cast_nonneg (α:=ℝ) n]) (max_le_iff.mp (size n)).2) tendsto_natCast_atTop_atTop
    obtain ⟨L,hL⟩ := limit x (fun n => (max_le_iff.mp (size n)).1) high
    refine ⟨L,?_⟩
    intro e ep
    by_contra! no
    choose y big fail using fun n : ℕ => no (max R (2*(n:ℝ)+1))
    let z := fun n : ℕ => if n % 2 = 0 then x (n/2) else y (n/2)
    have low (n : ℕ) : max R (n:ℝ) ≤ r (z n) := by
      have le : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
      refine le_trans (max_le_max_left _ le) ?_
      unfold z
      split
      · exact size _
      · exact big _
    obtain ⟨A,hA⟩ := limit z (fun n => (max_le_iff.mp (low n)).1)
      (tendsto_atTop_mono (fun n => (max_le_iff.mp (low n)).2) tendsto_natCast_atTop_atTop)
    have along (a : ℕ) : Tendsto (fun n : ℕ => 2*n+a) atTop atTop :=
      tendsto_atTop_mono (fun n => by change n ≤ 2*n+a; omega) tendsto_id
    have left : Tendsto (fun n => v (x n)) atTop (𝓝 A) := by
      apply (hA.comp (along 0)).congr
      exact fun n => by
        change v (z (2*n+0)) = _
        rw [add_zero,show z (2*n) = x n by unfold z;rw [ite_eq_left (by omega),show 2*n/2=n by omega]]
    have right : Tendsto (fun n => v (y n)) atTop (𝓝 A) := by
      apply (hA.comp (along 1)).congr
      exact fun n => by
        change v (z (2*n+1)) = _
        rw [show z (2*n+1) = y n by unfold z;rw [ite_eq_right (by omega),show (2*n+1)/2=n by omega]]
    rw [tendsto_nhds_unique left hL] at right
    obtain ⟨n,small⟩ := (Metric.tendsto_nhds.mp right e ep).exists
    exact (fail n).not_gt small
  push Not at all
  obtain ⟨n,hn⟩ := all
  exact ⟨0,fun _ _ => ⟨_,fun x hx => ((hn x).not_ge hx).elim⟩⟩

#print axioms radius_uniform

end
end KiwiLean.R404.Triangular.Drive
