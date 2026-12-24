import KiwiLean.R412.GaugeExtension
import KiwiLean.R412.ForestLabels

/-!
# R412: real feasibility for the actual rational base matrix

Start from the host interpolation, not a feasibility premise.
The extension agrees with all the prescribed outside coordinates
and supplies the same geometric path witness used by the search.
This block has no directional or local lifting constraints.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold Pack

variable {X J I Y E : Type*} {G : SimpleGraph X} {N m L : ℕ}

theorem forest_uniform [Fintype X] [Fintype I] [Nonempty I] [Fintype J] (o : J → X)
    (T : I → SimpleGraph X) (R : ℕ) :
    Uniform (Routing.treeLabels G o T R) (Fintype.card I) :=
  ⟨Fintype.card_pos,fun _ _ => rfl⟩

namespace Interpolation

variable [MetricSpace Y] (F : Interpolation G Y)
  {s : ℕ → ℚ} {K : ℚ} {b : ℝ} {z : I → X} {A : Family I X}

theorem core_box (hs : ∀ h ≤ N, 1 ≤ (s h:ℝ)) (p : CoreIndex X N) :
    |F.coreValues (fun j => (s j:ℝ)) p| ≤ 2 := by
  suffices hh : F.coreValues (fun j => (s j:ℝ)) p ∈ Set.Icc (0:ℝ) 1 by
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans (by norm_num)
  rcases p with ⟨j,x,y⟩|⟨j,i,c,x,y⟩
  · exact ⟨scaled_nonneg (zero_lt_one.trans_le (hs j (Nat.le_of_lt_succ j.isLt)))
      dist_nonneg,min_le_left ..⟩
  · have hh := F.variable_bounds (zero_lt_one.trans_le (hs j (Nat.le_of_lt_succ j.isLt)))
      (s i) c x y
    exact ⟨hh.1,hh.2.1.trans hh.2.2⟩

theorem host_pack [MeasurableSpace Y] [BorelSpace Y] [Fintype X] [Fintype E]
    (T : Host Y E) (he : (Fintype.card E:ℝ) ≤ b) (hb : 1 ≤ b) (hk : 0 < (K:ℝ))
    (h : Uniform A L) (hw : F.window A (K/(100*b))) (hs : ∀ j ≤ N, 1 ≤ (s j:ℝ))
    (ht : Antitone (fun j => (s j:ℝ))) (hz : ∀ i ∈ A.labels, z i ∈ A.points i)
    (hc : ∀ i ∈ A.labels, Joined G (A.points i))
    (hn : (Fintype.card X:ℝ)^2 ≤ (s 0:ℝ))
    (J : PackIndex X I N ↪ Fin m) (outside : Fin m → ℝ) (ho : ∀ i, |outside i| ≤ 2) :
    ∃ w : Fin m → ℝ, (∀ i ∉ Set.range J, w i = outside i) ∧
      (coor J).Witness w (fun j => (s j:ℝ)) F.send N ∧
      (Tests.blocks G A z (coor J) (slots J) s K L).Holds w ∧
      ∀ x, (∑ i ∈ A.labels with z i = x, A.mass i) ≤ (K:ℝ) := by
  let v := Function.extend (raw J) (F.coreValues (fun j => (s j:ℝ))) outside
  have heq : ∀ p, v (raw J p) = F.coreValues (fun j => (s j:ℝ)) p :=
    (raw J).injective.extend_apply _ _
  have hv : ∀ i, |v i| ≤ 2 := by
    intro i
    by_cases hi : i ∈ Set.range (raw J)
    · obtain ⟨p,rfl⟩ := hi
      rw [heq]
      exact F.core_box hs p
    · have he' : v i = outside i := Function.extend_apply' _ _ _ hi
      rw [he']
      exact ho i
  have H := (F.core_witness (raw J) heq hs ht).base_rows T he hb hk hw hs hz hc hn
  obtain ⟨w,he',hh⟩ := extend_gauge J (s := s) (K := K) h hv H
  refine ⟨w,fun i hi => ?_,F.core_witness (raw J) (fun u => ?_) hs ht,hh,
    F.point_mass hb hk hw hz⟩
  · rw [he' i (fun ⟨u,hu⟩ => hi ⟨.inr u,hu⟩)]
    exact Function.extend_apply' _ _ _ (fun ⟨u,hu⟩ => hi ⟨.inl u,hu⟩)
  · rw [he' _ (Pack.disjoint J u),heq]

end Interpolation
end KiwiLean.R412.Adaptive
