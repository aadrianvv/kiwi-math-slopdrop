import KiwiLean.R412.BaseRows

/-!
# R412: the geometric witness for all base and collapsed rows

Place the variables in a block of the ambient LP. The extension
outside the block is arbitrary so directional coordinates can be
added without modifying these proofs. All levels share one
real array, including the radial (L6) comparisons.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive
open Threshold

abbrev CoreIndex (X : Type*) (N : ℕ) :=
  (Fin (N+1) × X × X) ⊕ (Fin (N+1) × Fin (N+1) × X × X × X)

def coreSize (n N : ℕ) := (N+1)*(n*n) + (N+1)*((N+1)*(n*(n*n)))

variable {X Y E I : Type*} {G : SimpleGraph X} {N m : ℕ}

theorem core_card [Fintype X] : Fintype.card (CoreIndex X N) = coreSize (Fintype.card X) N := by
  simp [CoreIndex,coreSize,Fintype.card_sum,Fintype.card_prod]

def coreIndices [Fintype X] (N : ℕ) :
    CoreIndex X N ↪ Fin (coreSize (Fintype.card X) N) :=
  (Fintype.equivFinOfCardEq core_card).toEmbedding

def coreCoordinates (J : CoreIndex X N ↪ Fin m) : Coordinates X m where
  base h x y := J (.inl (⟨min h N,Nat.lt_succ_of_le (min_le_right ..)⟩,x,y))
  extra h i c x y := J (.inr (⟨min h N,Nat.lt_succ_of_le (min_le_right ..)⟩,
    ⟨min i N,Nat.lt_succ_of_le (min_le_right ..)⟩,c,x,y))

namespace Interpolation

variable [MetricSpace Y] (F : Interpolation G Y)
  {s : ℕ → ℝ} {K b : ℝ} {z : I → X} {A : Family I X}

def coreValues (s : ℕ → ℝ) : CoreIndex X N → ℝ
  | .inl (h,x,y) => F.sigma (s h) x y
  | .inr (h,i,c,x,y) => F.chi (s h) (s i) c x y

theorem point_mass (hb : 1 ≤ b) (hk : 0 < K) (hw : F.window A (K/(100*b)))
    (hz : ∀ i ∈ A.labels, z i ∈ A.points i) (x : X) :
    (∑ i ∈ A.labels with z i = x, A.mass i) ≤ K := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    ((hw (F.send x)).trans (div_le_self hk.le (by linarith)))
  · intro i hi
    obtain ⟨hj,rfl⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hj,z i,hz i hj,by simp⟩
  · exact fun i hi _ => A.nonnegative i (mem_filter.mp hi).1

theorem core_witness (J : CoreIndex X N ↪ Fin m) {w : Fin m → ℝ}
    (hw : ∀ u, w (J u) = F.coreValues s u) (hs : ∀ h ≤ N, 1 ≤ s h)
    (ht : Antitone s) : (coreCoordinates J).Witness w s F.send N := by
  refine ⟨fun h hh => zero_lt_one.trans_le (hs h hh),ht,?_,?_⟩
  · intro h hh x y
    simp only [coreCoordinates,hw,coreValues,min_eq_left hh,sigma]
  · intro h hh i hi c x y
    simp only [coreCoordinates,hw,coreValues,min_eq_left hh,min_eq_left (hi.le.trans hh),chi]

theorem host_witness [MeasurableSpace Y] [BorelSpace Y] [Fintype X] [Fintype E]
    (T : Host Y E) (he : (Fintype.card E:ℝ) ≤ b) (hb : 1 ≤ b) (hk : 0 < K)
    (hw : F.window A (K/(100*b))) (hs : ∀ h ≤ N, 1 ≤ s h)
    (ht : Antitone s) (hz : ∀ i ∈ A.labels, z i ∈ A.points i)
    (hc : ∀ i ∈ A.labels, Joined G (A.points i))
    (hn : (Fintype.card X:ℝ)^2 ≤ s 0)
    (J : CoreIndex X N ↪ Fin m) (outside : Fin m → ℝ) :
    ∃ w : Fin m → ℝ, (∀ u ∉ Set.range J, w u = outside u) ∧
      (coreCoordinates J).Witness w s F.send N ∧
      (coreCoordinates J).BaseRows w G A z N s K ∧
      ∀ x, (∑ i ∈ A.labels with z i = x, A.mass i) ≤ K := by
  let w := Function.extend J (F.coreValues s) outside
  have hh : ∀ u, w (J u) = F.coreValues s u := J.injective.extend_apply _ _
  have hx := F.core_witness J hh hs ht
  exact ⟨w,fun u hu => Function.extend_apply' _ _ _ hu,hx,
    hx.base_rows T he hb hk hw hs hz hc hn,F.point_mass hb hk hw hz⟩

end Interpolation
end KiwiLean.R412.Adaptive
