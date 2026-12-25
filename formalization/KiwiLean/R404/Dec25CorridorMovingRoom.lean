import KiwiLean.R404.Dec25CorridorCommonRoomLimit

/-! No varying-domain cluster convergence theorem is necessary. A moving
room and the reference room are tested on the same percolation sample.
Use fixed inner and outer comparison rooms for each chosen tolerance.
Only their marginal probabilities are needed; their limiting contrast
bounds the discrepancy even for an entire correlated experiment. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set MeasureTheory
open scoped Topology Classical

theorem two_rooms_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {L U A B : Set Ω}
    (ml : MeasurableSet L) (la : L ⊆ A) (lb : L ⊆ B) (au : A ⊆ U) (bu : B ⊆ U) :
    μ.real (errors A B) ≤ μ.real U - μ.real L := by
  rw [←measureReal_sdiff (μ:=μ) (la.trans au) ml]
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro x (⟨a,b⟩|⟨b,a⟩)
  · exact ⟨au a,fun l=>b (lb l)⟩
  · exact ⟨bu b,fun l=>a (la l)⟩

theorem errors_triangle {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B C : Set Ω) :
    μ.real (errors A C) ≤ μ.real (errors A B) + μ.real (errors B C) := by
  apply (measureReal_mono (s₂:=errors A B ∪ errors B C) ?_).trans (measureReal_union_le ..)
  intro x h
  change (x∈A ∧ x∉C ∨ x∈C ∧ x∉A) at h
  change (x∈A ∧ x∉B ∨ x∈B ∧ x∉A) ∨ (x∈B ∧ x∉C ∨ x∈C ∧ x∉B)
  tauto

theorem moving_room {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B : ℕ → Set Ω) (T : Set Ω)
    (ref : Tendsto (fun n=>μ.real (errors (B n) T)) atTop (𝓝 0))
    (bounds : ∀ ε : ℝ, 0 < ε → ∃ (L U : ℕ → Set Ω) (l u : ℝ), u-l < ε ∧
      Tendsto (fun n=>μ.real (L n)) atTop (𝓝 l) ∧ Tendsto (fun n=>μ.real (U n)) atTop (𝓝 u) ∧
      ∀ᶠ n in atTop, MeasurableSet (L n) ∧ L n ⊆ A n ∧ L n ⊆ B n ∧ A n ⊆ U n ∧ B n ⊆ U n) :
    Tendsto (fun n=>μ.real (errors (A n) T)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha; exact Filter.Eventually.of_forall (fun n=>ha.trans_le measureReal_nonneg)
  · intro ε ep
    obtain ⟨L,U,l,u,price,hl,hu,on⟩:=bounds (ε/2) (by linarith)
    have small : u-l+0<ε := by linarith
    filter_upwards [on,(((hu.sub hl).add ref).eventually_lt_const small)] with n facts cost
    exact (errors_triangle μ (A n) (B n) T).trans_lt ((add_le_add
      (two_rooms_bound μ facts.1 facts.2.1 facts.2.2.1 facts.2.2.2.1 facts.2.2.2.2)
      (le_refl (μ.real (errors (B n) T)))).trans_lt cost)

#print axioms moving_room
end KiwiLean.R404.GPSRoom
end
