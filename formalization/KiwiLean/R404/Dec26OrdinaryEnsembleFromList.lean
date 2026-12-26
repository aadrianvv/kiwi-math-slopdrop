
import KiwiLean.R404.Dec26OrdinaryRedGraphList

/-! The limiting *ensemble* need not have an independently postulated
Borel law. Recover it as the finite prefix of the displayed padded
coordinates; the first sentinel identifies its length because the
actual cluster compacts are connected and the cemetery is two separated
points. This requires neither a deterministic length bound nor continuity
of the order on clusters. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory Metric TopologicalSpace RimRead.CCKRoom KiwiLean.R404.GPSRoom
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel tileCoordinateMeas tileCoordinateBorel

def listPrefix (p : ℕ → TileCoordinate) : ℕ → CartesianEnsemble
  | 0 => ⊥
  | n+1 => listPrefix p n ⊔ {p n}

theorem mem_listPrefix (p : ℕ → TileCoordinate) (n : ℕ) (x : TileCoordinate) :
    x ∈ listPrefix p n ↔ ∃ j < n, x = p j := by
  induction n with
  | zero =>
    change False ↔ _
    simp
  | succ n ih =>
    change (x ∈ listPrefix p n ∨ x = p n) ↔ _
    rw [ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      rcases lt_or_ge j n with lt|ge
      · exact Or.inl ⟨j,lt,h⟩
      · have : j = n := by omega
        exact Or.inr (this ▸ h)

theorem restore_prefix (K : CartesianEnsemble) (l : FiniteListing K) :
    listPrefix (l.padded cckPad) l.length = K := by
  ext x
  change x ∈ listPrefix (l.padded cckPad) l.length ↔ x ∈ K
  rw [mem_listPrefix]
  constructor
  · rintro ⟨j,lt,rfl⟩
    simpa only [FiniteListing.padded,lt,dite_true] using (l.enum ⟨j,lt⟩).property
  · intro hx
    obtain ⟨j,eq⟩ := l.enum.surjective ⟨x,hx⟩
    exact ⟨j,j.isLt,by simpa only [FiniteListing.padded,j.isLt,dite_true] using (congrArg Subtype.val eq).symm⟩

theorem limit_bag_measurable {Ω : Type*} [MeasurableSpace Ω] (K : Ω → CartesianEnsemble)
    (l : ∀ w, FiniteListing (K w)) (connected : ∀ w, ∀ C ∈ K w, IsPreconnected (C : Set (ℝ × ℝ)))
    (mr : ∀ j, Measurable fun w => (l w).padded cckPad j) : Measurable K := by
  have sep (w : Ω) (C : TileCoordinate) (hc : C ∈ K w) : (1/4:ℝ) ≤ dist C cckPad := by
    apply connected_padding_gap C (-1/2,0) (1/2,0) _ (connected w C hc)
    norm_num [Prod.dist_eq,Real.dist_eq]
  have len := listing_length_measurable K l cckPad (show 0<(1/4:ℝ) by norm_num) sep
    (fun j => (mr j).dist measurable_const)
  have truncate (n : ℕ) : Measurable fun w => listPrefix ((l w).padded cckPad) n := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact continuous_sup.measurable.comp
        (ih.prodMk (Compacts.continuous_singleton.measurable.comp (mr n)))
  have joint : Measurable fun z : Ω × ℕ => listPrefix ((l z.1).padded cckPad) z.2 :=
    measurable_from_prod_countable_left truncate
  have H := joint.comp (measurable_id.prodMk len)
  simpa only [Function.comp_def,id_eq,restore_prefix] using H

#print axioms limit_bag_measurable
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
