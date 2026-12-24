import Schoenflies.JordanClosed
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Connected open regions of the native Euclidean plane are
path-connected, with actual paths inside the region. -/
noncomputable section
namespace KiwiLean.R404.GPSArc
open Set Schoenflies

theorem open_connected_pathConnected {U : Set Plane} (hu : IsOpen U) (hc : IsConnected U) : IsPathConnected U := by
  obtain ⟨a,ha⟩ := hc.nonempty
  let C := pathComponentIn U a
  have hC : IsOpen C := hu.pathComponentIn a
  have hD : IsOpen (U \ C) := by
    have E : U \ C = ⋃ z : {z : Plane // z ∈ U \ C}, pathComponentIn U z.val := by
      ext y
      constructor
      · intro hy
        exact mem_iUnion.2 ⟨⟨y,hy⟩,mem_pathComponentIn_self hy.1⟩
      · intro hy
        obtain ⟨z,hz⟩ := mem_iUnion.1 hy
        refine ⟨pathComponentIn_subset hz,?_⟩
        intro hyC
        exact z.property.2 ((show JoinedIn U a y from hyC).trans (show JoinedIn U z.val y from hz).symm)
    rw [E]
    exact isOpen_iUnion (fun _ => hu.pathComponentIn _)
  have dis : Disjoint C (U \ C) := disjoint_sdiff_right
  have H : U ⊆ C := by
    apply hc.isPreconnected.subset_left_of_subset_union hC hD dis
    · intro y hy
      by_cases hyC : y ∈ C
      · exact Or.inl hyC
      · exact Or.inr ⟨hy,hyC⟩
    · exact ⟨a,ha,mem_pathComponentIn_self ha⟩
  exact ⟨a,ha,fun _ hy => H hy⟩

#print axioms open_connected_pathConnected
end KiwiLean.R404.GPSArc
end
