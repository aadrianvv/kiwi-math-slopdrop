import KiwiLean.R404.TriangularReservoirLargeGrid

/-! Any walks between adjacent array circuits propagate attachment
to the fixed outer reservoir. Paths in the full plane may be cut
at first exit only for the initial attachment. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset Relation
open scoped ENNReal BigOperators

namespace KiwiLean.R404.Triangular

def reservoirArrayStep {m : ℕ} (a b : Fin m × Fin m) : Prop :=
  (b.1.val = a.1.val+1 ∧ a.2=b.2) ∨ (a.1=b.1 ∧ b.2.val=a.2.val+1)

theorem reservoirArray_reachable (m : ℕ) (b : Fin (m+1) × Fin (m+1)) :
    ReflTransGen reservoirArrayStep (0,0) b := by
  obtain ⟨i,j⟩ := b
  have H (k : Fin (m+1)) : ReflTransGen (@reservoirArrayStep (m+1)) (0,0) (k,0) := by
    refine Fin.induction (motive := fun x => ReflTransGen reservoirArrayStep (0,0) (x,0)) .refl (fun k hk => hk.tail ?_) k
    exact Or.inl ⟨rfl,rfl⟩
  refine Fin.induction (motive := fun x => ReflTransGen reservoirArrayStep (0,0) (i,x)) (H i) (fun k hk => hk.tail ?_) j
  exact Or.inr ⟨rfl,rfl⟩

namespace ReservoirGeometry

variable {ι J : Type*} (G : ReservoirGeometry ι) (G₀ : ReservoirGeometry J)

theorem outer_attachment_of_boundary_walk {i : ι} {j k : J} {ω : Config}
    (hBdry : G₀.boundary j ⊆ G.interior i) (hOpen : G₀.BoundariesOpen ω)
    (hAttach : ∃ c ∈ G₀.boundary j, c ∈ G.wiredCluster i (G.restrictBits ω i))
    {v w : Site} (hv : v ∈ G₀.boundary j) (hw : w ∈ G₀.boundary k)
    (hwin : w ∈ G.interior i)
    (bridge : Walk (openSites ω ∩ G.interior i) v w) :
    ∃ c ∈ G₀.boundary k, c ∈ G.wiredCluster i (G.restrictBits ω i) := by
  obtain ⟨x,hx,_,z,hz,hzx⟩ := hAttach
  have hsub : openSites ω ∩ G.interior i ⊆ G.wiredSites i (G.restrictBits ω i) :=
    fun _ hu => Or.inr ⟨hu.2,hu.1⟩
  have hxv := (G₀.connected j hx hv).mono
    (fun s hs => hsub (show s ∈ openSites ω ∩ G.interior i from ⟨hOpen j hs,hBdry hs⟩))
  exact ⟨w,hw,hwin,z,hz,hzx.trans (hxv.trans (bridge.mono hsub))⟩

theorem outer_attachment_of_array_bridges {m : ℕ} {i : ι} {ω : Config}
    (H : ReservoirGeometry (Fin (m+1) × Fin (m+1)))
    (hBdry : ∀ j, H.boundary j ⊆ G.interior i) (hOpen : H.BoundariesOpen ω)
    (hStart : ∃ x ∈ H.boundary (0,0), ∃ y ∉ G.interior i, Walk (openSites ω) x y)
    (hBridge : ∀ j k, reservoirArrayStep j k → ∃ x ∈ H.boundary j, ∃ y ∈ H.boundary k,
      Walk (openSites ω ∩ G.interior i) x y) :
    ∀ j, ∃ c ∈ H.boundary j, c ∈ G.wiredCluster i (G.restrictBits ω i) := by
  intro j
  have h := reservoirArray_reachable m j
  induction h with
  | refl =>
    obtain ⟨x,hx,y,hy,hw⟩ := hStart
    exact ⟨x,hx,G.mem_wiredCluster_of_escape (hBdry _ hx) hy hw⟩
  | @tail j k _ hstep ih =>
    obtain ⟨v,hv,w,hw,hvw⟩ := hBridge _ _ hstep
    exact G.outer_attachment_of_boundary_walk H (hBdry j) hOpen ih hv hw (hBdry k hw) hvw

#print axioms reservoirArray_reachable
#print axioms outer_attachment_of_array_bridges

end ReservoirGeometry
end KiwiLean.R404.Triangular
