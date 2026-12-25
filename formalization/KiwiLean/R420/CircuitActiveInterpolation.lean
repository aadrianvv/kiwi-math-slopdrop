import KiwiLean.R420.CircuitGhostTrace
import KiwiLean.R420.CircuitWeights

/-! # Circuit interpolation on each physical vertex set separately

Coordinate deletion and independent positive rescaling preserve all
delete-one interpolation requirements. If even one circuit vertex is
absent on a side, no deletion is required: interpolation is onto on
all the surviving circuit coordinates. This handles singleton flips.
-/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing
set_option autoImplicit false
variable {V W : Type*} [Fintype W] {d : ℕ} {θ : Fin d→V→ℝ} {C : Finset V}
local notation "H" => (Submodule.span ℝ (Set.range θ))

def rowChart (θ : Fin d→V→ℝ) (f : W→V) (t : V→ℝ) : Fin d→W→ℝ :=
  fun i j=>θ i (f j)/t (f j)

def chartMap (f : W→V) (t : V→ℝ) : (V→ℝ)→ₗ[ℝ] (W→ℝ) where
  toFun y j := y (f j)/t (f j)
  map_add' a b := by funext j; exact add_div _ _ _
  map_smul' c a := by funext j; change c*a (f j)/t (f j)=c*(a (f j)/t (f j)); ring

omit [Fintype W] in
theorem chart_span (f : W→V) (t : V→ℝ) :
    (H).map (chartMap f t)=Submodule.span ℝ (Set.range (rowChart θ f t)) := by
  rw [Submodule.map_span,←Set.range_comp];rfl

theorem chart_interpolate (fit : DeleteFit θ C) (f : W↪V) (t : V→ℝ) (ht : ∀j,t (f j)≠0)
    {z : V} (cz : z∈C) (b : W→ℝ) :
    ∃ h∈Submodule.span ℝ (Set.range (rowChart θ f t)), ∀ k∈Anchored.activePart f C,
      f k≠z → h k=b k := by
  let a := Function.extend f (fun j=>b j*t (f j)) 0
  obtain ⟨h,hh,co⟩ := fit z cz a
  refine ⟨chartMap f t h,(chart_span f t).symm ▸ ⟨h,hh,rfl⟩,?_⟩
  intro k kc ne
  change h (f k)/t (f k)=b k
  rw [co _ (Anchored.mem_activePart.mp kc) ne,show a (f k)=b k*t (f k) from f.injective.extend_apply _ _ _,mul_div_cancel_right₀ _ (ht k)]

theorem chart_circuit (fit : DeleteFit θ C) (f : W↪V) (t : V→ℝ) (ht : ∀j,t (f j)≠0) :
    DeleteFit (rowChart θ f t) (Anchored.activePart f C) := by
  intro z cz b
  obtain ⟨h,hm,co⟩ := chart_interpolate fit f t ht (Anchored.mem_activePart.mp cz) b
  exact ⟨h,hm,fun k kc ne=>co k kc (fun e=>ne (f.injective e))⟩

theorem chart_full_of_missing (fit : DeleteFit θ C) (f : W↪V) (t : V→ℝ) (ht : ∀j,t (f j)≠0)
    {z : V} (cz : z∈C) (gone : z∉Set.range f) (b : W→ℝ) :
    ∃ h∈Submodule.span ℝ (Set.range (rowChart θ f t)),∀k∈Anchored.activePart f C,h k=b k := by
  obtain ⟨h,hm,co⟩ := chart_interpolate fit f t ht cz b
  exact ⟨h,hm,fun k kc=>co k kc (fun eq=>gone ⟨k,eq⟩)⟩

theorem mapped_physical_face [Fintype V] (f : W↪V) (Δ : Complex W) (S : Finset W) :
    sideFace f Δ (S.map f) ↔ Δ.face S := by
  classical
  have eq : Anchored.activePart f (S.map f)=S := by
    ext j
    rw [Anchored.mem_activePart,Finset.mem_map]
    exact ⟨fun ⟨k,hk,e⟩=>f.injective e ▸ hk,fun h=>⟨j,h,rfl⟩⟩
  exact ⟨fun h=>eq ▸ h.2,fun h=>⟨fun j hj=>by rcases Finset.mem_map.mp hj with ⟨w,_,rfl⟩;exact ⟨w,rfl⟩,eq.symm ▸ h⟩⟩

#print axioms chart_circuit
#print axioms chart_full_of_missing
#print axioms mapped_physical_face
end KiwiLean.R420.Wall
