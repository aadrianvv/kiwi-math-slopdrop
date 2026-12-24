module

public import KiwiLean.R420.Fiber

/-! # From multiplication in angular quotients to the crease -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Module Set Filter Topology
set_option autoImplicit false
universe u

variable {ι : Type*} [Fintype ι] {V : Type u} {D T : Type*} [AddCommGroup D] [Module ℝ D]
    [AddCommGroup T] [Module ℝ T] {L B : Submodule ℝ (V → ℝ)}
    {P : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] D} {p : ι → V → ℝ} {a o : ι → ℝ}
    (S : Rows B L (point p) T) (H : Chart P p L a)

namespace Chart

theorem descend (base : Submodule.span ℝ (range fun i => p i - a i • 1) ≤ B) :
    ∃ f : H.W →ₗ[ℝ] T, ∀ b : L, f (H.map b) = S.proj b := by
  obtain ⟨s,h⟩ := H.map.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr H.onto)
  refine ⟨S.proj.comp s,fun b => ?_⟩
  apply sub_eq_zero.mp
  rw [LinearMap.comp_apply,← map_sub]
  apply S.kill
  apply base
  rw [← H.ker,LinearMap.mem_ker]
  exact congrArg Subtype.val (show H.map (s (H.map b) - b) = 0 by
    rw [map_sub,sub_eq_zero]; exact DFunLike.congr_fun h (H.map b))

theorem split (x : L) : H.map x =
    H.map (S.z (S.proj x)) + S.r x (1,a) • (⟨H.project 1,H.table.unit⟩ : H.W) := by
  have eq : x.val = (S.z (S.proj x)).val + fun v => S.r x (point p v) :=
    funext (S.split x)
  apply Subtype.ext
  change H.project x.val = H.project _ + _ • H.project 1
  rw [eq,map_add,H.project_dual]
  rfl

include H in
theorem assoc (one : 1 ∈ B) (le : B ≤ L) (hp : ∀ i, p i ∈ B)
    (C : T →ₗ[ℝ] T →ₗ[ℝ] (L × (ι → L)))
    (law : ∀ x y, present P p o L (C x y) = P (S.z x).val (S.z y).val) :
    let F := C.compr₂ (expand o L)
    ∀ x y t, S.lin F (1,a) (S.lin F (1,a) x y) t + S.quad F x y (1,a) (1,a) • t =
      S.lin F (1,a) x (S.lin F (1,a) y t) + S.quad F y t (1,a) (1,a) • x := by
  intro F
  obtain ⟨f,h⟩ := H.descend S (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact B.sub_mem (hp i) (B.smul_mem _ one))
  apply fiber_assoc H.table (H.map.comp S.z) f _ _ (S.lin F (1,a))
    (fun x y => S.quad F x y (1,a) (1,a))
  · intro x y
    have e : H.table.mul (H.map (S.z x)) (H.map (S.z y)) = H.map (F x y (1,a)) :=
      H.law.mpr ⟨_,(law x y).symm.trans (present_at P p o (C x y) a)⟩
    exact e.trans (H.split S _)
  · intro x
    rw [LinearMap.comp_apply,h,S.left]
  · exact (h ⟨1,le one⟩).trans (S.kill _ one)

end Chart

theorem moving_product {adj : V → V → Prop} [Fintype V] [FiniteDimensional ℝ T] [Nontrivial T]
    (G : PolyGraph B adj) (one : 1 ∈ B) (le : B ≤ L) (hp : ∀ i, p i ∈ B)
    (sym : ∀ x y, P x y = P y x)
    (edge : ∀ v w, adj v w → ∃ f : Dual ℝ D, ∀ x y, f (P x y) = x v * y w + y v * x w)
    (near : ∀ᶠ u in 𝓝 o, Nonempty (Chart P p L u)) (rows : Rows B L (point p) T) :
    ∃ h ∈ B, Separates adj h ∧ (fun i => max (h i) 0) ∈ L := by
  obtain ⟨C,c,h⟩ := represent P p o rows.z (fun i => le (hp i)) (le one) sym
    (near.mono (by
      rintro u ⟨M⟩
      exact ⟨M.unitKer,fun x y => M.represents _ _⟩))
  apply rows.lift (C.compr₂ (expand o L)) (o:=o)
    (fun x y => congrArg (expand o L) (c x y)) _ _ G le
  · intro v w e x y
    obtain ⟨f,hf⟩ := edge v w e
    have r := on_edge P p o (C x y) v w f hf
    rw [h,hf] at r
    exact r
  exact near.mono fun _ ⟨M⟩ => M.assoc rows one le hp C h

#print axioms moving_product
end KiwiLean.R420.Origin
