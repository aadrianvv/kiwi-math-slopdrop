
import KiwiLean.R420.CircuitAnchoredCancellation
import KiwiLean.R420.GhostHomogeneous

/-! # Common wall cancellation on ambient representatives with ghost vertices

The two sides may have different active variable types. The integration
functional stays on the ambient polynomial ring. Killing ghost variables
sends an unrepresented squarefree simplex to zero, and otherwise sends it
to exactly its physical active simplex. The anchored trace argument then
loses no face information at insertion/deletion flips.
-/
noncomputable section
namespace KiwiLean.R420.Anchored
open MvPolynomial
set_option autoImplicit false
variable {V W : Type*} [Fintype V] [Fintype W]
local notation "M" => MvPolynomial V ℝ

def activePart (f : W→V) (S : Finset V) : Finset W := by
  classical
  exact Finset.univ.filter fun w => f w∈S

omit [Fintype V] in
theorem mem_activePart {f : W→V} {S : Finset V} {w : W} : w∈activePart f S ↔ f w∈S := by
  classical
  simp [activePart]

omit [Fintype V] in
theorem ghost_product_live {f : W→V} (inj : Function.Injective f) (S : Finset V)
    (live : ∀j∈S,j∈Set.range f) :
    killCompl inj (product S) = product (activePart f S) := by
  classical
  have eq : (activePart f S).image f=S := by
    ext j
    rw [Finset.mem_image]
    exact ⟨fun ⟨w,hw,e⟩ => e ▸ mem_activePart.mp hw,
      fun hj => by obtain ⟨w,rfl⟩ := live j hj; exact ⟨w,mem_activePart.mpr hj,rfl⟩⟩
  rw [← eq,product,Finset.prod_image (fun _ _ _ _ e => inj e),map_prod,eq]
  exact Finset.prod_congr rfl fun w _ => Wall.ghost_live inj w

omit [Fintype V] [Fintype W] in
theorem ghost_product_dead {f : W→V} (inj : Function.Injective f) (S : Finset V)
    (dead : ∃j∈S,j∉Set.range f) : killCompl inj (product S)=0 := by
  classical
  obtain ⟨j,hj,bad⟩ := dead
  rw [product,map_prod]
  exact Finset.prod_eq_zero hj (Wall.ghost_dead inj j bad)

theorem exposed_cancel [DecidableEq V] {d k : ℕ} (size : k+1=d)
    (L : M→ₗ[ℝ] ℝ) (H : Submodule ℝ (V→ℝ)) (live : Finset V → Prop)
    (vanish : ∀ S, ¬live S → ∀ p : M,L (product S*p)=0)
    (interp : ∀ S, live S → ∀ j∈S, ∃ h∈H, ∀ v∈S, h v=if v=j then 1 else 0)
    (row : ∀ h∈H, ∀ p : M,L (linear h*p)=0) (t : V→ℝ) (C : Finset V)
    (exposed : ∃ h∈H,∀ j∈C,h j=t j)
    (exterior : ∀ S, S.card=d → (∃ j∈S,j∉C) → L (product S)=0)
    (p : M) (hp : p.IsHomogeneous k) : L (linear t*p)=0 := by
  classical
  obtain ⟨h,hh,fit⟩ := exposed
  let b := t-h
  have eq : linear b+linear h=linear t := by
    simp [b,linear,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  rw [← eq,add_mul,map_add,row _ hh,add_zero,linear,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [smul_mul_assoc,map_smul]
  by_cases jC : j∈C
  · rw [show b j=0 from sub_eq_zero.mpr (fit _ jC).symm,zero_smul]
  have z := on_anchor L live vanish (fun S ls v vs => by
      obtain ⟨g,gm,co⟩ := interp S ls v vs
      exact ⟨g,co,row g gm⟩)
    (j:=j) (fun S jS sD => exterior S sD ⟨j,jS,jC⟩)
    (s:={j}) (Finset.mem_singleton_self j) (by rw [Finset.card_singleton]; omega) hp
  simpa only [product,Finset.prod_singleton,smul_zero] using congrArg (b j • ·) z

#print axioms ghost_product_live
#print axioms exposed_cancel
end KiwiLean.R420.Anchored
