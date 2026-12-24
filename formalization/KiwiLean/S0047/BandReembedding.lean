import KiwiLean.S0047.BandVectorDetection
/-! An actual vector-valued band coefficient remains nonzero after *every*
injective embedding of the retained Specht, independently of its flip sign. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl

def colourPost {X Y Z K : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] (G : Y →ₗ[ℂ] Z) (T : X →ₗ[ℂ] K → Y) : X →ₗ[ℂ] K → Z where
  toFun x c := G (T x c)
  map_add' x y := by funext c; rw [map_add,Pi.add_apply,map_add]; rfl
  map_smul' c x := by funext w; change G (T (c • x) w)=_; rw [map_smul,Pi.smul_apply,map_smul]; rfl

theorem bandGlue_injective_post {n a b k d : ℕ} {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (e : Fin n ≃ Fin a ⊕ Fin b) (G : Y→ₗ[ℂ] WordSpace a d)
    (hi : Function.Injective G) (Q : X →ₗ[ℂ] (Fin b→Fin k)→Y) (L : WordSpace b k→ₗ[ℂ] WordSpace b d)
    (x : X) (z : Fin b→Fin d) (hz : ∑ c : Fin b→Fin k, L (Pi.single c 1) z • Q x c ≠ 0) :
    bandGlue e (colourPost G Q) L ≠ 0 := by
  classical
  intro he; apply hz; apply hi
  rw [map_sum,map_zero]
  funext w
  have E := congrArg (fun M : X →ₗ[ℂ] WordSpace n d => M x (joinPositions e w z)) he
  change bandGlue e (colourPost G Q) L x (joinPositions e w z) = 0 at E
  rw [bandGlue_sum] at E
  simp only [Finset.sum_apply,positionProduct,leftWord_join,rightWord_join] at E
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact (Finset.sum_congr rfl (fun c _ => mul_comm _ _)).trans E

#print axioms bandGlue_injective_post
end
end KiwiLean.S0047.Cut
