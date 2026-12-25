module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # The unique normalized circuit-wall equation

Delete-one interpolation and the dimension give an actual relation, not
an imposed linear functional. Every circuit coordinate occurs nontrivially.
On a simplex opposite any chosen vertex the equation is its interpolation
slack multiplied by that vertex's signed coefficient.
-/
public section
noncomputable section
namespace KiwiLean.R420.Wall
open Module
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ} {θ : Fin d → V → ℝ}
    {C : Finset V} {w : V} {c : V → ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

@[expose] def value (c b : V → ℝ) : ℝ := ∑ j, b j * c j

structure NormalizedRelation (θ : Fin d → V → ℝ) (C : Finset V) (w : V) (c : V → ℝ) : Prop where
  center : w ∈ C
  one : c w = 1
  offC : ∀ j ∉ C, c j = 0
  annihilate : ∀ h ∈ Submodule.span ℝ (Set.range θ), value c h = 0

@[expose] def DeleteFit (θ : Fin d → V → ℝ) (C : Finset V) :=
  ∀ v ∈ C, ∀ b : V→ℝ, ∃ h∈Submodule.span ℝ (Set.range θ), ∀ j∈C, j≠v → h j=b j

theorem normalized_exists (fit : DeleteFit θ C) (size : C.card=d+1)
    (rank : finrank ℝ H=d) (wC : w∈C) :
    ∃ c : V→ℝ, NormalizedRelation θ C w c := by
  classical
  let F := C.erase w
  let proj (S : Finset V) : (V→ℝ) →ₗ[ℝ] (S→ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  let read (S : Finset V) := (proj S).comp (H).subtype
  have onto : Function.Surjective (read F) := by
    intro b
    obtain ⟨h,hh,eq⟩ := fit w wC (Function.extend (Subtype.val : F→V) b 0)
    refine ⟨⟨h,hh⟩,funext fun j => ?_⟩
    change h j.val=b j
    rw [eq j.val (Finset.mem_of_mem_erase j.property) (Finset.mem_erase.mp j.property).1,
      Subtype.val_injective.extend_apply]
  have dims : finrank ℝ H=finrank ℝ (F→ℝ) := by
    rw [rank,finrank_pi,Fintype.card_coe]
    have z := Finset.card_erase_add_one wC
    dsimp [F]
    omega
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto
  let e : V→ℝ := Pi.single w 1
  have miss : proj C e ∉ (read C).range := by
    rintro ⟨h,eq⟩
    have hz : h=0 := by
      apply inj
      funext j
      have same := congrFun eq (⟨j.val,Finset.mem_of_mem_erase j.property⟩ : C)
      change h.val j.val = e j.val at same
      change h.val j.val = 0
      simpa [e,Pi.single_apply,(Finset.mem_erase.mp j.property).1,Ne.symm (Finset.mem_erase.mp j.property).1] using same
    have at_w := congrFun eq (⟨w,wC⟩ : C)
    change h.val w = e w at at_w
    simp [hz,e] at at_w
  obtain ⟨f,nz,kill⟩ := Submodule.exists_le_ker_of_notMem miss
  let g : (V→ℝ) →ₗ[ℝ] ℝ := (f (proj C e))⁻¹ • f.comp (proj C)
  let c (v : V) := g (Pi.single v 1)
  have eval (h : V→ℝ) : value c h=g h := by
    have dec : h = ∑ j, h j • Pi.single j (1:ℝ) := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      value c h = g (∑ j, h j • Pi.single j 1) := by simp [value,c]
      _ = g h := congrArg g dec.symm
  refine ⟨c,wC,?_,?_,?_⟩
  · change (f (proj C e))⁻¹*(f (proj C e))=1
    exact inv_mul_cancel₀ nz
  · intro j out
    have zz : proj C (Pi.single j (1:ℝ))=0 := by
      funext k
      change (Pi.single j (1:ℝ) : V→ℝ) k.val=0
      simp [show j≠k.val from fun e => out (e ▸ k.property)]
    change (f (proj C e))⁻¹*(f (proj C (Pi.single j 1)))=0
    rw [zz,map_zero,mul_zero]
  intro h hm
  rw [eval]
  change (f (proj C e))⁻¹*(f (proj C h))=0
  have z : f (proj C h)=0 := LinearMap.mem_ker.mp (kill ⟨(⟨h,hm⟩ : H),rfl⟩)
  rw [z,mul_zero]

theorem residue_at (R : NormalizedRelation θ C w c) (b : V→ℝ) (j : V)
    {h : V→ℝ} (hm : h∈H) (fit : ∀ k∈C, k≠j → h k=b k) :
    value c b=(b j-h j)*c j := by
  classical
  calc
    value c b = value c b-value c h := by rw [R.annihilate _ hm,sub_zero]
    _ = ∑ k, (b k-h k)*c k := by simp only [value,sub_mul,Finset.sum_sub_distrib]
    _ = (b j-h j)*c j := by
      apply Finset.sum_eq_single j
      · intro k _ ne
        by_cases on : k∈C
        · rw [fit k on ne,sub_self,zero_mul]
        rw [R.offC _ on,mul_zero]
      simp

theorem support_exact (R : NormalizedRelation θ C w c) (fit : DeleteFit θ C) (j : V) :
    c j ≠ 0 ↔ j∈C := by
  classical
  refine ⟨fun ne => by_contra fun out => ne (R.offC _ out),?_⟩
  intro jC z
  let b : V→ℝ := Pi.single w 1
  obtain ⟨h,hm,coord⟩ := fit j jC b
  have e := residue_at R b j hm coord
  rw [z,mul_zero] at e
  simp [b,value,Pi.single_apply,ite_mul,R.one] at e

#print axioms normalized_exists
#print axioms support_exact
end KiwiLean.R420.Wall
