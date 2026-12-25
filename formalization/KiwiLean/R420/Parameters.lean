module

public import KiwiLean.P26a.ParameterPivots
public import KiwiLean.P26a.ModTwoHomology

/-! # Independent angular parameters in arbitrary dimension

The pivot argument is that of P26a.ParameterPivots with the number
of rows left free. -/

public section
noncomputable section
namespace KiwiLean.R420
open P26a.FaceRing P26a.FaceRing.Stars Matrix MvPolynomial
set_option autoImplicit false

abbrev Functions (d : ℕ) (V K : Type*) [Field K] :=
  FractionRing (MvPolynomial (Fin d × V) K)

@[expose] def parameters (d : ℕ) (V K : Type*) [Field K] : Fin d → V → Functions d V K :=
  fun i v => algebraMap (MvPolynomial (Fin d × V) K) _ (X (i,v))

variable {V : Type*} [DecidableEq V] {Δ : P26a.FaceRing.Complex V} {d : ℕ}

theorem generic_pivots (F : Type*) [Field F] (h : Complex.HomologySphere d Δ) :
    Pivots Δ (parameters d V F) := by
  classical
  intro s face y
  let f : ↥s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  have bound := h.homology.dim s face
  let e : ↥s ↪ Fin d :=
    ⟨fun z => ⟨d-s.card + (f z).val,by have := (f z).isLt; omega⟩,
      fun a b h => f.injective (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))⟩
  let A := MvPolynomial (Fin d × V) F
  let M : Matrix ↥s ↥s A := Matrix.of fun z w => X (e w,z.val)
  let p : Fin d × V → F := fun x =>
    if h : x.2 ∈ s then (if e ⟨x.2,h⟩ = x.1 then 1 else 0) else 0
  let g := algebraMap A (FractionRing A)
  have pivot : M.map (MvPolynomial.eval p) = 1 := by
    ext z w
    simp [M,p,z.property,Matrix.one_apply]
  have low := P26a.RankTransfer.rank_le M (MvPolynomial.eval p) g (IsFractionRing.injective _ _)
  rw [pivot,Matrix.rank_one] at low
  obtain ⟨a,ha⟩ := mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (M.map g).rank_le_card_height low) (fun z => y z.val)
  let c := Function.extend e a 0
  have van (i) (hi : i ∉ Set.range e) : c i = 0 := by
    unfold c Function.extend
    split
    · rename_i h; exact (hi h).elim
    · rfl
  refine ⟨c,?_,?_⟩
  · intro i hi
    apply van
    rintro ⟨z,rfl⟩
    change d - s.card + (f z).val + s.card < d at hi
    omega
  · intro z hz
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (by
      intro i _ hi
      have out : i ∉ Set.range e := fun ⟨a,ha⟩ => hi (Finset.mem_image.mpr
        ⟨a,Finset.mem_univ _,ha⟩)
      rw [van i out,mul_zero]), Finset.sum_image e.injective.injOn]
    simp only [c,e.injective.extend_apply]
    exact congrFun ha ⟨z,hz⟩


#print axioms generic_pivots
end KiwiLean.R420
