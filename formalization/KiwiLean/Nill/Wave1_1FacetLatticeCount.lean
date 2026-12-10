import KiwiLean.Nill.Wave1_1VolumeCoordinates
import KiwiLean.Nill.Wave1_1FacetVolume

open Set
open scoped Pointwise
namespace KiwiLean.Wave1_1

noncomputable def integerPiCount (d : ℕ) (P : Set (Fin d → ℝ)) (n : ℕ) : ℕ :=
  Nat.card {x : Fin d → ℤ // (fun i => (x i:ℝ)) ∈ (n:ℝ) • P}


/-- Projection in an integral height chart preserves every lattice-point
count of a lattice slice, because the removed height is a fixed integer.
The equality includes dilation zero. -/
theorem facet_chart_preserves_counts {d : ℕ}
    (eZ : (Fin (d+1) → ℤ) ≃ₗ[ℤ] ℤ × (Fin d → ℤ))
    (e : (Fin (d+1) → ℝ) ≃ₗ[ℝ] ℝ × (Fin d → ℝ))
    (hcompat : ∀ x, e (fun i => (x i:ℝ)) =
      (((eZ x).1:ℝ),fun i => ((eZ x).2 i : ℝ)))
    (F : Set (Fin (d+1) → ℝ)) (c : ℤ) (hF : ∀ x ∈ F, (e x).1 = (c:ℝ))
    (n : ℕ) : integerPiCount (d+1) F n = integerPiCount d (Prod.snd '' (e '' F)) n := by
  let B := Prod.snd '' (e '' F)
  let X := {x : Fin (d+1) → ℤ // (fun i => (x i:ℝ)) ∈ (n:ℝ) • F}
  let Y := {x : Fin d → ℤ // (fun i => (x i:ℝ)) ∈ (n:ℝ) • B}
  have hHeight (x : X) : (eZ x.val).1 = (n:ℤ) * c := by
    obtain ⟨u,hu,hx⟩ := x.property
    change (n:ℝ) • u = (fun i => (x.val i:ℝ)) at hx
    have H := congrArg Prod.fst (congrArg e hx)
    rw [map_smul,hcompat] at H
    change (n:ℝ)*(e u).1 = ((eZ x.val).1:ℝ) at H
    rw [hF _ hu] at H
    exact_mod_cast H.symm
  let φ (x : X) : Y := by
    refine ⟨(eZ x.val).2,?_⟩
    obtain ⟨u,hu,hx⟩ := x.property
    change (n:ℝ) • u = (fun i => (x.val i:ℝ)) at hx
    have H := congrArg Prod.snd (congrArg e hx)
    rw [map_smul,hcompat] at H
    exact ⟨(e u).2,⟨e u,⟨u,hu,rfl⟩,rfl⟩,H⟩
  let ψ (y : Y) : X := by
    refine ⟨eZ.symm ((n:ℤ)*c,y.val),?_⟩
    obtain ⟨q,⟨_,⟨u,hu,rfl⟩,he⟩,hy⟩ := y.property
    refine ⟨u,hu,e.injective ?_⟩
    rw [map_smul,hcompat,LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change (n:ℝ)*(e u).1 = (((n:ℤ)*c:ℤ):ℝ)
      rw [hF _ hu,Int.cast_mul,Int.cast_natCast]
    · exact (show (n:ℝ) • (e u).2 = _ by simpa only [← he] using hy)
  have hleft (x : X) : ψ (φ x) = x := by
    apply Subtype.ext
    change eZ.symm ((n:ℤ)*c,(eZ x.val).2) = x.val
    rw [← hHeight x,Prod.eta,LinearEquiv.symm_apply_apply]
  have hright (y : Y) : φ (ψ y) = y := by
    apply Subtype.ext
    change (eZ (eZ.symm ((n:ℤ)*c,y.val))).2 = y.val
    rw [LinearEquiv.apply_symm_apply]
  exact Nat.card_congr ⟨φ,ψ,hleft,hright⟩

/-- The old side's coordinate basis is equivalent to the explicit
integer-coordinate count. -/
theorem standard_relative_count_eq_integerPiCount {d : ℕ}
    (P : Set (Fin d → ℝ)) (n : ℕ) :
    Nat.card {x : Submodule.span ℤ (range (Pi.basisFun ℝ (Fin d))) //
      (x:Fin d → ℝ) ∈ (n:ℝ) • P} = integerPiCount d P n := by
  classical
  let L := Submodule.span ℤ (range (Pi.basisFun ℝ (Fin d)))
  let X := {x : L // (x:Fin d → ℝ) ∈ (n:ℝ) • P}
  let Y := {x : Fin d → ℤ // (fun i => (x i:ℝ)) ∈ (n:ℝ) • P}
  change Nat.card X = Nat.card Y
  let φ (y : Y) : X := ⟨⟨(fun i => (y.val i:ℝ)),
    (standard_lattice_mem_iff _).mpr (fun i => ⟨y.val i,rfl⟩)⟩,y.property⟩
  have hin : Function.Injective φ := by
    intro y z h
    apply Subtype.ext
    funext i
    exact Int.cast_injective (congrArg (fun x : X => x.val.val i) h)
  have hsur : Function.Surjective φ := by
    intro x
    choose p hp using (standard_lattice_mem_iff _).mp x.val.property
    have he : (fun i => (p i:ℝ)) = x.val.val := funext fun i => (hp i).symm
    exact ⟨⟨p,he ▸ x.property⟩,Subtype.ext (Subtype.ext he)⟩
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hin,hsur⟩).symm

#print axioms facet_chart_preserves_counts
end KiwiLean.Wave1_1
