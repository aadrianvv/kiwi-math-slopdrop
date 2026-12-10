import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace KiwiLean.Wave1_1

section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
variable (b : Module.Basis I ℝ E) (L : Submodule ℤ E)
variable (hb : ∀ i, b i ∈ L)

noncomputable def coneCellShift (a : I → ℕ) : E :=
  ∑ i, (a i : ℝ) • b i

include hb in
theorem coneCellShift_mem (a : I → ℕ) : coneCellShift b a ∈ L := by
  unfold coneCellShift
  apply Submodule.sum_mem
  intro i _
  rw [Nat.cast_smul_eq_nsmul]
  exact L.nsmul_mem (hb i) (a i)

theorem coneCellShift_repr (a : I → ℕ) (i : I) : b.repr (coneCellShift b a) i = a i := by
  classical
  simp [coneCellShift, map_sum, Finsupp.finsetSum_apply,
    smul_eq_mul, Finsupp.single_apply]

/-- Lattice points in the nonnegative cone of a real basis split uniquely
into an integer coordinate vector and a point of the half-open cell. -/
noncomputable def coneLatticeEquiv :
    {x : L // ∀ i, 0 ≤ b.repr (x : E) i} ≃
      {r : L // (r : E) ∈ ZSpan.fundamentalDomain b} × (I → ℕ) := by
  classical
  have hspan : Submodule.span ℤ (Set.range b) ≤ L :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hb i)
  let fract (x : L) : L := ⟨ZSpan.fract b x, by
    exact L.sub_mem x.property (hspan (ZSpan.floor b x).property)⟩
  let part (x : E) (i : I) := (⌊b.repr x i⌋ : ℤ).toNat
  let rebuild (r : L) (a : I → ℕ) : L :=
    ⟨(r : E) + coneCellShift b a, L.add_mem r.property (coneCellShift_mem b L hb a)⟩
  have hRe (r : L) (a : I → ℕ) (i : I) :
      b.repr (rebuild r a : E) i = b.repr (r : E) i + a i := by
    change b.repr ((r : E)+coneCellShift b a) i = _
    rw [map_add, Finsupp.add_apply, coneCellShift_repr]
  refine ⟨fun x => (⟨fract x.val, ZSpan.fract_mem_fundamentalDomain b x.val⟩, part x.val),
    fun (r,a) => ⟨rebuild r.val a, fun i => ?_⟩, ?_, ?_⟩
  · have h := ((ZSpan.mem_fundamentalDomain b).mp r.property i).1
    rw [hRe]
    positivity
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    apply b.ext_elem
    intro i
    rw [hRe, ZSpan.repr_fract_apply]
    have hfl : 0 ≤ ⌊b.repr (x.val : E) i⌋ := Int.floor_nonneg.mpr (x.property i)
    dsimp [part]
    have hz : (((⌊b.repr (x.val : E) i⌋ : ℤ).toNat : ℕ) : ℝ) =
        (⌊b.repr (x.val : E) i⌋ : ℤ) := by exact_mod_cast Int.toNat_of_nonneg hfl
    rw [hz, Int.fract]
    ring
  · rintro ⟨r,a⟩
    have hrc (i : I) := (ZSpan.mem_fundamentalDomain b).mp r.property i
    have hfl (i : I) : ⌊b.repr (rebuild r.val a : E) i⌋ = (a i : ℤ) := by
      rw [hRe, ← Int.cast_natCast, Int.floor_add_intCast,
        Int.floor_eq_zero_iff.mpr (hrc i), zero_add]
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      apply b.ext_elem
      intro i
      rw [ZSpan.repr_fract_apply, Int.fract, hfl, hRe, Int.cast_natCast]
      ring
    · funext i
      dsimp [part]
      rw [hfl, Int.toNat_natCast]

theorem cell_height_bound (H : E →ₗ[ℝ] ℝ) (hH : ∀ i, H (b i) = 1)
    [Nonempty I] {r : E} (hr : r ∈ ZSpan.fundamentalDomain b) :
    0 ≤ H r ∧ H r < Fintype.card I := by
  have he : H r = ∑ i, b.repr r i := by
    calc
      H r = H (∑ i, b.repr r i • b i) := congrArg H (b.sum_repr r).symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, hH, mul_one]
  have hi (i : I) := (ZSpan.mem_fundamentalDomain b).mp hr i
  rw [he]
  refine ⟨Finset.sum_nonneg (fun i _ => (hi i).1), ?_⟩
  calc
    _ < ∑ _ : I, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => (hi i).2)
    _ = Fintype.card I := by simp

theorem cone_rebuilt_height (H : E →ₗ[ℝ] ℝ) (hH : ∀ i, H (b i) = 1)
    (r : E) (a : I → ℕ) :
    H (r + coneCellShift b a) = H r + ∑ i, (a i : ℝ) := by
  simp [coneCellShift, map_sum, map_smul, smul_eq_mul, hH]

end
#print axioms coneLatticeEquiv
#print axioms cell_height_bound
end KiwiLean.Wave1_1

