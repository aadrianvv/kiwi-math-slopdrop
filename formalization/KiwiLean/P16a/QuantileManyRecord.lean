module

public import KiwiLean.P16a.QuantileBox
public import KiwiLean.P16a.Pool

/-! Recording h distinct large primes once per integer suffices. The tuple
need not be sorted since each integer is assigned only one tuple. -/
@[expose] public section
namespace KiwiLean.P16a.QuantileMany
open Finset Real

variable {n h s R x u : ℕ} {A B : Finset ℕ} {X : ℝ} {p : ℕ → Fin h → ℕ}

structure Record (x u : ℕ) (p : Fin h → ℕ) (X : ℝ) : Prop where
  pos : 0 < u
  distinct : Function.Injective p
  prime : ∀ i, p i ∈ x.primeFactors
  large : ∀ i, X < (p i:ℝ)
  value : u * (∏ i, p i) = x

lemma record (hx : 0 < x) (hp : h ≤ (x.primeFactors.filter (fun q : ℕ => X < (q:ℝ))).card) :
    ∃ (u : ℕ) (p : Fin h → ℕ), Record x u p X := by
  let S := x.primeFactors.filter (fun q : ℕ => X < (q:ℝ))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin h) (β := S)
    (by simpa [S] using hp)
  let p (i : Fin h) := (e i).val
  have he : Function.Injective p := fun _ _ he => e.injective (Subtype.ext he)
  have ht (i) : p i ∈ x.primeFactors ∧ X < (p i:ℝ) := mem_filter.mp (e i).property
  have hs : univ.image p ⊆ x.primeFactors := image_subset_iff.mpr fun i _ => (ht i).1
  have hd := (prod_dvd_prod_of_subset _ _ (fun z : ℕ => z) hs).trans (Nat.prod_primeFactors_dvd x)
  rw [prod_image he.injOn] at hd
  refine ⟨_,p,?_,he,fun i => (ht i).1,fun i => (ht i).2,Nat.div_mul_cancel hd⟩
  exact Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ (Nat.div_mul_cancel hd)) hx

lemma Record.factors {q : Fin h → ℕ} (ht : Record x u q X) (hx : x ≠ 0) :
    x.primeFactors = u.primeFactors ∪ univ.image q := by
  have he : ∀ z ∈ univ.image q, z.Prime := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact Nat.prime_of_mem_primeFactors (ht.prime i)
  have hs := primeFactors_pool_prod he
  rw [prod_image ht.distinct.injOn] at hs
  have hn : (∏ i, q i) ≠ 0 := by
    intro hu
    exact hx (by rw [← ht.value,hu,mul_zero])
  rw [← ht.value,Nat.primeFactors_mul ht.pos.ne' hn,hs]

/-- Every tuple in the box is represented. Relative to one reference
tuple, each coordinate contributes at most s-1 additional primes. -/
theorem witness (hBA : B ⊆ A) (ht : ∀ x ∈ B, Record x u (p x) X)
    (hc : ∀ x ∈ A, x.primeFactors.card + h*(s-1) ≤ R)
    (hR : R < s^h) {T : Fin h → Finset ℕ}
    (hT : ∀ i, (T i).card = s) (hsub : Fintype.piFinset T ⊆ B.image p) :
    Witness A R := by
  let C := B.filter fun x => p x ∈ Fintype.piFinset T
  have hs : Fintype.piFinset T ⊆ C.image p := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub hz)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩
  have hcard : R+1 ≤ C.card := by
    have hu := (card_le_card hs).trans card_image_le
    rw [Fintype.card_piFinset] at hu
    exact (show R+1 ≤ s^h from hR).trans (by simpa [hT] using hu)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < C.card by omega)
  have hrT := Fintype.mem_piFinset.mp (mem_filter.mp hr).2
  let D (i : Fin h) := (T i).erase (p r i)
  have hd : (univ.biUnion D).card ≤ h*(s-1) := by
    conv_rhs => rw [← Fintype.card_fin h,← card_univ]
    exact card_biUnion_le_card_mul _ _ _ fun i _ =>
      by rw [show D i = _ from rfl,card_erase_of_mem (hrT i),hT]
  have hCB : C ⊆ B := filter_subset _ _
  have hx₀ (x) (hx : x ∈ C) : x ≠ 0 := by
    have t := ht x (hCB hx)
    rw [← t.value]
    exact mul_ne_zero t.pos.ne' (prod_ne_zero_iff.mpr fun i _ =>
      (Nat.prime_of_mem_primeFactors (t.prime i)).ne_zero)
  have hsmall : C.biUnion Nat.primeFactors ⊆ r.primeFactors ∪ univ.biUnion D := by
    refine biUnion_subset.mpr fun x hx => ?_
    rw [(ht x (hCB hx)).factors (hx₀ x hx),(ht r (hCB hr)).factors (hx₀ r hr)]
    refine union_subset ((subset_union_left).trans subset_union_left) ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    by_cases he : p x i = p r i
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨i,hi,he.symm⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_erase.mpr
      ⟨he,Fintype.mem_piFinset.mp (mem_filter.mp hx).2 i⟩⟩)
  obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hcard
  refine witness_iff.mpr ⟨Z,hZ.trans (hCB.trans hBA),hz,?_⟩
  apply le_trans (card_le_card ((biUnion_subset_biUnion_of_subset_left _ hZ).trans hsmall))
  exact (card_union_le _ _).trans ((Nat.add_le_add_left hd _).trans (hc r (hBA (hCB hr))))

end KiwiLean.P16a.QuantileMany
