module
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic

/-! A finite convex family witnessing a lower bound for a quantitative Helly number. -/
@[expose] public section
namespace KiwiLean.Wave2_6

/-- The defining upper-bound property of the quantitative Helly number for
points represented by an embedding. The empty subfamily imposes no constraints. -/
def IsHellyBound {Z E : Type} [AddCommMonoid E] [Module ℝ E] (f : Z → E) (k t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : ι → Set E), (∀ i, Convex ℝ (A i)) →
    {z | ∀ i, f z ∈ A i}.encard = k →
      ∃ S : Finset ι, S.card ≤ t ∧ {z | ∀ i ∈ S, f z ∈ A i}.encard = k

/-- Remove one extreme point for each member of the family. Every omitted
member restores its extreme point in addition to the common nonvertices. -/
theorem card_le_hellyBound {Z E : Type} [AddCommGroup E] [Module ℝ E]
    {f : Z → E} (hf : Function.Injective f) {P : Set E} (hP : Convex ℝ P)
    (V X : Finset Z) (hne : V.Nonempty) (hd : Disjoint V X)
    (he : ∀ v ∈ V, f v ∈ P.extremePoints ℝ)
    (hl : ∀ z, f z ∈ P ↔ z ∈ V ∨ z ∈ X)
    {t : ℕ} (h : IsHellyBound f X.card t) : V.card ≤ t := by
  classical
  let A (v : V) := P \ {f v.val}
  have hA (v : V) : Convex ℝ (A v) :=
    (hP.mem_extremePoints_iff_convex_sdiff.mp (he _ v.property)).2
  have hX (x : Z) (hx : x ∈ X) (i : V) : f x ∈ A i := by
    refine ⟨(hl _).2 (Or.inr hx), ?_⟩
    exact fun hxi => (Finset.disjoint_left.mp hd i.property) (hf hxi ▸ hx)
  have hfull : {z | ∀ i, f z ∈ A i} = (X : Set Z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := hne
      rcases (hl x).mp (hx ⟨v,hv⟩).1 with hm | hm
      · exact False.elim ((hx ⟨x,hm⟩).2 rfl)
      · exact hm
    · exact hX x
  obtain ⟨S,hS,hcard⟩ := h V A hA (by rw [hfull]; simp)
  have hall : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro v
    by_contra hv
    have hsub : ((insert v.val (X : Set Z))) ⊆ {z | ∀ i ∈ S, f z ∈ A i} := by
      intro x hx i hi
      rcases hx with rfl | hx
      · exact ⟨(he _ v.property).1, fun heq => hv (show v ∈ S from (show v = i from Subtype.ext (hf heq)) ▸ hi)⟩
      · exact hX x hx i
    have hc := Set.encard_le_encard hsub
    rw [hcard, Set.encard_insert_of_notMem (Finset.disjoint_left.mp hd v.property),
      Set.encard_coe_eq_coe_finsetCard] at hc
    have hc' : X.card + 1 ≤ X.card := by exact_mod_cast hc
    exact Nat.not_succ_le_self X.card hc'
  simpa [hall] using hS

/-- A lattice point of the hull is nonextreme exactly when it is one of
the listed extra points. The statement excludes all other lattice points. -/
theorem nonvertex_lattice_set {Z E : Type} [AddCommGroup E] [Module ℝ E]
    {f : Z → E} (hf : Function.Injective f) {P : Set E} (V X : Finset Z)
    (hd : Disjoint V X) (he : P.extremePoints ℝ = f '' (V : Set Z))
    (hl : ∀ z, f z ∈ P ↔ z ∈ V ∨ z ∈ X) :
    {z | f z ∈ P ∧ f z ∉ P.extremePoints ℝ} = (X : Set Z) := by
  ext z
  simp only [Set.mem_ofPred_eq, he, hf.mem_set_image, Finset.mem_coe, hl]
  exact ⟨fun ⟨hm, hn⟩ => hm.resolve_left hn,
    fun hx => ⟨Or.inr hx, fun hv => Finset.disjoint_left.mp hd hv hx⟩⟩

#print axioms card_le_hellyBound
end KiwiLean.Wave2_6
