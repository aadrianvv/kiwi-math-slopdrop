import KiwiLean.R398.CriticalHarris

/-! Harris positive association for a finite collection of literal
site events, with overlapping supports allowed. -/
namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators
noncomputable section

def eventFamily {ι : Type*} (s : Finset ι) (E : ι → Set Config) : Set Config :=
  {ω | ∀ i ∈ s, ω ∈ E i}

theorem eventFamily_local {ι : Type*} {W : Set Site} {E : ι → Set Config}
    (loc : ∀ i, SiteLocal W (E i)) (s : Finset ι) : SiteLocal W (eventFamily s E) := by
  intro ω ν he
  exact ⟨fun h i hi => (loc i he).mp (h i hi),fun h i hi => (loc i he).mpr (h i hi)⟩

theorem eventFamily_upper {ι : Type*} {E : ι → Set Config}
    (ord : ∀ i, IsUpperSet (E i)) (s : Finset ι) : IsUpperSet (eventFamily s E) := by
  intro ω ν he ho i hi
  exact ord i he (ho i hi)

theorem critical_harris_family {ι : Type*} {W : Set Site} (fin : W.Finite)
    {E : ι → Set Config} (loc : ∀ i, SiteLocal W (E i))
    (ord : ∀ i, IsUpperSet (E i)) (s : Finset ι) :
    (∏ i ∈ s, (siteLaw critical).real (E i)) ≤
      (siteLaw critical).real (eventFamily s E) := by
  induction s using Finset.induction_on with
  | empty => simp [eventFamily,probReal_univ]
  | @insert i s hi ih =>
    have eq : eventFamily (insert i s) E = E i ∩ eventFamily s E := by
      ext ω
      simp only [eventFamily,mem_ofPred_eq,Finset.mem_insert,forall_eq_or_imp,mem_inter_iff]
    rw [eq,Finset.prod_insert hi]
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans
      (critical_harris fin fin (ord i) (eventFamily_upper ord s) (loc i) (eventFamily_local loc s))

theorem critical_harris_iInter {ι : Type*} [Fintype ι] {W : Set Site} (fin : W.Finite)
    {E : ι → Set Config} (loc : ∀ i, SiteLocal W (E i)) (ord : ∀ i, IsUpperSet (E i)) :
    (∏ i, (siteLaw critical).real (E i)) ≤ (siteLaw critical).real (⋂ i,E i) := by
  have eq : eventFamily Finset.univ E = ⋂ i,E i := by
    ext ω
    simp [eventFamily]
  rw [← eq]
  exact critical_harris_family fin loc ord Finset.univ

#print axioms critical_harris_iInter

end
end KiwiLean.R398.Arm

