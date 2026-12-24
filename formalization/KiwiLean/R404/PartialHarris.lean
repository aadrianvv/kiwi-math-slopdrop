import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R404.Dec23ArmPriceReads

/-! Localized Harris inequality. When an event is increasing on the
support of another increasing cylinder, the two events are positively
correlated even if the first event has mixed colours elsewhere. -/

noncomputable section
namespace KiwiLean.R404.Triangular
open Set MeasureTheory Pivotal
open scoped Classical

/-- Adding open sites in T preserves A, with all other sites held fixed. -/
def IncreasingOnSites (T : Set Site) (A : Set Config) : Prop :=
  ∀ ⦃ω ν : Config⦄, ω ∈ A → colorBelow ν ω → EqOn ω ν Tᶜ → ν ∈ A

theorem siteLaw_partial_harris (p : Icc (0:ℝ) 1) {S T : Set Site} (fs : S.Finite) (ft : T.Finite)
    {A B : Set Config} (a : ReadsColors S A) (b : ReadsColors T B)
    (ia : IncreasingOnSites T A) (ib : IncreasingColors B) :
    (siteLaw p).real A * (siteLaw p).real B ≤ (siteLaw p).real (A ∩ B) := by
  let W := S \ T
  have fw : W.Finite := fs.subset sdiff_subset
  let : Fintype W := fw.fintype
  let μ := siteLaw p
  let atom := fun x : W → Bool => {ω : Config | readColors W ω = x}
  have local_atom (x : W → Bool) : ReadsColors W (atom x) := by
    intro ω ν he
    have eq : readColors W ω = readColors W ν := funext fun i => he i.property
    exact iff_of_eq (congrArg (· = x) eq)
  have part (E : Set Config) (em : MeasurableSet E) :
      μ.real E = ∑ x, μ.real (atom x ∩ E) := by
    have sep : Pairwise (Function.onFun Disjoint (fun x => atom x ∩ E)) := by
      intro x y ne
      apply Set.disjoint_left.mpr
      exact fun _ u v => ne (u.1.symm.trans v.1)
    have cover : (⋃ x, atom x ∩ E) = E := by
      ext ω
      exact ⟨fun h => by obtain ⟨_,_,mem⟩ := mem_iUnion.mp h; exact mem,
        fun h => mem_iUnion.mpr ⟨_,rfl,h⟩⟩
    exact (congrArg μ.real cover.symm).trans
      (measureReal_iUnion_fintype sep (fun x => ((local_atom x).measurableSet fw).inter em))
  let paste := fun (x : W → Bool) (ω : Config) (z : Site) =>
    if h : z ∈ W then x ⟨z,h⟩ else if z ∈ T then ω z else false
  let trial := fun x => paste x ⁻¹' A
  have reads (x : W → Bool) : ReadsColors T (trial x) := by
    intro ω ν eq
    have same : paste x ω = paste x ν := by
      ext z
      unfold paste
      split_ifs with h h'
      · rfl
      · exact eq h'
      · rfl
    exact iff_of_eq (congrArg (· ∈ A) same)
  have inc (x : W → Bool) : IncreasingColors (trial x) := by
    intro ν ω h up
    refine ia (ω:=paste x ω) (ν:=paste x ν) h ?_ ?_
    · intro z hz
      unfold paste at hz ⊢
      split_ifs at hz ⊢ <;> first | exact hz | exact up z hz
    · intro z hz
      simp only [paste,ite_eq_right (show z ∉ T from hz)]
  have same (x : W → Bool) : atom x ∩ A = atom x ∩ trial x := by
    ext ω
    apply and_congr_right
    intro h
    apply a
    intro z hz
    by_cases mem : z ∈ T
    · have off : z ∉ W := fun hw => hw.2 mem
      simp [paste,mem,off]
    · have on : z ∈ W := ⟨hz,mem⟩
      have q : readColors W ω = x := h
      rw [show paste x ω z = x ⟨z,on⟩ from dite_eq_left on, ← q]
      rfl
  have mul (x : W → Bool) {E : Set Config} (loc : ReadsColors T E) :
      μ.real (atom x ∩ E) = μ.real (atom x) * μ.real E :=
    measureReal_inter_of_reads p fw ft (Set.disjoint_left.mpr fun _ h h' => h.2 h')
      (fun _ _ h => local_atom x (fun {_} hz => h _ hz)) (fun _ _ h => loc (fun {_} hz => h _ hz))
  rw [part A (a.measurableSet fs),part (A ∩ B) ((a.measurableSet fs).inter (b.measurableSet ft)),
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  have both : ReadsColors T (trial x ∩ B) := fun {_ _} he => and_congr (reads x he) (b he)
  rw [← inter_assoc,same,mul x (reads x), inter_assoc,mul x both,mul_assoc]
  exact mul_le_mul_of_nonneg_left (siteLaw_finite_harris p ft ft (reads x) b (inc x) ib)
    measureReal_nonneg

#print axioms siteLaw_partial_harris
end KiwiLean.R404.Triangular
