import KiwiLean.R404.MonotoneSwap
import KiwiLean.R404.FiniteBernoulliRusso
import KiwiLean.R404.Dec23ArmPriceReads
import KiwiLean.R398.Dec23CriticalColorReversal
import KiwiLean.R404.TriangularCylinderBK

/-! The interchange bound on duplicate Bernoulli boards gives BK with
an extra decreasing event on the original board. On a board paired
with its complement, it gives the increasing-event case of Reimer's
inequality at density one half. -/
noncomputable section
namespace KiwiLean.R404.MonotoneSwap
open Set MeasureTheory Function KiwiLean.R398.Arm
open scoped Classical

variable {α : Type*} [Fintype α] {A B C : Set (α → Bool)}

private theorem product_weight (p : ℝ) (i : α) (x : Sample α) :
    colorWeight p (trade i x).1 * colorWeight p (trade i x).2 =
      colorWeight p x.1 * colorWeight p x.2 := by
  unfold colorWeight
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases eq : j = i
  · simp [eq,trade,mul_comm]
  simp [trade,eq]

private theorem product_cost (p : Icc (0:ℝ) 1) (A B : Set (α → Bool)) :
    eventWeight (fun x : Sample α => colorWeight (p:ℝ) x.1 * colorWeight (p:ℝ) x.2)
      (A ×ˢ B) = (finiteColorLaw p).real A * (finiteColorLaw p).real B := by
  rw [finiteColorLaw_real_as_weight,finiteColorLaw_real_as_weight]
  unfold eventWeight
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx,hy]

theorem finite_from_pair (p : Icc (0:ℝ) 1) (ha : IncreasingColors A) (hb : DownwardColors B)
    (hc : IncreasingColors C) :
    (finiteColorLaw p).real (disjointColorOccurrence A C ∩ B) ≤
      (finiteColorLaw p).real (A ∩ B) * (finiteColorLaw p).real C := by
  let w := fun x : Sample α => colorWeight (p:ℝ) x.1 * colorWeight (p:ℝ) x.2
  have pos (x : Sample α) : 0 ≤ w x := mul_nonneg
    (colorWeight_nonneg p.2.1 p.2.2 _) (colorWeight_nonneg p.2.1 p.2.2 _)
  have pay := stages (fun x : Sample α => x) w pos
    (fun i => ⟨(trade_inv i).toPerm _,fun x => ⟨rfl,product_weight _ _ _⟩⟩) ha hb hc
  change eventWeight w ((disjointColorOccurrence A C ∩ B) ×ˢ univ) ≤ eventWeight w ((A ∩ B) ×ˢ C) at pay
  unfold w at pay
  rwa [product_cost p,product_cost p,probReal_univ,mul_one] at pay

theorem finite_from_complement (ha : IncreasingColors A) (hc : IncreasingColors C) :
    (finiteColorLaw critical).real (disjointColorOccurrence A C) ≤
      (finiteColorLaw critical).real (A ∩ ((fun x i => !(x i)) ⁻¹' C)) := by
  let X := fun x : α → Bool => (x,fun i => !(x i))
  let w := colorWeight (α:=α) (critical:ℝ)
  have pos (x : α → Bool) : 0 ≤ w x := colorWeight_nonneg critical.2.1 critical.2.2 _
  have swaps (i : α) : ∃ e : Equiv.Perm (α → Bool), ∀ x,
      X (e x) = trade i (X x) ∧ w (e x) = w x := by
    refine ⟨flipEquiv i,?_⟩
    intro x
    constructor
    · change X (flipAt i x) = _
      refine Prod.ext rfl ?_
      funext j
      by_cases eq : j = i
      · simp [eq,flipAt,X,trade]
      simp [flipAt,X,trade,eq]
    apply Finset.prod_congr rfl
    intro j _
    change boolWeight (1/2) _ = boolWeight (1/2) _
    cases h : flipEquiv i x j <;> cases k : x j <;> norm_num [h,k,boolWeight]
  have pay := stages X w pos swaps ha (B:=univ) (fun _ _ _ _ => trivial) hc
  rw [inter_univ,inter_univ] at pay
  rw [finiteColorLaw_real_as_weight,finiteColorLaw_real_as_weight]
  have left : X ⁻¹' (disjointColorOccurrence A C ×ˢ univ) = disjointColorOccurrence A C := by
    ext x; simp [X]
  rw [left] at pay
  exact pay

end KiwiLean.R404.MonotoneSwap

namespace KiwiLean.R404.Triangular
open Set MeasureTheory Function KiwiLean.R398.Arm Pivotal MonotoneSwap
open scoped Classical


/-- Restricting iid spins to a finite set gives its finite product law. -/
private theorem window_price (p : Icc (0:ℝ) 1) {D : Set Site} [Fintype D]
    (E : Set (D → Bool)) :
    (finiteColorLaw p).real E = (siteLaw p).real (readColors D ⁻¹' E) :=
  ((measurePreserving_readColors D p).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet).symm

private theorem window_event (p : Icc (0:ℝ) 1) {D : Set Site} [Fintype D]
    {A : Set Config} (rd : ReadsSites D A) :
    (finiteColorLaw p).real (fillBits D ⁻¹' A) = (siteLaw p).real A := by
  rw [window_price]
  exact congrArg (siteLaw p).real rd.preimage.symm

private theorem filled_order {U : Set Site} {x y : U → Bool} (h : colorBelow x y) :
    colorBelow (fillBits U x) (fillBits U y) := by
  intro i hi
  by_cases mem : i ∈ U
  · simp only [fillBits,dite_eq_left mem] at hi ⊢
    exact h _ hi
  simpa only [fillBits,dite_eq_right mem] using hi

private theorem disjoint_read {U : Set Site} {A C : Set Config}
    (a : ReadsColors U A) (c : ReadsColors U C) :
    ∀ {ω : Config}, ω ∈ disjointColorOccurrence A C →
      readColors U ω ∈ disjointColorOccurrence (fillBits U ⁻¹' A) (fillBits U ⁻¹' C) := by
    intro ω yes
    obtain ⟨W,V,dis,f,g⟩ := yes
    refine ⟨_,_,dis.preimage Subtype.val,?_,?_⟩
    · intro y agree
      exact (a (ω:=patchWindowColors U y ω) (ω':=fillBits U y)
        (by intro i hi; simp [patchWindowColors,fillBits,hi])).mp (f (patchWindowColors_eqOn agree))
    intro y agree
    exact (c (ω:=patchWindowColors U y ω) (ω':=fillBits U y)
      (by intro i hi; simp [patchWindowColors,fillBits,hi])).mp (g (patchWindowColors_eqOn agree))

theorem siteLaw_BK_decreasing (p : Icc (0:ℝ) 1) {U : Set Site} (fin : U.Finite)
    {A B C : Set Config} (a : ReadsColors U A) (b : ReadsColors U B) (c : ReadsColors U C)
    (ha : IncreasingColors A) (hb : DownwardColors B) (hc : IncreasingColors C) :
    (siteLaw p).real (disjointColorOccurrence A C ∩ B) ≤
      (siteLaw p).real (A ∩ B) * (siteLaw p).real C := by
  let : Fintype U := fin.fintype
  have sub : disjointColorOccurrence A C ∩ B ⊆ readColors U ⁻¹'
      (disjointColorOccurrence (fillBits U ⁻¹' A) (fillBits U ⁻¹' C) ∩ (fillBits U ⁻¹' B)) := by
    intro ω h
    exact ⟨disjoint_read a c h.1,(b (ω:=ω) (ω':=fillBits U (readColors U ω))
      (by intro i hi; simp [fillBits,readColors,hi])).mp h.2⟩
  apply (measureReal_mono sub).trans
  rw [←window_price p]
  apply (finite_from_pair p (A:=fillBits U ⁻¹' A) (B:=fillBits U ⁻¹' B) (C:=fillBits U ⁻¹' C)
    (fun _ _ h up => ha h (filled_order up))
    (fun _ _ h down => hb h (filled_order down)) (fun _ _ h up => hc h (filled_order up))).trans_eq
  exact congrArg₂ (· * ·) (window_event p
    (show ReadsSites U (A ∩ B) from fun _ _ he =>
      and_congr (a (fun {_} hx => he _ hx)) (b (fun {_} hx => he _ hx))))
    (window_event p (show ReadsSites U C from fun _ _ he => c (fun {_} hx => he _ hx)))

theorem siteLaw_BK_complement {U : Set Site} (fin : U.Finite)
    {A C : Set Config} (a : ReadsColors U A) (c : ReadsColors U C)
    (ha : IncreasingColors A) (hc : IncreasingColors C) :
    (siteLaw critical).real (disjointColorOccurrence A C) ≤
      (siteLaw critical).real (A ∩ (KiwiLean.R398.flipColors ⁻¹' C)) := by
  let : Fintype U := fin.fintype
  have sub : disjointColorOccurrence A C ⊆ readColors U ⁻¹'
      disjointColorOccurrence (fillBits U ⁻¹' A) (fillBits U ⁻¹' C) :=
    fun _ h => disjoint_read a c h
  apply (measureReal_mono sub).trans
  rw [←window_price critical]
  apply (finite_from_complement (A:=fillBits U ⁻¹' A) (C:=fillBits U ⁻¹' C)
    (fun _ _ h up => ha h (filled_order up)) (fun _ _ h up => hc h (filled_order up))).trans_eq
  rw [window_price]
  congr 1
  ext ω
  exact and_congr (a (ω:=fillBits U (readColors U ω)) (ω':=ω)
    (by intro i hi; simp [fillBits,readColors,hi]))
    (c (ω:=fillBits U (fun x => !(readColors U ω x))) (ω':=KiwiLean.R398.flipColors ω)
    (by intro i hi; simp [fillBits,readColors,KiwiLean.R398.flipColors,hi]))

#print axioms siteLaw_BK_complement
#print axioms siteLaw_BK_decreasing
end KiwiLean.R404.Triangular
