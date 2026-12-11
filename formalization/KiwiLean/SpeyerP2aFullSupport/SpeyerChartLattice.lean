module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrthantReplay
public import KiwiLean.SpeyerP2aFullSupport.SpeyerChartCone

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped BigOperators MonoidAlgebra
variable {G I K : Type*} [CommGroup G] [Fintype I] [DecidableEq I] [Field K]

noncomputable def chartIndicator (e : G ≃* AxisGroup I) (T : Finset I) (x : G) : ℚ :=
  axisIndicator T (e x)

theorem chartStep (e : G ≃* AxisGroup I) (T : Finset I) {i : I} (hi : i ∉ T) :
    rootDifference (e.symm (axisGen i)) • chartIndicator e T = chartIndicator e (insert i T) := by
  funext x
  have H := congrFun (axis_step T hi) (e x)
  rw [rootDifference_apply] at H ⊢
  simpa only [chartIndicator,map_mul,map_inv,MulEquiv.apply_symm_apply] using H

theorem chartIndicator_all (e : G ≃* AxisGroup I) (T : Finset I) :
    (∏ i ∈ T,rootDifference (e.symm (axisGen i))) • chartIndicator e ∅ = chartIndicator e T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [Finset.prod_insert hi,mul_smul,ih,chartStep e T hi]

theorem chartIndicator_univ (e : G ≃* AxisGroup I) :
    chartIndicator e Finset.univ = deltaOne := by
  funext x
  unfold chartIndicator
  rw [axisIndicator_univ]
  by_cases h : x=1
  · simp [deltaOne,h]
  · have H : e x ≠ 1 := fun hh => h (e.injective (hh.trans e.map_one.symm))
    simp [deltaOne,h,H]

noncomputable def chartWitness (e : G ≃* AxisGroup I) (φ : ℚ[G] →+* K)
    (h : ∀ i, φ (rootDifference (e.symm (axisGen i))) ≠ 0) :
    EvalWitness etaLattice φ (chartIndicator e ∅) where
  den := ∏ i : I, rootDifference (e.symm (axisGen i))
  num := 1
  regular := by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => h i
  certificate := by
    rw [chartIndicator_all,chartIndicator_univ]
    change (deltaOne : G → ℚ) = (1 : ℚ[G]) • deltaOne
    rw [one_smul]

theorem chartWitness_value (e : G ≃* AxisGroup I) (φ : ℚ[G] →+* K)
    (h : ∀ i, φ (rootDifference (e.symm (axisGen i))) ≠ 0) :
    (chartWitness e φ h).value = (∏ i : I, φ (rootDifference (e.symm (axisGen i))))⁻¹ := by
  simp [EvalWitness.value,chartWitness,map_prod]

variable {n : ℕ}

abbrev RootLattice (n : ℕ) := Multiplicative (ZeroSumVec n ℤ)

def latticePrefixChart (s : FinOrder (n+1)) : RootLattice n ≃* AxisGroup (Fin n) where
  toFun x := Multiplicative.ofAdd (prefixChart s x.toAdd)
  invFun x := Multiplicative.ofAdd ((prefixChart s).symm x.toAdd)
  left_inv x := (prefixChart s).symm_apply_apply x.toAdd
  right_inv x := (prefixChart s).apply_symm_apply x.toAdd
  map_mul' x y := (prefixChart s).map_add x.toAdd y.toAdd

def latticeRoot (i j : Fin (n+1)) : RootLattice n :=
  Multiplicative.ofAdd (rootVector i j)

theorem latticeAxisRoot (s : FinOrder (n+1)) (k : Fin n) :
    (latticePrefixChart s).symm (axisGen k) = latticeRoot (s k.castSucc) (s k.succ) := by
  apply (latticePrefixChart s).injective
  rw [MulEquiv.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd (prefixChart_adjacent (K:=ℤ) s k).symm

def rootEmbed (n : ℕ) : Additive (RootLattice n) →+ RealZeroSum n :=
  intRealEmbed n

theorem chartIndicator_eq_geometric (s : FinOrder (n+1)) :
    chartIndicator (latticePrefixChart s) ∅ =
      polarLattice (rootEmbed n) (nonnegativeChart (realPrefixChart s)) := by
  funext x
  have H : (∀ i, if i ∈ (∅ : Finset (Fin n)) then ((latticePrefixChart s) x).toAdd i = 0 else
        0 ≤ ((latticePrefixChart s) x).toAdd i) ↔
      rootEmbed n (Additive.ofMul x) ∈ nonnegativeChart (realPrefixChart s) := by
    simp only [Finset.notMem_empty,ite_false]
    change (∀ i, 0 ≤ prefixChart (K:=ℤ) s x.toAdd i) ↔
      (∀ i, 0 ≤ realPrefixChart s (intRealEmbed n x.toAdd) i)
    simp only [prefixChart_agree]
    constructor <;> intro h i <;> exact_mod_cast h i
  simp only [Finset.notMem_empty,ite_false] at H
  unfold chartIndicator axisIndicator polarLattice indicator
  by_cases h : rootEmbed n (Additive.ofMul x) ∈ nonnegativeChart (realPrefixChart s)
  · simp [h,H.mpr h]
  · have h' : ¬ ∀ i, 0 ≤ ((latticePrefixChart s) x).toAdd i := fun hx => h (H.mp hx)
    simp [h,h']

theorem geometricOrthantWitness (s : FinOrder (n+1)) (φ : ℚ[RootLattice n] →+* K)
    (h : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0) :
    ∃ w : EvalWitness etaLattice φ
      (polarLattice (rootEmbed n) (nonnegativeChart (realPrefixChart s))),
      w.value = (∏ k : Fin n, φ (rootDifference (latticeRoot (s k.castSucc) (s k.succ))))⁻¹ := by
  have hr (k : Fin n) := h (s k.castSucc) (s k.succ)
    (fun h => Fin.castSucc_lt_succ.ne (s.injective h))
  have hr' (k : Fin n) : φ (rootDifference ((latticePrefixChart s).symm (axisGen k))) ≠ 0 :=
    (latticeAxisRoot s k).symm ▸ hr k
  exact ⟨(chartWitness (latticePrefixChart s) φ hr').congr (chartIndicator_eq_geometric s),
    by rw [EvalWitness.value_congr,chartWitness_value]; simp only [latticeAxisRoot]⟩

#print axioms geometricOrthantWitness
end KiwiLean.Speyer.Structure
