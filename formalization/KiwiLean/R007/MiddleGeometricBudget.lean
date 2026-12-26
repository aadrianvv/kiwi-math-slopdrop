import KiwiLean.R007.ShellGeometry
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.MeasureTheory.Measure.Real
/-! An actual shell, not separate independent intervals: the two sides of the
midpoint cover all witnesses in a finite real horizon; no measurability of
the test at an uncountable set of candidate locations is necessary. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Finset

def deepWitness {Ω : Type*} (T : ℝ) (k : ℕ) (H : ℝ → Ω → Prop) : Set Ω :=
  {w | ∃ t∈Icc 0 T, k ≤ ⌊endDepth T t⌋₊ ∧ H t w}

def shellStart (T : ℝ) (j : ℕ) (right : Bool) : ℝ :=
  if right then T-shellBase T j-1 else shellBase T j

theorem shellStart_valid {T : ℝ} (ht:1≤T) (j:ℕ) (b:Bool):
    0≤shellStart T j b ∧ shellStart T j b+1≤T := by
  obtain ⟨hl,hr⟩:=shell_base_good ht j
  cases b <;> simp only [shellStart,Bool.false_eq_true,↓reduceIte] <;> constructor <;> linarith

theorem middle_geometric_budget {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    {T q C:ℝ} {k:ℕ} (_ht:1≤T) (hq:0≤q) (hq1:q<1) (hc:0≤C)
    (H:ℝ→Ω→Prop) (E:ℕ→Bool→Set Ω)
    (cover:∀ j≥k,∀ b:Bool,∀ t∈Icc 0 T, ⌊endDepth T t⌋₊=j →
      t∈Icc (shellStart T j b) (shellStart T j b+1) → ∀ w,H t w→w∈E j b)
    (price:∀ j≥k,∀b,μ.real (E j b)≤C*q^j):
    μ.real (deepWitness T k H) ≤ 2*C*q^k/(1-q) := by
  classical
  let I:=Finset.Ico k (⌊T⌋₊+1)
  have incl:deepWitness T k H ⊆ ⋃ j∈I, E j false ∪ E j true:=by
    rintro w ⟨t,xt,jk,h⟩
    let j:=⌊endDepth T t⌋₊
    have ji:j∈I:=Finset.mem_Ico.mpr ⟨jk,Nat.lt_succ_of_le (Nat.floor_mono (endDepth_mem xt).2)⟩
    refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨ji,?_⟩⟩
    rcases le_total t (T-t) with l|r
    · exact Or.inl (cover j jk false t xt rfl (by simpa [shellStart] using shell_left xt l (show ⌊endDepth T t⌋₊=j from rfl)) w h)
    · exact Or.inr (cover j jk true t xt rfl (by simpa [shellStart] using shell_right xt r (show ⌊endDepth T t⌋₊=j from rfl)) w h)
  calc
    _ ≤ μ.real (⋃ j∈I,E j false∪E j true):=measureReal_mono incl (measure_ne_top μ _)
    _ ≤ ∑ j∈I,μ.real (E j false∪E j true):=measureReal_biUnion_finset_le I _
    _ ≤ ∑ j∈I,(2*C)*q^j:=by
      apply Finset.sum_le_sum
      intro j hj
      have jk:= (Finset.mem_Ico.mp hj).1
      exact (measureReal_union_le ..).trans (by linarith [price j jk false, price j jk true])
    _ = (2*C)*∑ j∈I,q^j:=(Finset.mul_sum ..).symm
    _ ≤ (2*C)*(q^k/(1-q)):=mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq hq1) (by linarith)
    _ = _:=by ring
#print axioms middle_geometric_budget
end KiwiLean.R007.Gaussian
