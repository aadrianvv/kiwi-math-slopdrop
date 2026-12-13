module

public import KiwiLean.P5a.Adaptive
public import KiwiLean.P5a.Query

/-! Adaptive sign choices for the nested tents. A band can be trimmed to
a predetermined number of ranks. This makes its size independent of the
rounding of the current profile. -/
@[expose] public section
namespace KiwiLean.P5a.Query
open MeasureTheory ProbabilityTheory Real Finset

abbrev History := Finset (ℕ × ℕ)
abbrev Grid := ℕ × ℕ

def signs (s : History) : Signs := fun j l => decide ((j,l) ∈ s)

/-- One query per cell, enumerated in nondecreasing scale order. -/
structure Schedule (k m n : ℕ) (δ : ℝ) (size : ℕ → ℕ) where
  level : ℕ → ℕ
  label : ℕ → ℕ
  mono : Monotone level
  unique : Function.Injective (fun i => (level i,label i))
  read : (i : ℕ) → History → (Fin (size i) ↪ Grid)
  inside : ∀ i < n, ∀ s j,
    let p := read i s j
    p.1 < k ∧ 0 < p.2 ∧ p.2 ≤ 2*m ∧
      band (signs s) m δ (level i) (label i) (((p.1:ℝ)+1)/k) p.2

namespace Schedule

variable {k m n a : ℕ} {δ : ℝ} {size : ℕ → ℕ} (S : Schedule k m n δ size)

noncomputable def plan : QueryPlan Grid History size where
  start := ∅
  band := S.read
  update i s z := if 0 < bandSum (size i) z then insert (S.level i,S.label i) s else s

theorem earlier {i j : ℕ} (hij : i ≤ j) (x : Grid → ℕ)
    (r : ℕ) (hr : r < S.level i) (l : ℕ) :
    signs (S.plan.run i x) r l = signs (S.plan.run j x) r l := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have hne : (r,l) ≠ (S.level j,S.label j) := fun he =>
      (hr.trans_le (S.mono hj)).ne (congrArg Prod.fst he)
    rw [ih,QueryPlan.run]
    change _ = signs (if 0 < _ then insert (S.level j,S.label j) _ else _) r l
    split <;> simp [signs,hne]

theorem inside_final {i j : ℕ} (hi : i < n) (hij : i ≤ j) (x : Grid → ℕ)
    {p : Grid} (hp : p ∈ S.plan.cells i x) :
    p.1 < k ∧ 0 < p.2 ∧ p.2 ≤ 2*m ∧
      band (signs (S.plan.run j x)) m δ (S.level i) (S.label i) (((p.1:ℝ)+1)/k) p.2 := by
  obtain ⟨u,rfl⟩ := hp
  obtain ⟨h₁,h₂,h₃,hb⟩ := S.inside i hi (S.plan.run i x) u
  exact ⟨h₁,h₂,h₃,(band_congr (S.earlier hij x)).mp hb⟩

theorem disjoint (hm : 0 < m) (hd : 0 < δ) : S.plan.DisjointUpTo n := by
  intro x i j hij hj
  refine Set.disjoint_left.mpr fun p hi hj' => ?_
  have h₁ := (S.inside_final (hij.trans hj) hij.le x hi).2.2.2
  have h₂ := (S.inside_final hj le_rfl x hj').2.2.2
  obtain ⟨he,hf⟩ := h₁.unique h₂ (Nat.cast_pos.mpr hm) hd
  exact hij.ne (S.unique (Prod.ext he hf))

/-- The recorded bit is precisely the sign of the observed sum, and
no later decision changes it. -/
theorem recorded {i j : ℕ} (hij : i < j) (x : Grid → ℕ) :
    signs (S.plan.run j x) (S.level i) (S.label i) = true ↔
      0 < bandSum (size i) (fun u => x (S.read i (S.plan.run i x) u)) := by
  have prior (r : ℕ) (hr : r ≤ i) : (S.level i,S.label i) ∉ S.plan.run r x := by
    induction r with
    | zero => exact notMem_empty _
    | succ r ih =>
      have hne : (S.level i,S.label i) ≠ (S.level r,S.label r) := fun he =>
        (Nat.ne_of_gt hr) (S.unique he)
      rw [QueryPlan.run]
      change _ ∉ if 0 < _ then insert (S.level r,S.label r) _ else _
      split <;> simp [hne, ih (by omega)]
  induction j, hij using Nat.le_induction with
  | base =>
    rw [QueryPlan.run]
    change signs (if 0 < bandSum (size i) (fun u => x (S.read i (S.plan.run i x) u))
      then insert (S.level i,S.label i) (S.plan.run i x) else S.plan.run i x) _ _ = true ↔ _
    split <;> simp_all only [signs, decide_eq_true_eq,mem_insert,true_or,prior i le_rfl]
  | succ j hj ih =>
    have hne : (S.level i,S.label i) ≠ (S.level j,S.label j) := fun he =>
      (Nat.ne_of_lt hj) (S.unique he)
    refine Iff.trans ?_ ih
    rw [QueryPlan.run]
    change signs (if 0 < _ then insert (S.level j,S.label j) _ else _) _ _ = true ↔ _
    split <;> simp [signs,hne]

end Schedule
end KiwiLean.P5a.Query
