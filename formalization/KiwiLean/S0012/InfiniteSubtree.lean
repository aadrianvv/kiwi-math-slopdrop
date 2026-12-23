import KiwiLean.S0012.TreeReindex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-! Borel tests on an arbitrary locally finite rooted tree. Infinite trees
with leaves have at least one child carrying an infinite subtree. Thus
there is an isomorphism-invariant default outside the leafless law; no
artificial ray through zero-offspring vertices needs to be used. -/
namespace KiwiLean.S0012
open Set MeasureTheory
open scoped Classical
noncomputable section

def Reaches (T : Tree) (n : ℕ) := ∃ v : Address, v.length=n ∧ Legal T v
def InfiniteTree (T : Tree) := ∀ n, Reaches T n
def Leafless (T : Tree) := ∀ v, Legal T v → 0<T v

theorem measurableSet_reaches (n : ℕ) : MeasurableSet {T : Tree | Reaches T n} := by
  simp only [Reaches,ofPred_exists]
  apply MeasurableSet.iUnion; intro v
  by_cases h : v.length=n
  · simpa [h] using measurableSet_legal v
  · simp [h]

theorem measurableSet_infiniteTree : MeasurableSet {T : Tree | InfiniteTree T} := by
  simp only [InfiniteTree,ofPred_forall]; exact MeasurableSet.iInter measurableSet_reaches

theorem measurableSet_leafless : MeasurableSet {T : Tree | Leafless T} := by
  simp only [Leafless,ofPred_forall]
  apply MeasurableSet.iInter; intro v
  have H := (measurableSet_legal v).compl.union (measurableSet_lt (measurable_const (a:=(0:ℕ))) (measurable_pi_apply v))
  convert H using 1
  ext T; simp [imp_iff_not_or]

theorem legal_take (T : Tree) (v : Address) (h : Legal T v) (k : ℕ) : Legal T (v.take k) := by
  induction v generalizing T k with
  | nil => simp
  | cons i w ih =>
    cases k with
    | zero => simp
    | succ k => exact ⟨h.1,ih _ h.2 k⟩

theorem reaches_anti {T : Tree} {m n : ℕ} (hmn : m ≤ n) (h : Reaches T n) : Reaches T m := by
  obtain ⟨v,hv,hl⟩ := h
  exact ⟨v.take m,by simp [List.length_take,hv,hmn],legal_take T v hl m⟩

theorem reaches_succ_iff (T : Tree) (n : ℕ) : Reaches T (n+1) ↔ ∃ i<T [], Reaches (below T [i]) n := by
  constructor
  · rintro ⟨v,hv,hl⟩
    cases v with
    | nil => simp at hv
    | cons i w => exact ⟨i,hl.1,w,by simpa using hv,hl.2⟩
  · rintro ⟨i,hi,w,hw,hl⟩; exact ⟨i::w,by simp [hw],hi,hl⟩

theorem infinite_has_infinite_child {T : Tree} (hT : InfiniteTree T) : ∃ i<T [], InfiniteTree (below T [i]) := by
  by_contra hn
  have hbad (i : ℕ) (hi : i<T []) : ∃ n, ¬ Reaches (below T [i]) n :=
    not_forall.mp (fun h => hn ⟨i,hi,h⟩)
  let bad (i : ℕ) := if hi : i<T [] then Nat.find (hbad i hi) else 0
  let n := (Finset.range (T [])).sup bad
  obtain ⟨i,hi,hh⟩ := (reaches_succ_iff T n).mp (hT (n+1))
  have he : bad i ≤ n := Finset.le_sup (f := bad) (Finset.mem_range.mpr hi)
  have hw : ¬Reaches (below T [i]) (bad i) := by simpa [bad,hi] using Nat.find_spec (hbad i hi)
  exact hw (reaches_anti he hh)

theorem leafless_below {T : Tree} (h : Leafless T) (v : Address) (hv : Legal T v) : Leafless (below T v) :=
  fun w hw => h (v++w) ((legal_append T v w).mpr ⟨hv,hw⟩)

theorem leafless_infinite {T : Tree} (h : Leafless T) : InfiniteTree T := by
  intro n
  induction n generalizing T with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ n ih =>
    have he := h [] trivial
    exact (reaches_succ_iff T n).mpr ⟨0,he,ih (leafless_below h [0] ⟨he,trivial⟩)⟩

theorem infinite_iso {φ : Reindex} {T U : Tree} (hi : PresentsIso φ T U) : InfiniteTree T ↔ InfiniteTree U := by
  constructor
  · intro h n; obtain ⟨v,hv,hl⟩:=h n
    exact ⟨rename φ v,by simpa using hv,(legal_rename hi v).mp hl⟩
  · intro h n; obtain ⟨v,hv,hl⟩:=h n; obtain ⟨w,rfl⟩:=rename_surjective φ v
    exact ⟨w,by simpa using hv,(legal_rename hi w).mpr hl⟩

theorem leafless_iso {φ : Reindex} {T U : Tree} (hi : PresentsIso φ T U) : Leafless T ↔ Leafless U := by
  constructor
  · intro h v hv; obtain ⟨w,rfl⟩:=rename_surjective φ v
    have hl := (legal_rename hi w).mpr hv
    exact (hi w hl).1 ▸ h w hl
  · intro h w hw; exact (hi w hw).1.symm ▸ h (rename φ w) ((legal_rename hi w).mp hw)

#print axioms infinite_has_infinite_child
#print axioms leafless_iso
end
end KiwiLean.S0012
