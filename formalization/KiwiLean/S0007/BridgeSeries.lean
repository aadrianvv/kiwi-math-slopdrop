import KiwiLean.S0007.ElectricalNetwork

/-! Exact series law for two arbitrary connected networks joined by one
bridge of any positive conductance. This computes old-pair resistances
from the actual composite Laplacian: within one side they stay fixed;
across the bridge its reciprocal conductance is added. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

private def joinC (A : Network V) (B : Network W) (p : V) (q : W) (k : ℝ) :
    V ⊕ W → V ⊕ W → ℝ
  | .inl i, .inl j => A.c i j
  | .inr i, .inr j => B.c i j
  | .inl i, .inr j => if i=p ∧ j=q then k else 0
  | .inr i, .inl j => if i=q ∧ j=p then k else 0

def bridgeJoin (A : Network V) (B : Network W) (p : V) (q : W) (k : ℝ) (hk : 0 < k) :
    Network (V ⊕ W) where
  c := joinC A B p q k
  nonneg := by
    rintro (i|i) (j|j)
    · exact A.nonneg _ _
    · change 0 ≤ (if _ then k else 0); split <;> first | exact hk.le | rfl
    · change 0 ≤ (if _ then k else 0); split <;> first | exact hk.le | rfl
    · exact B.nonneg _ _
  symm := by
    rintro (i|i) (j|j)
    · exact A.symm i j
    · simp [joinC,and_comm]
    · simp [joinC,and_comm]
    · exact B.symm i j
  connected := by
    apply Cut.pathIrreducible_cut
    let r := fun i j ↦ 0 < joinC A B p q k i j
    have left (i j : V) : Relation.ReflTransGen r (.inl i) (.inl j) :=
      Relation.ReflTransGen.lift Sum.inl (fun _ _ h ↦ h) i j
        (Cut.cutIrreducible_path A.c A.connected i j)
    have right (i j : W) : Relation.ReflTransGen r (.inr i) (.inr j) :=
      Relation.ReflTransGen.lift Sum.inr (fun _ _ h ↦ h) i j
        (Cut.cutIrreducible_path B.c B.connected i j)
    have cross : Relation.ReflTransGen r (.inl p) (.inr q) := .single (by simpa [r,joinC] using hk)
    have back : Relation.ReflTransGen r (.inr q) (.inl p) := .single (by simpa [r,joinC] using hk)
    rintro (i|i) (j|j)
    · exact left i j
    · exact ((left i p).trans cross).trans (right q j)
    · exact ((right i q).trans back).trans (left p j)
    · exact right i j

variable (A : Network V) (B : Network W) (p : V) (q : W) (k : ℝ) (hk : 0 < k)

lemma join_left_L (f : V ⊕ W → ℝ) (i : V) :
    Cut.fullL (bridgeJoin A B p q k hk).c f (.inl i) =
      Cut.fullL A.c (fun j ↦ f (.inl j)) i +
      Cut.cutDelta p i * (k*(f (.inl p)-f (.inr q))) := by
  unfold Cut.fullL
  rw [Fintype.sum_sum_type]
  congr 1
  by_cases hi : i=p
  · subst i; simp [bridgeJoin,joinC,Cut.cutDelta,ite_mul]
  · simp [bridgeJoin,joinC,Cut.cutDelta,hi]

lemma join_right_L (f : V ⊕ W → ℝ) (i : W) :
    Cut.fullL (bridgeJoin A B p q k hk).c f (.inr i) =
      Cut.fullL B.c (fun j ↦ f (.inr j)) i +
      Cut.cutDelta q i * (k*(f (.inr q)-f (.inl p))) := by
  unfold Cut.fullL
  rw [Fintype.sum_sum_type,add_comm]
  congr 1
  by_cases hi : i=q
  · subst i; simp [bridgeJoin,joinC,Cut.cutDelta,ite_mul]
  · simp [bridgeJoin,joinC,Cut.cutDelta,hi]

lemma resistance_of_unit_solution (N : Network V) (s t : V) (f : V → ℝ)
    (h : ∀ i, Cut.fullL N.c f i = Cut.cutDelta s i-Cut.cutDelta t i) :
    resistance N s t = f s-f t := by
  have he := voltage_pair N f s t
  simp_rw [h] at he
  rw [sum_injection, voltage_ground, sub_zero] at he
  exact he

private lemma laplacian_shift (N : Network V) (f : V → ℝ) (z : ℝ) (i : V) :
    Cut.fullL N.c (fun j ↦ f j+z) i = Cut.fullL N.c f i := by
  simp [Cut.fullL]

/-- Summing the left terminal resistance, bridge resistance, and right
terminal resistance is exact for every cross pair. -/
theorem join_resistance_cross (s : V) (t : W) :
    resistance (bridgeJoin A B p q k hk) (.inl s) (.inr t) =
       resistance A s p + 1/k + resistance B q t := by
  let L := voltage A s p
  let R := voltage B q t
  let C := 1/k + resistance B q t
  let f : V ⊕ W → ℝ := Sum.elim (fun i ↦ L i+C) R
  have hd : k*(f (.inl p)-f (.inr q)) = 1 := by
    change k*((voltage A s p p + (1/k+resistance B q t))-resistance B q t) = 1
    rw [voltage_ground]
    field_simp [hk.ne']
    ring
  have hd' : k*(f (.inr q)-f (.inl p)) = -1 := by linarith only [hd]
  have h := resistance_of_unit_solution (bridgeJoin A B p q k hk) (.inl s) (.inr t) f (by
    rintro (i|j)
    · rw [join_left_L,hd]
      change Cut.fullL A.c (fun i ↦ L i+C) i + _ = _
      rw [laplacian_shift]
      dsimp only [L]
      rw [voltage_laplacian]
      simp [Cut.cutDelta]
    · rw [join_right_L,hd']
      change Cut.fullL B.c (voltage B q t) j + _ = _
      rw [voltage_laplacian]
      simp [Cut.cutDelta]
      ring)
  change _ = (resistance A s p+C) - voltage B q t t at h
  rw [voltage_ground,sub_zero] at h
  rw [h]; dsimp only [C]; ring

/-- Attaching a connected network at a single bridge does not change any
resistance internal to the old component. -/
theorem join_resistance_left (s t : V) :
    resistance (bridgeJoin A B p q k hk) (.inl s) (.inl t) = resistance A s t := by
  let v := voltage A s t
  let f : V ⊕ W → ℝ := Sum.elim v (fun _ ↦ v p)
  have he : f (.inl p) = f (.inr q) := rfl
  have h := resistance_of_unit_solution (bridgeJoin A B p q k hk) (.inl s) (.inl t) f (by
    rintro (i|j)
    · rw [join_left_L,he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL A.c (voltage A s t) i = _
      rw [voltage_laplacian]; simp [Cut.cutDelta]
    · rw [join_right_L,← he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL B.c (fun _ ↦ v p) j = _
      simp [Cut.fullL,Cut.cutDelta])
  change _ = resistance A s t-voltage A s t t at h
  simpa only [voltage_ground,sub_zero] using h

theorem join_resistance_right (s t : W) :
    resistance (bridgeJoin A B p q k hk) (.inr s) (.inr t) = resistance B s t := by
  let v := voltage B s t
  let f : V ⊕ W → ℝ := Sum.elim (fun _ ↦ v q) v
  have he : f (.inl p) = f (.inr q) := rfl
  have h := resistance_of_unit_solution (bridgeJoin A B p q k hk) (.inr s) (.inr t) f (by
    rintro (i|j)
    · rw [join_left_L,he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL A.c (fun _ ↦ v q) i = _
      simp [Cut.fullL,Cut.cutDelta]
    · rw [join_right_L,← he,sub_self,mul_zero,mul_zero,add_zero]
      change Cut.fullL B.c (voltage B s t) j = _
      rw [voltage_laplacian]; simp [Cut.cutDelta])
  change _ = resistance B s t-voltage B s t t at h
  simpa only [voltage_ground,sub_zero] using h

#print axioms join_resistance_cross
#print axioms join_resistance_left
#print axioms join_resistance_right
end KiwiLean.S0007.Electrical
