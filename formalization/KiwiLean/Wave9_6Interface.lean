module

public import KiwiLean.Wave9_6Transfer
public import Mathlib.Data.Rat.Cast.Order

public section
namespace KiwiLean.Wave9_6
open Finset
/-- A loopless reduced walk with the colour of every traversed edge, and a
matching of cluster pairs indexed by designated traversals. -/
structure MarkedOddWalk {I : Type*} [DecidableEq I] (red : I → I → Option (Fin 3)) (k : ℕ) where
  pos : 3 ≤ k
  odd : k % 2 = 1
  vertex : Fin k → I
  colour : Fin k → Fin 3
  step : ∀ i, red (vertex i) (vertex (finRotate k i)) = some (colour i)
  changes : (univ.filter fun i => colour i ≠ colour (finRotate k i)).card ≤ 2
  marks : Finset (Fin k)
  separate : ∀ i ∈ marks, ∀ j ∈ marks, i ≠ j →
    Disjoint ({vertex i,vertex (finRotate k i)} : Finset I) {vertex j,vertex (finRotate k j)}

/-- Uniform reduced graph statement consumed by the upper-bound transfer.
The error in three times the marked matching size is at most r/h. -/
@[expose] def ReducedWalkTheorem : Prop :=
  ∀ h : ℕ, 0 < h → ∃ (δ : ℝ) (l : ℕ) (B : ℕ → ℕ), 0 < δ ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I] (red : I → I → Option (Fin 3)),
    (∀ i j, red i j = red j i) → (∀ i, red i i = none) → l ≤ Fintype.card I →
    ((univ.offDiag.filter fun p : I×I => red p.1 p.2 = none).card : ℝ) ≤ δ*(Fintype.card I)^2 →
    ∃ k ≤ B (Fintype.card I), ∃ W : MarkedOddWalk red k,
      Fintype.card I ≤ 3*W.marks.card + Fintype.card I / h

private theorem rat_uniform_of_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℚ} {A B : Finset V} (h : G.IsUniform (ε : ℝ) A B) : G.IsUniform ε A B := by
  intro S hs T ht hS hT
  have hp := h hs ht (by exact_mod_cast hS) (by exact_mod_cast hT)
  exact_mod_cast hp

/-- Transport a marked odd walk on cluster labels to an actual cycle. The
capacity bound depends only on cluster size, number of marks and scaffold size. -/
theorem cycle_from_cluster_witness {I V : Type*} [DecidableEq I] [DecidableEq V] [Nonempty V]
    (col : V → V → Fin 3) (sym : ∀ x y, col x y = col y x)
    (A : I → Finset V) (ad : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (red : I → I → Option (Fin 3)) (diag : ∀ i, red i i = none)
    {k m e : ℕ} (W : MarkedOddWalk red k) (ε : ℚ)
    (hm : ∀ i, (A i).card = m) (hsize : 64*(k+2*e+1)+2*e ≤ m)
    (hb : (m : ℚ)*ε ≤ e+1) (he : ε ≤ 1)
    (pairs : ∀ i j c, red i j = some c →
      (colourLayer col sym c).IsUniform (ε : ℝ) (A i) (A j) ∧
        (1:ℚ)/8 ≤ (colourLayer col sym c).edgeDensity (A i) (A j)-ε)
    (target : ℕ) (hmin : k ≤ target) (hmax : target ≤ k + 2*W.marks.card*(m-(k+9*e+9)))
    (odd : target%2 = 1) : HasFewChangeCycle col target := by
  have pair i := pairs _ _ _ (W.step i)
  apply exact_cycle_from_regular_walk W.pos col sym W.colour (A ∘ W.vertex) W.marks ε
    (fun i => hm _) hsize hb he (fun i => rat_uniform_of_real _ (pair i).1)
    (fun i => (pair i).2) W.changes
  · intro i _
    apply ad
    intro he
    have h := W.step i
    rw [he,diag] at h
    contradiction
  · intro i hi j hj hij
    have h := disjoint_left.mp (W.separate i hi j hj hij)
    have cross {u v} (hu : u ∈ ({W.vertex i,W.vertex (finRotate k i)} : Finset I))
        (hv : v ∈ ({W.vertex j,W.vertex (finRotate k j)} : Finset I)) : Disjoint (A u) (A v) :=
      ad u v (fun eq => h hu (eq ▸ hv))
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨cross (by simp) (by simp),cross (by simp) (by simp)⟩,
       disjoint_union_right.mpr ⟨cross (by simp) (by simp),cross (by simp) (by simp)⟩⟩
  · exact hmin
  · exact hmax
  · exact odd.trans W.odd.symm

end KiwiLean.Wave9_6
