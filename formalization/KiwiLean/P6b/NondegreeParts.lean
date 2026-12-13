import KiwiLean.P6b.ThresholdBox

/-! P6b §3: closed nondegree versus the masses of classes with few
neighbors. Nonadjacency includes the vertex itself, as in P6a. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V I : Type} [Fintype V]

def neighborsFor (G : SimpleGraph V) (c : V → I) (u : V) (i : I) :=
  (colorPart c i).filter (fun y ↦ G.Adj u y)

def neighborMass (G : SimpleGraph V) (c : V → I) (u : V) (i : I) : ℝ :=
  ((neighborsFor G c u i).card:ℝ) / Fintype.card V

/-- All missing neighbors outside a proposed class, which need not
coincide with the vertex's present class. -/
def outsideMiss (G : SimpleGraph V) (c : V → I) (u : V) (i : I) :=
  univ.filter (fun y ↦ i ≠ c y ∧ ¬G.Adj u y)

@[simp] theorem mem_neighborsFor {G : SimpleGraph V} {c : V → I} {u y : V} {i : I} :
    y ∈ neighborsFor G c u i ↔ c y = i ∧ G.Adj u y := by
  simp [neighborsFor,colorPart]

@[simp] theorem mem_outsideMiss {G : SimpleGraph V} {c : V → I} {u y : V} {i : I} :
    y ∈ outsideMiss G c u i ↔ i ≠ c y ∧ ¬G.Adj u y := by
  simp [outsideMiss]

private theorem class_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → I) (u : V) (i : I) :
    (colorPart c i).card = (neighborsFor G c u i).card +
      (((univ : Finset V).filter (fun y ↦ ¬G.Adj u y)).filter (fun y ↦ c y = i)).card := by
  have he : neighborsFor G c u i = (colorPart c i).filter (fun y ↦ G.Adj u y) := by
    ext y
    simp [colorPart]
  have hn : ((univ : Finset V).filter (fun y ↦ ¬G.Adj u y)).filter (fun y ↦ c y = i) =
      (colorPart c i).filter (fun y ↦ ¬G.Adj u y) := by
    ext y
    simp [colorPart,and_comm]
  rw [he,hn]
  exact (card_filter_add_card_filter_not (s := colorPart c i) (fun y ↦ G.Adj u y)).symm

/-- For J the classes with o(n) neighbors of u, passage to limits
gives the sum of their masses at most the limiting closed nondegree. -/
theorem partMass_le_nonadj (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → I) (u : V) (J : Finset I) :
    (∑ i ∈ J, partMass c i) ≤ nonadjFrac G u + ∑ i ∈ J, neighborMass G c u i := by
  let B := (univ : Finset V).filter (fun y ↦ ¬G.Adj u y)
  have hc : (∑ i ∈ J, (colorPart c i).card) ≤
      B.card + ∑ i ∈ J, (neighborsFor G c u i).card := by
    simp_rw [class_split G c u]
    rw [sum_add_distrib,add_comm]
    have ht : (∑ i ∈ J, (B.filter (fun y ↦ c y = i)).card) ≤ B.card :=
      (Finset.sum_card_fiberwise_eq_card_filter B J c).trans_le (card_filter_le _ _)
    exact Nat.add_le_add_right ht _
  have hr : (∑ i ∈ J, ((colorPart c i).card:ℝ)) ≤
      (B.card:ℝ) + ∑ i ∈ J, ((neighborsFor G c u i).card:ℝ) := by
    exact_mod_cast hc
  unfold nonadjFrac TightLaw.absent
  rw [sum_boole]
  change (∑ i ∈ J, ((colorPart c i).card:ℝ) / Fintype.card V) ≤
    (B.card:ℝ) / Fintype.card V + ∑ i ∈ J, ((neighborsFor G c u i).card:ℝ) / Fintype.card V
  simp only [div_eq_mul_inv,← sum_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

/-- Equality of limiting class mass and nondegree, together with few
neighbors in that class, forces few missing neighbors outside it. -/
theorem outsideMiss_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → I) (u : V) (i : I) :
    ((outsideMiss G c u i).card:ℝ) / Fintype.card V =
      nonadjFrac G u + neighborMass G c u i - partMass c i := by
  let B := (univ : Finset V).filter (fun y ↦ ¬G.Adj u y)
  have he : B.filter (fun y ↦ ¬c y = i) = outsideMiss G c u i := by
    ext y
    simp only [B,mem_filter,mem_univ,true_and,mem_outsideMiss]
    exact ⟨fun h ↦ ⟨Ne.symm h.2,h.1⟩,fun h ↦ ⟨h.2,Ne.symm h.1⟩⟩
  have hc : (outsideMiss G c u i).card + (colorPart c i).card =
      B.card + (neighborsFor G c u i).card := by
    have hh := card_filter_add_card_filter_not (s := B) (fun y ↦ c y = i)
    rw [he] at hh
    have hp : (colorPart c i).card =
        (neighborsFor G c u i).card + (B.filter (fun y ↦ c y = i)).card :=
      class_split G c u i
    omega
  have hr : ((outsideMiss G c u i).card:ℝ) + (colorPart c i).card =
      (B.card:ℝ) + (neighborsFor G c u i).card := by exact_mod_cast hc
  unfold nonadjFrac TightLaw.absent
  rw [sum_boole]
  change ((outsideMiss G c u i).card:ℝ) / Fintype.card V =
    (B.card:ℝ) / Fintype.card V + ((neighborsFor G c u i).card:ℝ) / Fintype.card V -
      ((colorPart c i).card:ℝ) / Fintype.card V
  rw [eq_sub_iff_add_eq,← add_div,← add_div,hr]

theorem crossMiss_eq (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → I) (u : V) :
    ((crossMiss G c u).card:ℝ) / Fintype.card V =
      nonadjFrac G u + neighborMass G c u (c u) - partMass c (c u) :=
  outsideMiss_eq G c u (c u)

#print axioms partMass_le_nonadj
#print axioms outsideMiss_eq
end
end KiwiLean.P6b
