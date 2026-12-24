import KiwiLean.R404.TriangularClockFaces
import KiwiLean.R404.TriangularArmGluing

/-!
# Finite exterior records and fresh continuation

On each coupled pair of successful records the very same interior
test determines both continuations. On an exceptional record it is
enough to have a necessary fresh inner arm. The product law then
computes the first probabilities and bounds the second ones.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Classical
noncomputable section

def Fresh (record test : Set Config) : Prop :=
  ∃ U V : Set Site, U.Finite ∧ V.Finite ∧ Disjoint U V ∧
    ReadsColors U record ∧ ReadsColors V test

theorem Fresh.factor {R J : Set Config} (h : Fresh R J) :
    chance (R ∩ J) = chance R * chance J := by
  obtain ⟨U,V,uf,vf,d,u,v⟩ := h
  exact Pivotal.measureReal_inter_of_reads critical uf vf d
    (fun _ _ he => u (fun _ hx => he _ hx)) (fun _ _ he => v (fun _ hx => he _ hx))

/-- The nonzero atoms of the explored exterior, conditional on the
outer test. The complete event is the single-site four-arm event. -/
structure Exposure (outer full : Set Config) where
  n : ℕ
  cell : Fin n → Set Config
  measurable : ∀ i, MeasurableSet (cell i)
  positive : ∀ i, 0 < chance (cell i)
  separate : Pairwise fun i j => Disjoint (cell i) (cell j)
  covers : (⋃ i, cell i) = outer
  included : full ⊆ outer
  full_meas : MeasurableSet full

namespace Exposure

variable {O F : Set Config} (E : Exposure O F)

def mass (i : Fin E.n) := chance (E.cell i) / chance O
def continuation (i : Fin E.n) := chance (E.cell i ∩ F) / chance (E.cell i)

theorem range (i : Fin E.n) : E.continuation i ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg measureReal_nonneg (E.positive i).le,
    (div_le_one (E.positive i)).mpr (measureReal_mono inter_subset_left)⟩

theorem average : (∑ i, E.mass i * E.continuation i) = chance F / chance O := by
  have pair : Pairwise fun i j => Disjoint (E.cell i ∩ F) (E.cell j ∩ F) :=
    fun _ _ h => (E.separate h).mono inter_subset_left inter_subset_left
  have partition : (⋃ i, E.cell i ∩ F) = F := by
    rw [← iUnion_inter,E.covers,inter_eq_right.mpr E.included]
  have summation : (∑ i, chance (E.cell i ∩ F)) = chance F := by
    unfold chance
    rw [← measureReal_iUnion_fintype pair (fun i => (E.measurable i).inter E.full_meas),partition]
  calc
    _ = ∑ i, chance (E.cell i ∩ F) / chance O := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold mass continuation
      rw [div_mul_div_comm,mul_comm (chance (E.cell i)),mul_div_mul_right _ _ (E.positive i).ne']
    _ = _ := by rw [← Finset.sum_div,summation]

theorem same (i : Fin E.n) {J : Set Config} (free : Fresh (E.cell i) J)
    (test : E.cell i ∩ F = E.cell i ∩ J) : E.continuation i = chance J := by
  unfold continuation
  rw [test,free.factor,mul_div_cancel_left₀ _ (E.positive i).ne']

theorem necessary (i : Fin E.n) {J : Set Config} (free : Fresh (E.cell i) J)
    (test : E.cell i ∩ F ⊆ J) : E.continuation i ≤ chance J := by
  refine (div_le_iff₀ (E.positive i)).mpr ?_
  rw [mul_comm,← free.factor]
  exact measureReal_mono (subset_inter inter_subset_left test)

end Exposure

/-- Finite coupling with both pushforward laws specified. The
identities for every scalar test are the two marginal identities. -/
structure Pairing {O F V G : Set Config} (X : Exposure O F) (Y : Exposure V G) where
  n : ℕ
  left : Fin n → Fin X.n
  right : Fin n → Fin Y.n
  μ : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ μ i
  prob : ∑ i, μ i = 1
  leftLaw : ∀ f : Fin X.n → ℝ, (∑ i, μ i*f (left i)) = ∑ i, X.mass i*f i
  rightLaw : ∀ f : Fin Y.n → ℝ, (∑ i, μ i*f (right i)) = ∑ i, Y.mass i*f i

/-- Equality of remaining geometry on success. A common necessary
test suffices on failure, e.g. arms to a smaller concentric square. -/
def FaceRecords (O F V G : Set Config) (η K : ℝ) : Prop :=
  ∃ (X : Exposure O F) (Y : Exposure V G) (P : Pairing X Y)
    (bad : Finset (Fin P.n)),
    (∑ i ∈ bad, P.μ i) ≤ η ∧
    (∀ i, i ∉ bad → ∃ J : Set Config,
      Fresh (X.cell (P.left i)) J ∧ Fresh (Y.cell (P.right i)) J ∧
      X.cell (P.left i) ∩ F = X.cell (P.left i) ∩ J ∧
      Y.cell (P.right i) ∩ G = Y.cell (P.right i) ∩ J) ∧
    (∀ i ∈ bad, ∃ J : Set Config,
      Fresh (X.cell (P.left i)) J ∧ Fresh (Y.cell (P.right i)) J ∧
      X.cell (P.left i) ∩ F ⊆ J ∧ Y.cell (P.right i) ∩ G ⊆ J ∧
      chance J ≤ K*(chance F / chance O))

theorem FaceRecords.coupling {O F V G : Set Config} {η K : ℝ}
    (h : FaceRecords O F V G η K) :
    FaceCoupling (chance F / chance O) (chance G / chance V) η K := by
  obtain ⟨X,Y,P,bad,small,success,failure⟩ := h
  refine ⟨P.n,P.μ,(fun i => X.continuation (P.left i)),(fun i => Y.continuation (P.right i)),
    bad,P.nonneg,P.prob,(fun _ => ⟨X.range _,Y.range _⟩),
    (P.leftLaw X.continuation).trans X.average,(P.rightLaw Y.continuation).trans Y.average,?_,small,?_⟩
  · intro i hi
    obtain ⟨J,fx,fy,eq,eq'⟩ := success i hi
    exact (X.same _ fx eq).trans (Y.same _ fy eq').symm
  intro i hi
  obtain ⟨J,fx,fy,s,t,cap⟩ := failure i hi
  exact ⟨(X.necessary _ fx s).trans cap,(Y.necessary _ fy t).trans cap⟩

end
end KiwiLean.R404.Triangular.Clock
