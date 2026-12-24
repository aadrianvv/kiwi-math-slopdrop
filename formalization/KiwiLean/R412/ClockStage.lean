import KiwiLean.R412.StageMetric
import KiwiLean.R412.LocalBump
import KiwiLean.R412.SparsePartition

/-!
# R412: the complete one-level metric update

A stage includes all profile cells and all carrier colors. The
partitions of a carrier's path distance can be sampled on the entire
space, then restricted to each intersection. Unused colors simply
yield zero after tapering. Thus no extra choice of a partition inside
a previously random small set is required.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Threshold Shifts

structure Level (X T : Type*) where
  carriers : T → Finset X
  blocked : Finset X
  previous : PseudoMetricSpace X
  profile : PseudoMetricSpace X
  path : T → PseudoMetricSpace X

structure Colors (X T : Type*) (M : ℕ) where
  outer : Fin M → X → X
  inner : T → Fin M → X → X

abbrev Slot (X T : Type*) (M : ℕ) := T × Fin M × X × Fin M × X

namespace Level

variable {X T I : Type*} [Fintype X] {M : ℕ} (L : Level X T) (c : Colors X T M)

def valid (v α : ℝ) :=
  Partitions L.profile v M c.outer ∧ ∀ t, Partitions (L.path t) (α/2) M (c.inner t)

theorem colors_exist {v α : ℝ} (hv : 0 < v) (ha : 0 < α) {k : ℕ}
    (hk : 1 ≤ k) (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ c : Colors X T (4096*k), L.valid c v α := by
  obtain ⟨f,hf⟩ := exists_partitions L.profile hv hk hn
  choose g hg using fun t => exists_partitions (L.path t) (show 0 < α/2 by positivity) hk hn
  exact ⟨⟨f,g⟩,hf,hg⟩

def patch (t : T) (q : Fin M) (r : X) (p : Fin M) : Patch X X where
  carrier := L.carriers t
  region := univ.filter fun x => c.outer q x = r
  blocked := L.blocked
  color := c.inner t p
  metric := L.path t
  previous := L.previous
  profile := L.profile

variable (A : Family I X) (z : X)

def bump (θ B s : ℝ) (i : Slot X T M) : X → ℝ :=
  (L.patch c i.1 i.2.1 i.2.2.1 i.2.2.2.1).value A z θ B s i.2.2.2.2

def payable (K : ℝ) :=
  ∀ t, ∃ d : I → ℝ, (∀ i ∈ A.labels, 0 ≤ d i) ∧
    (∀ i ∈ A.labels, ∀ x ∈ A.points i, ∀ y ∈ A.points i, pdist (L.path t) x y ≤ d i) ∧
    ∑ i ∈ A.labels, A.mass i * d i ≤ 4*K

variable [Fintype T]

@[instance_reducible] def metric (θ B s : ℝ) : PseudoMetricSpace X :=
  update L.previous L.profile (L.bump c A z θ B s)

theorem controls (θ B s : ℝ) (x y : X) :
    let δ := L.metric c A z θ B s
    pdist L.previous x y ≤ pdist δ x y ∧
    pdist L.profile x y ≤ pdist δ x y ∧
    ∀ i, |L.bump c A z θ B s i x - L.bump c A z θ B s i y| ≤ pdist δ x y :=
  update_dominates _ _ _ _ _

theorem graph_step {θ s : ℝ} (hθ : 0 ≤ θ) (hs : 0 < s) (B : ℝ)
    {x y : X} (hp : pdist L.previous x y ≤ 1) (hq : pdist L.profile x y ≤ 1)
    (hd : ∀ t, pdist (L.path t) x y ≤ 1/s) :
    pdist (L.metric c A z θ B s) x y ≤ 1 := by
  apply (update_le _ _ _).mpr
  refine ⟨hp,hq,?_⟩
  rintro ⟨t,q,r,p,i⟩
  exact (L.patch c t q r p).graph_step A z hθ hs B i (hd t) hp hq

end Level

end KiwiLean.R412.Bump
