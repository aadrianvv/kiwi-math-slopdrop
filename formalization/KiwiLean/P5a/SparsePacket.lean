module

public import KiwiLean.P5a.SparseReplay
public import KiwiLean.P5a.SparseSelection
public import KiwiLean.P5a.SparseScanCode

/-! # One binary description of both scans and the rounded weights

Use the sparse difference code for the selected nodes, together with two
residual count lists. Equal words yield exactly the same policy data,
even when the two encoders saw different real-valued density trees. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Finset Real SparseGrid

variable {m d : ℕ} {r : ℤ} {ρ c : ℝ} {D D' : ClockTree}
    {S T : Finset (ClockNode m)} {l l' : Records × Records}

noncomputable def rounded (ρ x : ℝ) :=
  (⌊x / ρ^(2/3:ℝ)⌋ : ℝ) * ρ^(2/3:ℝ)

noncomputable def weights (ρ : ℝ) (D : ClockTree) (S : Finset (ClockNode m))
    (p : ClockNode m) : ℝ :=
  if p ∈ S then clockWeight ρ (rounded ρ (D m p)) else 0

theorem weights_bound (hρ : 0 < ρ) (hD : ∀ j p, 0 ≤ D j p)
    (p : ClockNode m) (hp : p ∈ S) : |weights ρ D S p| ≤ 2 := by
  have hi : 0 ≤ ⌊D m p / ρ^(2/3:ℝ)⌋ := Int.floor_nonneg.mpr
    (div_nonneg (hD _ _) (by positivity))
  have hr : 0 ≤ rounded ρ (D m p) := mul_nonneg (by exact_mod_cast hi) (by positivity)
  have hw := clockWeight_bounds hρ hr
  rw [weights, ite_eq_left hp, abs_of_nonneg (zero_le_one.trans hw.1)]
  exact hw.2

noncomputable def estimates (ρ : ℝ) (D : ClockTree) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (i : ℕ) :=
  rounded ρ (D (label S r d i).1 (label S r d i).2)

noncomputable def recordCode (ρ c : ℝ) (D : ClockTree) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (l : Records) :=
  SparseScan.code (SparseScan.predict c (estimates ρ D S r d)) l

noncomputable def pack (ρ c : ℝ) (D : ClockTree) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (l : Records × Records) : List Bool :=
  PolicyCode.pair (describe ρ D S, PolicyCode.pair
    (recordCode ρ c D S r d l.1, recordCode ρ c D (children S) r d l.2))

def Fits (ρ : ℝ) (D : ClockTree) (S : Finset (ClockNode m)) (r : ℤ) (d : ℕ)
    (l : Records × Records) : Prop :=
  (∀ p, ⌊D 0 p / ρ^(2/3:ℝ)⌋ = 0) ∧
  l.1.length = (enumerate S r d).length ∧ l.2.length = (enumerate (children S) r d).length

theorem pack_recover (hv : Fits ρ D S r d l) (hv' : Fits ρ D' T r d l')
    (h : pack ρ c D S r d l = pack ρ c D' T r d l') :
    S = T ∧ weights ρ D S = weights ρ D' T ∧ l = l' := by
  have hh := PolicyCode.pair_injective h
  have hs : describe ρ D S = describe ρ D' T := congrArg Prod.fst hh
  have he := recovered_set hs
  subst T
  have hroot (p) : ⌊D 0 p / ρ^(2/3:ℝ)⌋ = ⌊D' 0 p / ρ^(2/3:ℝ)⌋ :=
    (hv.1 p).trans (hv'.1 p).symm
  have hr {j : ℕ} (hj : j ≤ m+1) {p : ClockNode j} (hp : p ∈ both S j) :
      rounded ρ (D j p) = rounded ρ (D' j p) := by
    unfold rounded
    rw [recovered_density hs hroot hj hp]
  refine ⟨rfl,?_,?_⟩
  · funext p
    by_cases hp : p ∈ S
    · have hnode : p ∈ both S m := mem_union.mpr (Or.inl (mem_leaves.mp (selected_leaf hp)).1)
      rw [weights, weights, hr (Nat.le_succ m) hnode]
    · simp [weights, hp]
  have hc := PolicyCode.pair_injective (congrArg Prod.snd hh)
  apply Prod.ext
  · apply SparseScan.recover (q := SparseScan.predict c (estimates ρ D S r d))
      (q' := SparseScan.predict c (estimates ρ D' S r d)) (congrArg Prod.fst hc)
    intro i hi
    rw [hv.2.1] at hi
    have hn := (mem_leaves.mp (label_mem hi)).1
    have hb : (label S r d i).2 ∈ both S (label S r d i).1 := mem_union.mpr (Or.inl hn)
    unfold SparseScan.predict estimates
    rw [hr ((node_depth hn).trans (Nat.le_succ _)) hb]
  · apply SparseScan.recover (q := SparseScan.predict c (estimates ρ D (children S) r d))
      (q' := SparseScan.predict c (estimates ρ D' (children S) r d)) (congrArg Prod.snd hc)
    intro i hi
    rw [hv.2.2] at hi
    have hn := (mem_leaves.mp (label_mem hi)).1
    have hb : (label (children S) r d i).2 ∈ both S (label (children S) r d i).1 :=
      mem_union.mpr (Or.inr hn)
    unfold SparseScan.predict estimates
    rw [hr (node_depth hn) hb]

/-- The selected set, its coefficients and the two record streams
are the only path data needed by the policy. -/
abbrev Packet (m : ℕ) := Finset (ClockNode m) × (ClockNode m → ℝ) × (Records × Records)

def Realizes (ρ c : ℝ) (r : ℤ) (d : ℕ) (u : List Bool) (P : Packet m) : Prop :=
  ∃ D : ClockTree, Fits ρ D P.1 r d P.2.2 ∧ P.2.1 = weights ρ D P.1 ∧
    pack ρ c D P.1 r d P.2.2 = u

noncomputable def unpack (m : ℕ) (ρ c : ℝ) (r : ℤ) (d : ℕ) (u : List Bool) : Packet m := by
  classical
  exact if h : ∃ P : Packet m, Realizes ρ c r d u P then Classical.choose h
    else (∅, fun _ => 0, [], [])

theorem unpack_pack (hv : Fits ρ D S r d l) (c : ℝ) :
    unpack m ρ c r d (pack ρ c D S r d l) = (S, weights ρ D S, l) := by
  have h : ∃ P : Packet m, Realizes ρ c r d (pack ρ c D S r d l) P :=
    ⟨(S, weights ρ D S, l), D, hv, rfl, rfl⟩
  rw [unpack, dite_eq_left h]
  obtain ⟨D',hv',ha,he⟩ := Classical.choose_spec h
  obtain ⟨hs,hw,hl⟩ := pack_recover hv' hv he
  exact Prod.ext hs (Prod.ext (ha.trans hw) hl)

theorem pack_length (ρ c : ℝ) (D : ClockTree) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (l : Records × Records) :
    ((pack ρ c D S r d l).length : ℝ) ≤
      2 + 5 * (describe ρ D S).length + 5 * (recordCode ρ c D S r d l.1).length +
        (recordCode ρ c D (children S) r d l.2).length := by
  have h₁ := PolicyCode.pair_length (recordCode ρ c D S r d l.1,
    recordCode ρ c D (children S) r d l.2)
  unfold pack
  exact (PolicyCode.pair_length (describe ρ D S, PolicyCode.pair
    (recordCode ρ c D S r d l.1, recordCode ρ c D (children S) r d l.2))).trans
    ((add_le_add_right h₁ _).trans_eq (by ring))

end KiwiLean.P5a.SparseReplay
