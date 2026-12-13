module

public import KiwiLean.P5a.ClockGrid

/-! Balanced sparse dyadic refinement of a selected family of blocks.
A strict ancestor and its immediate neighbors split. Other nodes remain
leaves, ensuring adjacent blocks have comparable widths. -/
@[expose] public section
namespace KiwiLean.P5a.SparseGrid

open ClockGrid Finset

variable {i j m d : ℕ} {r : ℤ} {p : ClockNode i} {q : ClockNode j}

/-- Zero-based spatial position, from left to right. -/
def index : {j : ℕ} → ClockNode j → ℕ
  | 0, _ => 0
  | _+1, p => 2 * index (clockParent p) + (p 0).toNat

@[simp] theorem index_child (p : ClockNode i) (b : Bool) :
    index (clockChild p b) = 2 * index p + b.toNat := by
  rw [index, clockParent_child]
  simp [clockChild, Fin.consEquiv]

theorem index_parent (p : ClockNode (i+1)) : index (clockParent p) = index p / 2 := by
  rw [index.eq_2]
  cases p 0 <;> simp [Bool.toNat]; omega

theorem index_lt (p : ClockNode i) : index p < 2^i := by
  induction i with
  | zero => simp [index]
  | succ i ih =>
    have hp := ih (clockParent p)
    rw [index.eq_2, pow_succ]
    cases p 0 <;> simp [Bool.toNat] <;> omega

theorem index_injective (i : ℕ) : Function.Injective (index (j := i)) := by
  induction i with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ i ih =>
    intro p q he
    have hp := ih (show index (clockParent p) = index (clockParent q) by
      rw [index_parent, index_parent, he])
    have hb : p 0 = q 0 := by
      rw [index.eq_2, index.eq_2, hp] at he
      have ht := Nat.add_left_cancel he
      cases hp' : p 0 <;> cases hq' : q 0 <;> simp_all [Bool.toNat]
    exact (child_parent p).symm.trans (by rw [hp, hb, child_parent])

@[simp] theorem card_clockNode (i : ℕ) : Fintype.card (ClockNode i) = 2^i := by
  unfold ClockNode
  rw [Fintype.card_pi_const, Fintype.card_bool]

noncomputable def indexEquiv (j : ℕ) : ClockNode j ≃ Fin (2^j) :=
  Equiv.ofBijective (fun p => ⟨index p, index_lt p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ he => index_injective j (congrArg Fin.val he), by simp⟩)

@[simp] theorem indexEquiv_val (p : ClockNode i) : (indexEquiv i p).val = index p := rfl

theorem left_eq (r : ℤ) (hd : i ≤ d) (p : ClockNode i) :
    left r d p = r + index p * (width d i : ℤ) := by
  induction i with
  | zero => simp [left, index]
  | succ i ih =>
    rw [left, ih (by omega), width_split hd, index.eq_2]
    cases p 0 <;> simp [Bool.toNat] <;> ring

/-- At level j the ancestor of q has the index obtained by discarding
the last `m-j` binary digits. -/
def ancestor (j : ℕ) (q : ClockNode m) : ℕ := index q / 2^(m-j)

@[simp] theorem ancestor_self (q : ClockNode m) : ancestor m q = index q := by
  simp [ancestor]

theorem ancestor_step (hj : j < m) (q : ClockNode m) :
    ancestor j q = ancestor (j+1) q / 2 := by
  unfold ancestor
  rw [Nat.div_div_eq_div_mul, show m - j = m - (j + 1) + 1 by omega, pow_succ]

/-- Split all strict ancestors and their immediate neighbors. -/
def split (S : Finset (ClockNode m)) (p : ClockNode i) : Prop :=
  i < m ∧ ∃ q ∈ S, index p ≤ ancestor i q + 1 ∧ ancestor i q ≤ index p + 1

open Classical in
noncomputable def nodes (S : Finset (ClockNode m)) : (i : ℕ) → Finset (ClockNode i)
  | 0 => univ
  | _+1 => univ.filter fun p => split S (clockParent p)

open Classical in
noncomputable def leaves (S : Finset (ClockNode m)) (i : ℕ) : Finset (ClockNode i) :=
  (nodes S i).filter (fun p => ¬split S p)

variable {S : Finset (ClockNode m)}

@[simp] theorem root_mem (S : Finset (ClockNode m)) (p : ClockNode 0) : p ∈ nodes S 0 := by
  rw [nodes]; exact mem_univ _

@[simp] theorem mem_nodes {p : ClockNode (i+1)} :
    p ∈ nodes S (i+1) ↔ split S (clockParent p) := by simp [nodes]

@[simp] theorem mem_leaves : p ∈ leaves S i ↔ p ∈ nodes S i ∧ ¬split S p := by simp [leaves]

theorem split_parent {p : ClockNode (i+1)} (h : split S p) : split S (clockParent p) := by
  obtain ⟨hi, t, ht, h₁, h₂⟩ := h
  refine ⟨by omega, t, ht, ?_⟩
  rw [index_parent, ancestor_step (by omega)]
  omega

theorem split_mem (h : split S p) : p ∈ nodes S i := by
  cases i with
  | zero => exact root_mem _ _
  | succ i => exact mem_nodes.mpr (split_parent h)

theorem parent_mem {p : ClockNode (i+1)} (hp : p ∈ nodes S (i+1)) :
    clockParent p ∈ nodes S i := split_mem (mem_nodes.mp hp)

theorem child_mem (h : split S p) (b : Bool) : clockChild p b ∈ nodes S (i+1) := by
  simpa using h

theorem node_depth (hp : p ∈ nodes S i) : i ≤ m := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => exact (mem_nodes.mp hp).1

theorem selected_leaf {p : ClockNode m} (hp : p ∈ S) : p ∈ leaves S m := by
  refine mem_leaves.mpr ⟨?_, fun h => lt_irrefl m h.1⟩
  cases m with
  | zero => exact root_mem _ _
  | succ m =>
    refine mem_nodes.mpr ⟨Nat.lt_succ_self _, p, hp, ?_⟩
    rw [ancestor_step (Nat.lt_succ_self _), ancestor_self, index_parent]
    omega

/-- At most six children per selected ancestor, even before identifying
overlaps between neighboring pairs. -/
theorem card_nodes (hS : S.Nonempty) (j : ℕ) :
    (nodes S j).card ≤ min (2^j) (6*S.card) := by
  refine le_min ((card_le_univ _).trans_eq (card_clockNode _)) ?_
  cases j with
  | zero =>
    have he := (card_le_univ (nodes S 0)).trans_eq (card_clockNode _)
    have ht := card_pos.mpr hS
    omega
  | succ j =>
    let T (q : ClockNode m) := Icc (2 * ancestor j q - 2) (2 * ancestor j q + 3)
    have hT (q : ClockNode m) : (T q).card ≤ 6 := by
      unfold T; rw [Nat.card_Icc]
      omega
    have hsub : (nodes S (j+1)).image index ⊆ S.biUnion T := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨_, q, hq, h₁, h₂⟩ := mem_nodes.mp hp
      rw [index_parent] at h₁ h₂
      exact mem_biUnion.mpr ⟨q, hq, mem_Icc.mpr (by omega)⟩
    rw [← card_image_of_injective _ (index_injective (j+1))]
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    exact (sum_le_sum (s := S) fun q _ => hT q).trans_eq (by simp [Nat.mul_comm])

end KiwiLean.P5a.SparseGrid
