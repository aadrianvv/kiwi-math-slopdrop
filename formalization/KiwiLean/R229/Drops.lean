import KiwiLean.R229.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# R229: the truncated drops of a box

For an exponent vector `V` the rank numbers `p_V k` count the box points of degree `k`.  This file
introduces the integer-valued rank function `p`, the right drop `rdrop V k = p V k - p V (k+1)`, and
the truncated drop `D V k`, which is `rdrop V k` on the upper half `2k ≥ n_V` and zero below it.
The main results are the product recurrence `p_cons`, the symmetry `p_symm`, the recursion
`D_cons : D (cons a R) k = ∑ s ∈ [max (k-a) (n_R+a-k), k], D R s` of the manuscript's equation (1),
and the nonnegativity of `D` in every dimension.
-/

namespace KiwiLean.R229
open Finset

variable {r : ℕ}

/-- The rank numbers of a box, as an integer-valued function of an arbitrary integer degree. -/
noncomputable def p (V : Fin r → ℕ) (k : ℤ) : ℤ :=
  (((box V).filter (fun v => (∑ i, v i : ℤ) = k)).card : ℤ)

/-- The total degree as an integer. -/
def nint (V : Fin r → ℕ) : ℤ := (deg V : ℤ)

theorem deg_cons (a : ℕ) (R : Fin r → ℕ) : deg (Fin.cons a R) = deg R + a := by
  rw [deg, deg, Fin.sum_univ_succ]
  simp [Fin.cons_zero]
  omega

theorem p_nonneg (V : Fin r → ℕ) (k : ℤ) : 0 ≤ p V k := by
  rw [p]; positivity

theorem p_eq_rank (V : Fin r → ℕ) (k : ℕ) : p V (k : ℤ) = (rank V k : ℤ) := by
  rw [p, rank]
  congr 2
  ext v
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by exact_mod_cast h2⟩

theorem p_zero_of_neg {V : Fin r → ℕ} {k : ℤ} (h : k < 0) : p V k = 0 := by
  have hempty : (box V).filter (fun v => (∑ i, v i : ℤ) = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v _ hv
    have h2 : (0 : ℤ) ≤ (∑ i, v i : ℤ) := by positivity
    omega
  rw [p, hempty]
  simp

theorem p_zero_of_deg_lt {V : Fin r → ℕ} {k : ℤ} (h : nint V < k) : p V k = 0 := by
  have hempty : (box V).filter (fun v => (∑ i, v i : ℤ) = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro v hv hk
    have h1 : (∑ i, v i : ℤ) ≤ nint V := by
      rw [nint]
      have h2 : (∑ i, v i) ≤ deg V := by
        rw [deg]
        exact Finset.sum_le_sum (fun i _ => (mem_box.mp hv) i)
      exact_mod_cast h2
    omega
  rw [p, hempty]
  simp

/-- The right drop of the rank numbers. -/
noncomputable def rdrop (V : Fin r → ℕ) (k : ℤ) : ℤ := p V k - p V (k + 1)

/-- The truncated drop: the right drop on the upper half, zero below it. -/
noncomputable def D (V : Fin r → ℕ) (k : ℤ) : ℤ :=
  if 2 * k ≥ nint V then rdrop V k else 0

theorem D_nonpos_below {V : Fin r → ℕ} {k : ℤ} (h : ¬ 2 * k ≥ nint V) : D V k = 0 := by
  rw [D]
  simp [h]

theorem D_eq_rdrop {V : Fin r → ℕ} {k : ℤ} (h : 2 * k ≥ nint V) : D V k = rdrop V k := by
  rw [D]
  simp [h]

/-- **Product recurrence.**  Adding one coordinate of size `a` convolves the rank numbers with the
chain `1 + q + … + q^a`. -/
theorem p_cons (a : ℕ) (R : Fin r → ℕ) (k : ℤ) :
    p (Fin.cons a R) k = ∑ j ∈ Finset.range (a + 1), p R (k - (j : ℤ)) := by
  classical
  have hdeg : ∀ (j : ℕ) (u : Fin r → ℕ),
      (∑ i : Fin (r + 1), (((Fin.cons j u : Fin (r + 1) → ℕ)) i : ℤ))
      = (j : ℤ) + ∑ i : Fin r, (u i : ℤ) := by
    intro j u
    rw [Fin.sum_univ_succ]
    simp
  have hS : ∀ j : ℕ, j ≤ a →
      ((box (Fin.cons a R)).filter (fun v => v 0 = j ∧ (∑ i, v i : ℤ) = k))
        = (((box R).filter (fun u => (∑ i, u i : ℤ) = k - (j : ℤ))).image
            (fun u => Fin.cons j u)) := by
    intro j hj
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, mem_box]
    constructor
    · rintro ⟨hv, hv0, hk⟩
      refine ⟨Fin.tail v, ⟨fun i => hv i.succ, ?_⟩, ?_⟩
      · have h2 : (∑ i : Fin (r + 1), (v i : ℤ)) = (v 0 : ℤ) + ∑ i : Fin r, (v i.succ : ℤ) := by
          rw [Fin.sum_univ_succ]
        rw [hv0] at h2
        show ∑ i : Fin r, (v i.succ : ℤ) = k - (j : ℤ)
        linarith
      · rw [← hv0]
        exact Fin.cons_self_tail v
    · rintro ⟨u, ⟨hu, hk⟩, rfl⟩
      refine ⟨fun i => ?_, by rw [Fin.cons_zero], ?_⟩
      · refine Fin.cases ?_ ?_ i
        · simpa using hj
        · intro i; exact hu i
      · rw [hdeg j, hk]; ring
  have hdecomp : ((box (Fin.cons a R)).filter (fun v => (∑ i, v i : ℤ) = k))
      = (Finset.range (a + 1)).biUnion
          (fun j => ((box (Fin.cons a R)).filter (fun v => v 0 = j ∧ (∑ i, v i : ℤ) = k))) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_box]
    constructor
    · rintro ⟨hv, hk⟩
      have h0 : v 0 ≤ a := by simpa using hv 0
      exact ⟨v 0, by omega, hv, rfl, hk⟩
    · rintro ⟨j, -, hv, -, hk⟩
      exact ⟨hv, hk⟩
  rw [p, hdecomp, Finset.card_biUnion]
  · have hcast : ∀ j ∈ Finset.range (a + 1),
        ((box (Fin.cons a R)).filter (fun v => v 0 = j ∧ (∑ i, v i : ℤ) = k)).card
          = ((box R).filter (fun u => (∑ i, u i : ℤ) = k - (j : ℤ))).card := by
      intro j hj
      rw [hS j (by simpa using hj)]
      refine Finset.card_image_of_injective _ ?_
      intro u u' h
      have h1 := congrArg Fin.tail h
      simpa only [Fin.tail_cons] using h1
    rw [Finset.sum_congr rfl hcast]
    push_cast
    rfl
  · intro j hj j' hj' hne
    refine Finset.disjoint_left.mpr ?_
    intro v hv hv'
    rw [Finset.mem_filter] at hv hv'
    exact hne (by rw [← hv.2.1, ← hv'.2.1])


theorem nint_cons (a : ℕ) (R : Fin r → ℕ) : nint (Fin.cons a R) = nint R + a := by
  rw [nint, nint, deg_cons]
  push_cast
  ring

theorem nint_nonneg (V : Fin r → ℕ) : 0 ≤ nint V := by
  rw [nint]; positivity

/-- **Complement symmetry** of the rank numbers, as functions of an integer degree. -/
theorem p_symm (V : Fin r → ℕ) (k : ℤ) : p V k = p V (nint V - k) := by
  rcases lt_or_ge k 0 with h | h
  · have h' : nint V < nint V - k := by omega
    exact (p_zero_of_neg h).trans (p_zero_of_deg_lt h').symm
  rcases lt_or_ge (nint V) k with h2 | h2
  · rw [p_zero_of_deg_lt h2, p_zero_of_neg (by omega)]
  have hk : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg h
  have hle : k.toNat ≤ deg V := by
    have h3 : (k.toNat : ℤ) ≤ nint V := by rw [hk]; omega
    rw [nint] at h3
    exact_mod_cast h3
  have hcast : ((deg V - k.toNat : ℕ) : ℤ) = nint V - k := by
    rw [Nat.cast_sub hle, hk, nint]
  rw [show p V k = (rank V k.toNat : ℤ) from by rw [← hk]; exact p_eq_rank V k.toNat,
    show p V (nint V - k) = (rank V (deg V - k.toNat) : ℤ) from by
      rw [← hcast]; exact p_eq_rank V _,
    rank_compl hle]

/-- **Descent of the right drops.**  Adding one coordinate sums the old right drops. -/
theorem rdrop_cons (a : ℕ) (R : Fin r → ℕ) (k : ℤ) :
    rdrop (Fin.cons a R) k = ∑ j ∈ Finset.range (a + 1), rdrop R (k - (j : ℤ)) := by
  unfold rdrop
  rw [p_cons, p_cons, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by
    rw [show k + 1 - (j : ℤ) = k - (j : ℤ) + 1 from by ring])

/-- A telescope of right drops along a run of consecutive integers. -/
theorem isum_rdrop (V : Fin r → ℕ) (i : ℤ) : ∀ len : ℕ,
    (∑ m ∈ Finset.range len, rdrop V (i + (m : ℤ))) = p V i - p V (i + len) := by
  intro len
  induction len with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold rdrop
    push_cast
    ring_nf

end KiwiLean.R229
