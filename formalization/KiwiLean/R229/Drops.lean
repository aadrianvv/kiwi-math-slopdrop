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

/-- Telescoping consecutive differences. -/
theorem telescope (F : ℤ → ℤ) (a : ℕ) (k : ℤ) :
    (∑ j ∈ Finset.range (a + 1), (F (k - (j : ℤ)) - F (k - (j : ℤ) + 1)))
      = F (k - (a : ℤ)) - F (k + 1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : k - ((n + 1 : ℕ) : ℤ) + 1 = k - ((n : ℕ) : ℤ) := by push_cast; ring
    rw [hstep]
    ring

/-- The rank numbers convolve with a chain, so the right drops add up. -/
theorem rdrop_cons_eq (a : ℕ) (R : Fin r → ℕ) (k : ℤ) :
    rdrop (Fin.cons a R) k = p R (k - (a : ℤ)) - p R (k + 1) := by
  rw [rdrop_cons]
  exact telescope (p R) a k

/-- In the upper half the truncated drop of `cons a R` is a telescoped rank difference. -/
theorem D_cons_high (a : ℕ) (R : Fin r → ℕ) {k : ℤ} (hk : 2 * k ≥ nint (Fin.cons a R)) :
    D (Fin.cons a R) k = p R (k - (a : ℤ)) - p R (k + 1) := by
  rw [D_eq_rdrop hk, rdrop_cons_eq]

/-- The lower limit `max (k - a) (n_V - k)` of the drop recursion. -/
def lo (a : ℕ) (R : Fin r → ℕ) (k : ℤ) : ℤ :=
  max (k - (a : ℤ)) (nint (Fin.cons a R) - k)

theorem lo_le (a : ℕ) (R : Fin r → ℕ) (k : ℤ) (hk : 2 * k ≥ nint (Fin.cons a R)) :
    lo a R k ≤ k := by
  refine max_le ?_ ?_
  · have : (0 : ℤ) ≤ (a : ℤ) := by positivity
    omega
  · omega

theorem lo_ge_half (a : ℕ) (R : Fin r → ℕ) (k : ℤ) (_hk : 2 * k ≥ nint (Fin.cons a R)) :
    2 * lo a R k ≥ nint R := by
  rcases le_total (k - (a : ℤ)) (nint (Fin.cons a R) - k) with h | h
  · have hl : lo a R k = nint (Fin.cons a R) - k := max_eq_right h
    have h2 : 2 * k ≤ nint (Fin.cons a R) + (a : ℤ) := by omega
    rw [nint_cons] at h2
    rw [hl, nint_cons]
    omega
  · have hl : lo a R k = k - (a : ℤ) := max_eq_left h
    have h2 : nint (Fin.cons a R) + (a : ℤ) ≤ 2 * k := by omega
    rw [nint_cons] at h2
    rw [hl]
    omega

theorem p_lo (a : ℕ) (R : Fin r → ℕ) (k : ℤ) : p R (lo a R k) = p R (k - (a : ℤ)) := by
  rcases le_total (k - (a : ℤ)) (nint (Fin.cons a R) - k) with h | h
  · have hl : lo a R k = nint (Fin.cons a R) - k := max_eq_right h
    rw [hl, nint_cons, p_symm R]
    congr 1
    ring
  · have hl : lo a R k = k - (a : ℤ) := max_eq_left h
    rw [hl]

/-- **The drop recursion.**  The truncated drops of `cons a R` are the truncated drops of `R` summed
over the interval `[max (k - a) (n_V - k), k]`. -/
theorem D_cons (a : ℕ) (R : Fin r → ℕ) (k : ℤ) :
    D (Fin.cons a R) k
      = ∑ m ∈ Finset.range ((k - lo a R k + 1).toNat), D R (lo a R k + (m : ℤ)) := by
  by_cases hk : 2 * k ≥ nint (Fin.cons a R)
  · have hlo : lo a R k ≤ k := lo_le a R k hk
    have hnonneg : (0 : ℤ) ≤ k - lo a R k + 1 := by omega
    have hlen : lo a R k + (((k - lo a R k + 1).toNat : ℕ) : ℤ) = k + 1 := by
      rw [Int.toNat_of_nonneg hnonneg]
      ring
    have hhalf : 2 * lo a R k ≥ nint R := lo_ge_half a R k hk
    have hD : ∀ m ∈ Finset.range ((k - lo a R k + 1).toNat),
        D R (lo a R k + (m : ℤ)) = rdrop R (lo a R k + (m : ℤ)) := by
      intro m hm
      refine D_eq_rdrop ?_
      have hm' : (0 : ℤ) ≤ (m : ℤ) := by positivity
      omega
    calc D (Fin.cons a R) k = p R (k - (a : ℤ)) - p R (k + 1) := D_cons_high a R hk
      _ = p R (lo a R k) - p R (lo a R k + (((k - lo a R k + 1).toNat : ℕ) : ℤ)) := by
            rw [hlen, p_lo]
      _ = ∑ m ∈ Finset.range ((k - lo a R k + 1).toNat), rdrop R (lo a R k + (m : ℤ)) :=
            (isum_rdrop R (lo a R k) _).symm
      _ = ∑ m ∈ Finset.range ((k - lo a R k + 1).toNat), D R (lo a R k + (m : ℤ)) :=
            Finset.sum_congr rfl (fun m hm => (hD m hm).symm)
  · have hzero : D (Fin.cons a R) k = 0 := D_nonpos_below hk
    have hneg : k - lo a R k + 1 ≤ 0 := by
      have h1 : nint (Fin.cons a R) - k ≤ lo a R k := le_max_right _ _
      omega
    have hempty : (k - lo a R k + 1).toNat = 0 := by omega
    rw [hzero, hempty]
    simp

/-- An integer interval is the range of a shift map. -/
theorem Icc_eq_image_range {l k : ℤ} (h : l ≤ k) :
    Finset.Icc l k = (Finset.range ((k - l + 1).toNat)).image (fun m : ℕ => l + (m : ℤ)) := by
  have hn : (((k - l + 1).toNat : ℕ) : ℤ) = k - l + 1 := Int.toNat_of_nonneg (by omega)
  ext s
  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    have hs : (((s - l).toNat : ℕ) : ℤ) = s - l := Int.toNat_of_nonneg (by omega)
    exact ⟨(s - l).toNat, by omega, by omega⟩
  · rintro ⟨m, hm, rfl⟩
    constructor <;> omega

/-- Summing over an integer interval is summing over a range. -/
theorem sum_Icc_range {M : Type*} [AddCommMonoid M] (f : ℤ → M) {l k : ℤ} (h : l ≤ k) :
    (∑ s ∈ Finset.Icc l k, f s) = ∑ m ∈ Finset.range ((k - l + 1).toNat), f (l + (m : ℤ)) := by
  rw [Icc_eq_image_range h, Finset.sum_image]
  intro x _ y _ hxy
  exact_mod_cast (add_left_cancel hxy : ((x : ℤ)) = ((y : ℤ)))

/-- **The drop recursion in interval form.** -/
theorem D_cons_Icc (a : ℕ) (R : Fin r → ℕ) (k : ℤ) :
    D (Fin.cons a R) k = ∑ s ∈ Finset.Icc (lo a R k) k, D R s := by
  rcases lt_or_ge k (lo a R k) with h | h
  · have hempty : Finset.Icc (lo a R k) k = ∅ := Finset.Icc_eq_empty_of_lt h
    have hlt : 2 * k < nint (Fin.cons a R) := by
      rcases le_total (k - (a : ℤ)) (nint (Fin.cons a R) - k) with h2 | h2
      · have hlo : lo a R k = nint (Fin.cons a R) - k := max_eq_right h2
        omega
      · have hlo : lo a R k = k - (a : ℤ) := max_eq_left h2
        have : (0 : ℤ) ≤ (a : ℤ) := by positivity
        omega
    rw [hempty, Finset.sum_empty, D_nonpos_below (by omega)]
  · rw [D_cons, sum_Icc_range _ h]

/-! ### Axiom audit -/

#print axioms KiwiLean.R229.p_cons
#print axioms KiwiLean.R229.p_symm
#print axioms KiwiLean.R229.rdrop_cons
#print axioms KiwiLean.R229.rdrop_cons_eq
#print axioms KiwiLean.R229.isum_rdrop
#print axioms KiwiLean.R229.D_cons_high
#print axioms KiwiLean.R229.D_cons
#print axioms KiwiLean.R229.D_cons_Icc
#print axioms KiwiLean.R229.D_nonneg

/-- In dimension zero the rank numbers are those of a point. -/
theorem p_zero_dim (V : Fin 0 → ℕ) (k : ℤ) : p V k = if k = 0 then 1 else 0 := by
  rw [p]
  have hsum : ∀ v : Fin 0 → ℕ, (∑ i, (v i : ℤ)) = 0 := by
    intro v
    simp
  have hbox : (box V).card = 1 := by
    rw [card_box]
    simp
  by_cases hk : k = 0
  · subst hk
    have htrue : (box V).filter (fun v => (∑ i, (v i : ℤ)) = (0 : ℤ)) = box V :=
      Finset.filter_true_of_mem (fun v _ => hsum v)
    rw [htrue, hbox]
    simp
  · have hempty : (box V).filter (fun v => (∑ i, (v i : ℤ)) = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hv
      rw [hsum v] at hv
      omega
    rw [hempty]
    simp [hk]

/-- **Nonnegativity of the truncated drops**, in every dimension. -/
theorem D_nonneg (r : ℕ) : ∀ (V : Fin r → ℕ) (k : ℤ), 0 ≤ D V k := by
  induction r with
  | zero =>
    intro V k
    by_cases hk : 2 * k ≥ nint V
    · have hn := nint_nonneg V
      rw [D_eq_rdrop hk, rdrop, p_zero_dim, p_zero_dim]
      by_cases h0 : k = 0
      · subst h0
        simp
      · have h1 : ¬ (k + 1 = 0) := by omega
        simp [h0, h1]
    · rw [D_nonpos_below hk]
  | succ r ih =>
    intro V k
    rw [← Fin.cons_self_tail V, D_cons]
    exact Finset.sum_nonneg (fun m _ => ih (Fin.tail V) _)

end KiwiLean.R229
