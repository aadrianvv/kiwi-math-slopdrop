module

public import KiwiLean.P5a.SparseEntropy
public import KiwiLean.P5a.SparsePacket

/-! # Charging the actual residual streams

The skip interval is stopped at the earlier of the start of the assigned
times and the outgoing pointer. This is the ordered, disjoint charge in
(10), not the unrestricted gap up to the assigned times. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset SparseGrid ClockGrid

variable {m d n : ℕ} {r : ℤ} {ρ c u C : ℝ} {S : Finset (ClockNode m)}
    {K : ℝ → ℝ} {U : ℕ → ℝ} {z : ℕ → ℤ}

theorem rounded_error (hρ : 0 < ρ) (x : ℝ) :
    |x - rounded ρ x| ≤ ρ^(2/3:ℝ) := by
  let R := ρ^(2/3:ℝ)
  have hp : 0 < R := by unfold R; positivity
  have ha := (le_div_iff₀ hp).mp (Int.floor_le (x/R))
  have hb := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x/R))
  change |x - (⌊x/R⌋ : ℝ)*R| ≤ R
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  linarith only [hb]

noncomputable def leafD (D : ClockTree) (S : Finset (ClockNode m))
    (r : ℤ) (d i : ℕ) := D (label S r d i).1 (label S r d i).2

noncomputable def transcript (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n : ℕ) : Records :=
  let P := fun i => leafClock K U r d (label S r d i)
  SparseScan.records P (spacing S r d c) (SparseGrid.start S r d z n)
    (finish S r d z n) (enumerate S r d).length

noncomputable def charge (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n i : ℕ) : ℝ :=
  let D := density K U z n r d
  let P := fun j => leafClock K U r d (label S r d j)
  let a := SparseGrid.start S r d z n
  let b := finish S r d z n
  let s := spacing S r d c
  SparseScan.keepError P (scanWidth S r d) (leafD D S r d) a b i +
    SparseScan.skipError P (scanWidth S r d) (SparseScan.ptr P s b)
      (SparseScan.stop P s a b) i

def ChargeBound (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n : ℕ) (ρ C : ℝ) : Prop :=
  ∑ i ∈ range (enumerate S r d).length, charge K U S r d c z n i ≤
    C * (2:ℝ)^m * ρ^(2/3:ℝ)

theorem transcript_length (K : ℝ → ℝ) (U : ℕ → ℝ) (S : Finset (ClockNode m))
    (r : ℤ) (d : ℕ) (c : ℝ) (z : ℕ → ℤ) (n : ℕ) :
    (transcript K U S r d c z n).length = (enumerate S r d).length :=
  SparseScan.records_length

/-- The signed list has exactly two entries per leaf (including all
fillers); its total absolute mass is bounded by the two clock charges. -/
theorem signed_records (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hu : 0 < u)
    (hC : ∀ x, K x ≤ (c*u)/2) (hρ : 0 < ρ) (hS : S.Nonempty)
    (hd : m ≤ d) (hz : IsSchedule r (2^d) z)
    (he : ChargeBound K U S r d (c*u) z n ρ C) :
    let D := density K U z n r d
    let l := transcript K U S r d (c*u) z n
    let f := SparseScan.predict (c*u) (estimates ρ D S r d)
    let q := ρ^(2/3:ℝ)/u
    (SparseScan.signed f l).length = 2 * (enumerate S r d).length ∧
    (((SparseScan.signed f l).map Int.natAbs).sum : ℝ) ≤
      (l.length : ℝ) * (7+q) + C * (2:ℝ)^m * q := by
  intro D l f q
  have hl : l.length = (enumerate S r d).length := transcript_length _ _ _ _ _ _ _ _
  refine ⟨by rw [SparseScan.signed_length, hl],?_⟩
  let P := fun i => leafClock K U r d (label S r d i)
  let a := SparseGrid.start S r d z n
  let b := finish S r d z n
  let w := scanWidth S r d
  let s := fun i => c*u*w i
  have hv : SparseScan.Valid P s a b (enumerate S r d).length :=
    scan_valid hK (mul_pos (zero_lt_one.trans_le hc) hu) hC hS hd hz U n
  have hh := SparseScan.residual_total (D := leafD D S r d) (Dbar := estimates ρ D S r d)
    (R := ρ^(2/3:ℝ)) (w := w) (u := SparseScan.stop P s a b)
    (c := c) (r := u) hv hc hu (by positivity)
    (fun _ _ => scanWidth_pos) (fun _ hi => (scanWidth_next hd hi).1)
    (fun _ _ => rounded_error hρ _) (fun _ _ => le_rfl) (fun _ _ => min_le_right _ _)
  rw [SparseScan.signed_sum,hl]
  unfold ChargeBound at he
  refine hh.trans (add_le_add_right ((div_le_div_of_nonneg_right he hu.le).trans_eq ?_) _)
  unfold q
  ring

/-- Encode a nonempty selected set at any resolution between the base
spacing and the coarsest spacing. -/
theorem record_bits (hK : ∀ x, 0 ≤ K x) (hc : 1 ≤ c) (hu : 0 < u)
    (hC : ∀ x, K x ≤ (c*u)/2) (hρ : 0 < ρ) (hu' : u ≤ ρ^(2/3:ℝ))
    (hS : S.Nonempty) (hd : m ≤ d) (hz : IsSchedule r (2^d) z) (h₀ : 0 ≤ C)
    (he : ChargeBound K U S r d (c*u) z n ρ C) :
    let D := density K U z n r d
    let l := transcript K U S r d (c*u) z n
    ((recordCode ρ (c*u) D S r d l).length : ℝ) ≤
      streamConstant C * S.card * (1 + log ((2:ℝ)^m / S.card))^2 *
        (1 + log (ρ^(2/3:ℝ)/u)) := by
  intro D l
  obtain ⟨hlo,hhi⟩ := leaf_count hS r d
  have hh := (signed_records hK hc hu hC hρ hS hd hz he).2
  rw [SparseScan.signed_sum] at hh
  have hl : l.length = (enumerate S r d).length := transcript_length _ _ _ _ _ _ _ _
  exact residual_bits (l := l) (N := (2:ℝ)^m) h₀ ((one_le_div hu).mpr hu')
    (Nat.cast_pos.mpr (card_pos.mpr hS))
    (by exact_mod_cast (card_le_univ S).trans_eq (card_clockNode m))
    (by rw [hl]; exact_mod_cast hlo) (by rw [hl]; exact hhi) hh

end KiwiLean.P5a.SparseReplay
