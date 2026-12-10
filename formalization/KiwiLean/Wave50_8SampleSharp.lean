module

public import KiwiLean.Wave50_8TurnCases
public import KiwiLean.Wave50_8SharpEstimates
public import KiwiLean.Wave50_8Turn
public import KiwiLean.Wave50_8Fringe
public import KiwiLean.Wave50_8Endpoint

/-! Sharp comparison of descent counts at a nontrivial sampled orientation. -/

@[expose] public section

namespace KiwiLean.Wave50_8

open Wave50_8DivisorLimit Wave50_8SharpEstimates

private theorem beta_le_factorial (m : ℕ) (J : Finset ℕ) :
    beta m J ≤ m.factorial := by
  calc
    beta m J ≤ Nat.card (Equiv.Perm (Fin m)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = m.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private theorem two_bound_of_quadratic {n B F : ℕ} (hn : sharpConstant ≤ n)
    (hquad : n ^ 2 * B ≤ sharpConstant * F) : (n - 3) * B ≤ F := by
  apply Nat.le_of_mul_le_mul_left _ sharpConstant_pos
  calc
    sharpConstant * ((n - 3) * B) ≤ n * (n * B) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul_right B (Nat.sub_le _ _))
    _ = n ^ 2 * B := by rw [pow_two, Nat.mul_assoc]
    _ ≤ sharpConstant * F := hquad

private theorem sampled_bounds_of_poly {m d B F : ℕ} (hsize : sharpConstant ≤ m * d)
    (hpoly : ∀ p, 2 ≤ p → p ≤ 3 → p ≤ d → (m * d) ^ p * B ≤ sharpConstant * F) :
    (d = 2 → (m * d - 3) * B ≤ F) ∧
    (d = 3 → (m * d) ^ 2 * B ≤ sharpConstant * F) ∧
    (4 ≤ d → (m * d) ^ 3 * B ≤ sharpConstant * F) := by
  exact ⟨fun h => two_bound_of_quadratic hsize (hpoly 2 (by omega) (by omega) (by omega)),
    fun h => hpoly 2 (by omega) (by omega) (by omega),
    fun h => hpoly 3 (by omega) (by omega) (by omega)⟩

private theorem turn_poly {m d a p : ℕ} {I : Finset ℕ} (hm : 20 ≤ m)
    (ha : 3 ≤ a) (ha' : a + 3 ≤ m - 1)
    (hp : 2 ≤ p) (hp' : p ≤ 3) (hd : p ≤ d)
    (hcomp : (d * (m - 1)).choose (d * a) * beta m (scaledCuts d I) ≤
      m * (m - 1).choose a * beta (m * d) I) :
    (m * d) ^ p * beta m (scaledCuts d I) ≤ sharpConstant * beta (m * d) I := by
  let L := (d * (m - 1)).choose (d * a)
  let U := m * (m - 1).choose a
  have hL : 0 < L := Nat.choose_pos (Nat.mul_le_mul_left _ (by omega))
  have hnum : (m * d) ^ p * U ≤ sharpConstant * L := by
    simpa only [Nat.mul_comm m d] using interior_estimate hm ha ha' hp hp' hd
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    L * ((m * d) ^ p * beta m (scaledCuts d I)) =
        (m * d) ^ p * (L * beta m (scaledCuts d I)) := by ac_rfl
    _ ≤ (m * d) ^ p * (U * beta (m * d) I) := Nat.mul_le_mul_left _ hcomp
    _ = ((m * d) ^ p * U) * beta (m * d) I := (Nat.mul_assoc _ _ _).symm
    _ ≤ (sharpConstant * L) * beta (m * d) I := Nat.mul_le_mul_right _ hnum
    _ = L * (sharpConstant * beta (m * d) I) := by ac_rfl

private theorem lower_of_fine_turn {m d a b : ℕ} {I : Finset ℕ} (hd : 0 < d)
    (hlen : a + b + 1 = m) (hturn : a ∈ scaledCuts d I ↔ a + 1 ∉ scaledCuts d I) :
    (d * (m - 1)).choose (d * a) ≤ beta (m * d) I := by
  have ha : (a ∈ scaledCuts d I) ↔ d * a ∈ I := mem_scaledCuts_iff hd.ne'
  have hb : (a + 1 ∈ scaledCuts d I) ↔ d * (a + 1) ∈ I := mem_scaledCuts_iff hd.ne'
  have hturn' : d * a ∈ I ↔ d * a + d ∉ I := by
    rwa [← Nat.mul_succ, ← ha, ← hb]
  have hsides : d * a + d * b = d * (m - 1) := by
    rw [← Nat.mul_add, show a + b = m - 1 by omega]
  have htotal : d * a + d + d * b = m * d := by
    rw [← Nat.mul_succ, ← Nat.mul_add, show a + 1 + b = m by omega, Nat.mul_comm]
  have hbl := beta_block_turn_lower (a := d * a) (c := d) (b := d * b) I hd hturn'
  rw [hsides, htotal] at hbl
  have hle := Nat.mul_le_mul_left ((d * (m - 1)).choose (d * a))
    (show 1 ≤ beta (d * a) I from beta_pos _ _)
  have hright := Nat.mul_le_mul_left
    ((d * (m - 1)).choose (d * a) * beta (d * a) I)
    (show 1 ≤ beta (d * b) (suffixCuts I (d * a + d)) from beta_pos _ _)
  rw [Nat.mul_one] at hle hright
  exact hle.trans (hright.trans hbl)

private theorem boundary_inflate_counts {m d : ℕ} {I D : Finset ℕ}
    (hd : 0 < d) (hI : I ⊆ Finset.Ico 1 (m * d))
    (hD : D = scaledCuts d I ∨ D = cutComplement m (scaledCuts d I))
    (hJ : scaledCuts d I ∈ nontrivialCuts m) :
    ∃ F : Finset ℕ, scaledCuts d F = D ∧
      beta (m * d) F = beta (m * d) I ∧ beta m D = beta m (scaledCuts d I) := by
  rcases hD with rfl | rfl
  · exact ⟨I, rfl, rfl, rfl⟩
  refine ⟨cutComplement (m * d) I, ?_, beta_cutComplement hI,
    beta_cutComplement (mem_nontrivialCuts_iff.mp hJ).1⟩
  rw [scaledCuts_cutComplement hI hd.ne' (dvd_mul_left d m), Nat.mul_div_cancel m hd]

private theorem endpoint_sampled_bounds {m d : ℕ} {I D F : Finset ℕ}
    (hm : 20 ≤ m) (hd : 0 < d)
    (hD : D = {1} ∨ D = {m - 1}) (hF : scaledCuts d F = D)
    (hFβ : beta (m * d) F = beta (m * d) I)
    (hDβ : beta m D = beta m (scaledCuts d I)) :
    (d = 2 → (m * d - 3) * beta m (scaledCuts d I) ≤ beta (m * d) I) ∧
    (d = 3 → (m * d) ^ 2 * beta m (scaledCuts d I) ≤
      sharpConstant * beta (m * d) I) ∧
    (4 ≤ d → (m * d) ^ 3 * beta m (scaledCuts d I) ≤
      sharpConstant * beta (m * d) I) := by
  obtain ⟨left, hleft⟩ : ∃ left : Bool, D = {if left then 1 else m - 1} := by
    rcases hD with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have hnum : beta m (scaledCuts d I) = m - 1 := by
    rw [← hDβ, hleft]
    exact beta_endpoint (by omega) left
  have hden : (d * (m - 1)).choose d ≤ beta (m * d) I := by
    rw [← hFβ]
    exact beta_endpoint_shuffle_lower hd (by omega) left (hF.trans hleft)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    subst d
    rw [hnum]
    calc
      (m * 2 - 3) * (m - 1) = (2 * (m - 1)).choose 2 := by
        rw [Nat.mul_comm m 2, endpoint_two (by omega)]
      _ ≤ beta (m * 2) I := hden
  · intro he
    rw [hnum]
    have h := endpoint_estimate (d := d) hm (p := 2) (by decide) (by decide) (by omega)
    rw [Nat.mul_comm d m] at h
    exact h.trans (Nat.mul_le_mul_left _ hden)
  · intro he
    rw [hnum]
    have h := endpoint_estimate (d := d) hm (p := 3) (by decide) (by decide) (by omega)
    rw [Nat.mul_comm d m] at h
    exact h.trans (Nat.mul_le_mul_left _ hden)

/-- The divisor-two correction loses at most a factor `n-3` when sampled
cuts are nontrivial. Divisor three loses quadratically, and every larger
divisor loses cubically, with the same absolute constant. -/
theorem sampled_sharp_bounds {m d : ℕ} {I : Finset ℕ} (hsize : sharpConstant ≤ m * d)
    (hd : 2 ≤ d) (hI : I ⊆ Finset.Ico 1 (m * d)) (hJ : scaledCuts d I ∈ nontrivialCuts m) :
    (d = 2 → (m * d - 3) * beta m (scaledCuts d I) ≤ beta (m * d) I) ∧
    (d = 3 → (m * d) ^ 2 * beta m (scaledCuts d I) ≤ sharpConstant * beta (m * d) I) ∧
    (4 ≤ d → (m * d) ^ 3 * beta m (scaledCuts d I) ≤ sharpConstant * beta (m * d) I) := by
  by_cases hm : 20 ≤ m
  · rcases interior_cutTurn_or_boundary hm hJ with ⟨a, b, ha, hb, hlen, hturn⟩ |
      ⟨D, a, b, hD, hDvalid, _, hwidth⟩
    · apply sampled_bounds_of_poly hsize
      intro p hp hp' hpd
      apply turn_poly hm ha (by omega) hp hp' hpd
      have hcomp := beta_sampled_turn_comparison (a := a) (b := b) I (scaledCuts d I)
        (by omega : 0 < d) (fun _ => mem_scaledCuts_iff (by omega)) hturn
      have hlen' : a + 1 + b = m := by omega
      have hsides : a * d + b * d = d * (m - 1) := by
        rw [← Nat.add_mul, show a + b = m - 1 by omega, Nat.mul_comm]
      rw [hlen', hsides, show a + b = m - 1 by omega] at hcomp
      simpa only [Nat.mul_comm a d] using hcomp
    · obtain ⟨F, hF, hFβ, hDβ⟩ := boundary_inflate_counts (by omega) hI hD hJ
      by_cases hw : a + b = 1
      · exact endpoint_sampled_bounds hm (by omega)
          (boundary_singleton_of_width_one hm (mem_nontrivialCuts_iff.mp hDvalid).1 hwidth hw)
          hF hFβ hDβ
      · apply sampled_bounds_of_poly hsize
        intro p hp hp' hpd
        rw [← hDβ, ← hFβ]
        have hf : (d * (m - 2)).choose (d * (a + b)) ≤ beta (m * d) F := by
          have ha := hwidth.left_le
          have hb := hwidth.right_le
          exact beta_fringe_shuffle_lower (a := a) (b := b) (I := F) (by omega) (by omega)
            (by rw [hF]; exact hwidth.middle_asc)
            (by rw [hF]; exact hwidth.left_cut)
            (by rw [hF]; exact hwidth.right_cut)
        calc
          (m * d) ^ p * beta m D ≤ (m * d) ^ p * m ^ (a + b) :=
            Nat.mul_le_mul_left _ (beta_fringe_upper (by have := hwidth.left_le; omega)
              (by have := hwidth.right_le; omega) hwidth.middle_asc)
          _ ≤ sharpConstant * (d * (m - 2)).choose (d * (a + b)) := by
            rw [Nat.mul_comm m d]
            exact fringe_estimate hm (by have := hwidth.width_pos; omega)
              (by have := hwidth.left_le; have := hwidth.right_le; omega) hp hp' hpd
          _ ≤ sharpConstant * beta (m * d) F := Nat.mul_le_mul_left _ hf
  · obtain ⟨a, b, ha, hb, hlen, hturn⟩ := exists_cutTurn hJ
    have hf := lower_of_fine_turn (by omega : 0 < d) hlen hturn
    apply sampled_bounds_of_poly hsize
    intro p hp hp' hpd
    calc
      (m * d) ^ p * beta m (scaledCuts d I) ≤ (m * d) ^ p * m.factorial :=
        Nat.mul_le_mul_left _ (beta_le_factorial _ _)
      _ ≤ sharpConstant * (d * (m - 1)).choose (d * a) := by
        rw [Nat.mul_comm m d]
        exact small_estimate (by omega) (by omega) ha (by omega) hp hp' hpd
      _ ≤ sharpConstant * beta (m * d) I := Nat.mul_le_mul_left _ hf

/-- The sampled comparison stated directly for a divisor of the fine size. -/
theorem sampled_sharp_bounds_of_dvd {n d : ℕ} {I : Finset ℕ} (hsize : sharpConstant ≤ n)
    (hd : 2 ≤ d) (hdvd : d ∣ n) (hI : I ⊆ Finset.Ico 1 n)
    (hJ : scaledCuts d I ∈ nontrivialCuts (n / d)) :
    (d = 2 → (n - 3) * beta (n / d) (scaledCuts d I) ≤ beta n I) ∧
    (d = 3 → n ^ 2 * beta (n / d) (scaledCuts d I) ≤ sharpConstant * beta n I) ∧
    (4 ≤ d → n ^ 3 * beta (n / d) (scaledCuts d I) ≤ sharpConstant * beta n I) := by
  have he : (n / d) * d = n := Nat.div_mul_cancel hdvd
  have h := sampled_sharp_bounds (m := n / d) (by simpa [he] using hsize) hd
    (by simpa [he] using hI) hJ
  simpa only [he] using h

#print axioms sampled_sharp_bounds
#print axioms sampled_sharp_bounds_of_dvd

end KiwiLean.Wave50_8
