import KiwiLean.Wave36_5Hilbert
import KiwiLean.Wave36_5Kendall
import KiwiLean.Wave36_5
import KiwiLean.Wave36_5Orbit

namespace KiwiLean.Wave36_5Hilbert
open Finset
open KiwiLean.Wave36_5Induction
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every antipodal pair reaches the sharp comparison threshold, all
edges saturate and the map is an affine position-linear assignment. -/
theorem optimal_rigidity_of_antipodal (n : ℕ) (hn : 0 < n)
    (f : Equiv.Perm (Fin (n+1)) → E)
    (edge : ∀ p : Equiv.Perm (Fin (n+1)), ∀ j : Fin n,
      ‖f (p*adjSwap j)-f p‖ ≤ 1)
    (anti : ∀ p : Equiv.Perm (Fin (n+1)), (∑ j : Fin n, edgeWeight (n+1) (j.val+1)) ≤
      ‖f (p*Fin.revPerm)-f p‖^2) :
    (∀ p : Equiv.Perm (Fin (n+1)), ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖=1) ∧
    ∃ (offset : E) (c : Fin (n+1) → E), ∀ p,
      f p = offset + ∑ i : Fin (n+1), (((p.symm i).val:ℝ)) • c i := by
  let V := Equiv.Perm (Fin (n+1))
  let N := Fintype.card V
  have np : 0 < (N:ℝ) := by
    change 0 < (Fintype.card V:ℝ)
    exact_mod_cast Fintype.card_pos
  let m := (N:ℝ)⁻¹ • (∑ p : V, f p)
  let g (p : V) := f p-m
  have h0 : ∑ p, g p = 0 := by
    have e : (N:ℝ) • m = ∑ p : V, f p := by
      unfold m
      rw [smul_smul,mul_inv_cancel₀ np.ne',one_smul]
    simp only [g,sum_sub_distrib,sum_const,card_univ]
    change (∑ p : V, f p) - N • m = _
    rw [← Nat.cast_smul_eq_nsmul ℝ,e,sub_self]
  have sub_eq (p q : V) : g p-g q = f p-f q := by unfold g; abel
  let W := ∑ j : Fin n, edgeWeight (n+1) (j.val+1)
  have wp (j : Fin n) : 0 < edgeWeight (n+1) (j.val+1) := by
    unfold edgeWeight
    have ja : 0 < ((j.val+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
    have jb : ((j.val+1:ℕ):ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_lt_succ j.isLt
    exact mul_pos ja (sub_pos.mpr jb)
  have en (p : V) (j : Fin n) : ‖g (p*adjSwap j)-g p‖^2 ≤ 1 := by
    rw [sub_eq]
    nlinarith [edge p j,norm_nonneg (f (p*adjSwap j)-f p)]
  have he : energy n g ≤ (N:ℝ)*W := by
    unfold energy
    rw [show (N:ℝ)*W = ∑ _ : V, W by simp [N]]
    apply sum_le_sum
    intro p _
    apply sum_le_sum
    intro j _
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (en p j) (wp j).le
  let r : Equiv.Perm V := Equiv.mulRight Fin.revPerm
  have hb : (N:ℝ)*W ≤ 4*(∑ p : V, ‖g p‖^2) := by
    rw [show (N:ℝ)*W = ∑ _ : V, W by simp [N]]
    calc
      _ ≤ ∑ p : V, ‖f (r p)-f p‖^2 := sum_le_sum (fun p _ => anti p)
      _ ≤ _ := by
        have E : (∑ p : V, (2*‖g (r p)‖^2+2*‖g p‖^2)) =
            4*(∑ p : V, ‖g p‖^2) := by
          rw [sum_add_distrib,← mul_sum,← mul_sum,Equiv.sum_comp r (fun p => ‖g p‖^2)]
          ring
        rw [← E]
        apply sum_le_sum
        intro p _
        rw [← sub_eq]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g (r p)) (g p)) 2
        nlinarith [sq_nonneg (‖g (r p)‖-‖g p‖)]
  have H := poincare_rigidity n hn g h0
  have heq : energy n g = 4*(∑ p, ‖g p‖^2) := le_antisymm (he.trans hb) H.1
  have hedge : energy n g = (N:ℝ)*W := le_antisymm he (hb.trans H.1)
  constructor
  · intro p j
    let loss (p : V) (j : Fin n) :=
      edgeWeight (n+1) (j.val+1) * (1-‖g (p*adjSwap j)-g p‖^2)
    have hnn (p j) : 0 ≤ loss p j := mul_nonneg (wp j).le (sub_nonneg.mpr (en p j))
    have L0 : (∑ p : V, ∑ j, loss p j)=0 := by
      simp only [loss,mul_sub,mul_one,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      change (N:ℝ)*W-energy n g = _
      rw [hedge,sub_self]
    have h := single_le_sum (f:=fun a : V => ∑ j, loss a j)
      (fun a _ => sum_nonneg (fun j _ => hnn a j)) (mem_univ p)
    have h' := single_le_sum (f:=loss p) (fun j _ => hnn p j) (mem_univ j)
    rw [L0] at h
    have hl := le_antisymm (h'.trans h) (hnn p j)
    have hfin := (mul_eq_zero.mp hl).resolve_left (wp j).ne'
    rw [sub_eq] at hfin
    have normsq := (sub_eq_zero.mp hfin).symm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using normsq)
  · obtain ⟨c,hc⟩ := H.2 heq
    refine ⟨m - ((n:ℝ)/2) • (∑ i, c i),c,fun p => ?_⟩
    have eq := Equiv.sum_comp p.symm (fun i => ((i.val:ℝ)-(n:ℝ)/2) • c (p i))
    have ep (i : Fin (n+1)) : (p (p.symm i))=i := p.apply_symm_apply _
    simp only [ep] at eq
    have hh := hc p
    rw [← eq] at hh
    simp_rw [sub_smul,sum_sub_distrib,← smul_sum] at hh
    unfold g at hh
    exact (sub_eq_iff_eq_add.mp hh).trans (by abel)

#print axioms optimal_rigidity_of_antipodal

open KiwiLean.Wave36_5Kendall
open KiwiLean.Wave36_5Orbit

/-- All embeddings attaining the sharp lower bound have the same distance
matrix as the usual normalized permutohedron. -/
theorem optimal_distance_matrix (n : ℕ) (hn : 0 < n) (f : P n → E)
    (edge : ∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1)
    (D : ℝ) (hd : D^2 = 3*((n:ℝ)+1)*(n:ℝ)/(2*((n:ℝ)+2)))
    (lower : ∀ p q : P n, ((swapGraph n).dist p q : ℝ) ≤ D*‖f q-f p‖) :
    ∀ p q : P n, ‖f p-f q‖ = ‖normalized p-normalized q‖ := by
  let W := ((n:ℝ)+1)*(n:ℝ)*((n:ℝ)+2)/6
  have hp : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hD : 0 < D^2 := by rw [hd]; positivity
  have hAnti (p : P n) : (∑ j : Fin n, edgeWeight (n+1) (j.val+1)) ≤ ‖f (p*Fin.revPerm)-f p‖^2 := by
    rw [weight_total]
    have step : ((n:ℝ)+1)*n ≤ 2*((swapGraph n).dist p (p*Fin.revPerm):ℝ) := by
      exact_mod_cast reversal_dist_lower n p
    have H := lower p (p*Fin.revPerm)
    let a := ((n:ℝ)+1)*(n:ℝ)/2
    have ha : 0≤a := by unfold a; positivity
    have e : a ≤ D*‖f (p*Fin.revPerm)-f p‖ := by unfold a; linarith
    have h := pow_le_pow_left₀ ha e 2
    rw [mul_pow] at h
    have hw : D^2*W = a^2 := by
      rw [hd]
      unfold W a
      have ne : (n:ℝ)+2 ≠ 0 := by positivity
      field_simp
      ring
    change W ≤ _
    exact le_of_mul_le_mul_left (hw.trans_le h) hD
  obtain ⟨unit,offset,c,expansion⟩ := optimal_rigidity_of_antipodal n hn f edge hAnti
  let F (p : P n) := f p.symm
  have Fexp (p : P n) : F p = offset + ∑ i, ((p i).val:ℝ) • c i := by
    simp [F,expansion]
  have Funit (p : P n) :
      ‖F (p.trans (Equiv.swap (⟨0, by omega⟩ : Fin (n+1)) ⟨1, by omega⟩)) - F p‖ = 1 := by
    have j : 0 < n := hn
    let i : Fin n := ⟨0,j⟩
    have hs : Equiv.swap (⟨0, by omega⟩ : Fin (n+1)) ⟨1, by omega⟩ = adjSwap i := rfl
    rw [hs]
    change ‖f ((p.trans (adjSwap i)).symm)-f p.symm‖=1
    have H : (p.trans (adjSwap i)).symm = p.symm*adjSwap i := by
      ext z
      simp [Equiv.Perm.mul_apply,adjSwap]
    rw [H]
    exact unit _ _
  intro p q
  have H := KiwiLean.Wave36_5.position_rigidity (n:=n+1) (by omega) F offset c Fexp Funit p.symm q.symm
  simp only [F,Equiv.symm_symm] at H
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),H]
  rw [normalized_wordSquare,← orbit_wordSquare,EuclideanSpace.real_norm_sq_eq]
  rfl

#print axioms optimal_distance_matrix
end KiwiLean.Wave36_5Hilbert
