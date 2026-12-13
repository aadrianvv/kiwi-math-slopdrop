import KiwiLean.P5e.TimeLarge
import KiwiLean.P5e.JoinCount

/-! Exact inclusion for closed time cells in the union of the sparse
addresses and the cells visiting the charged spatial cover. -/
namespace KiwiLean.P5e.Pieces.Calendar
open Finset Spatial KiwiLean.P5d Visits Real
open scoped Classical
noncomputable section

theorem sparse_exponent {r : ℕ} (hr : 32 ≤ r) :
    ∃ a < log ((r^2:ℕ):ℝ), ∀ (n : ℕ) (E : Set ↥unitInterval),
      ((sparse r n E).card:ℝ) ≤ exp (a*n) := by
  have hp : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  refine ⟨9/5*log r,?_,?_⟩
  · rw [Nat.cast_pow,log_pow]
    norm_num
    linarith only [log_pos hp]
  intro n E
  refine le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (exp_pos _).le ?_
  have h : ((sparse r n E).card:ℝ)^5 ≤ (r:ℝ)^(9*n) := by exact_mod_cast sparse_count hr n E
  refine h.trans_eq ?_
  rw [← exp_nat_mul,show (↑(5:ℕ):ℝ)*(9/5*log r*n) = ((9*n:ℕ):ℝ)*log r by
    push_cast; ring,exp_nat_mul,exp_log (zero_lt_one.trans hp)]

theorem inclusion {d r n k : ℕ} (A : VectorD d →L[ℝ] Plane)
    {w : WalkPath d} {f : ℝ → ℝ} {M δ ε : ℝ} {E : Set ↥unitInterval}
    {hn : 0 < (r^2)^2} (hr : 32 ≤ r) (rule : Rule δ ε (2^k) (r^2))
    (hM : 12*M ≤ 2^k) (hf : Graph A w E f)
    (ho : ∀ v, 10 * (exceptional A hn {g | badParent (r^2) ε (project A g)} M v w n).card ≤ n)
    {U : Finset Plane}
    (hu : ∀ x ∈ abscissa A w '' E, |x| ≤ mag A w →
      Tile.charged (abscissa A w '' E) f δ (r^2) k n x →
      ∃ p ∈ U, InSquare ((r^2)^n) p (x,(1:ℝ)*f x)) :
    timeCells ((r^2)^n) (Subtype.val '' E) ⊆ sparse r n E ∪
      U.biUnion (fun p ↦ occupied ((r^2)^n) p (project A w)) := by
  intro i hi
  by_cases hs : i ∈ sparse r n E
  · exact mem_union_left _ hs
  obtain ⟨hir,y,⟨t,ht,rfl⟩,hl,hh⟩ := mem_filter.mp hi
  have hcast : ((r^2)^n)^2 = ((r^2)^2)^n := by rw [← pow_mul (r^2) n 2,← pow_mul (r^2) 2 n,Nat.mul_comm n]
  have hcell : t ∈ KiwiLean.P5d.cell (((r^2)^2)^n) i := by
    rw [← hcast]
    have hp : (0:ℝ) < ((((r^2)^n)^2:ℕ):ℝ) := by
      have : 0 < r := by omega
      positivity
    rw [div_le_iff₀ hp] at hl
    rw [le_div_iff₀ hp] at hh
    exact ⟨by linarith only [hl],by linarith only [hh]⟩
  have hc := charged_of_not_sparse A hr rule hM hf ho ht
    ((mem_range.mp hir).trans_eq hcast) hcell hs
  have hw : |abscissa A w t| ≤ mag A w := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le _).trans (mag_point A w t)
  obtain ⟨p,hp,hx⟩ := hu _ ⟨t,ht,rfl⟩ hw hc
  rw [one_mul,← hf.2.2 t ht] at hx
  refine mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hir,(t:ℝ),hl,hh,?_⟩⟩)
  rw [point_eq]
  exact hx

#print axioms inclusion
end
end KiwiLean.P5e.Pieces.Calendar