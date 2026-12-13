import KiwiLean.P5d.Polygonal
import KiwiLean.P5d.MeshShadow

/-! A deterministic oscillation estimate. A coarse interval contains
both endpoints; the right endpoint is charged to that block when
testing large excursions. The midpoint between observations need not
be an observation: convexity controls the entire polygonal segment. -/
namespace KiwiLean.P5d
open Finset
noncomputable section

variable {d n i j b K L : ℕ} {u : ↥unitInterval} {a : ℝ}

theorem polygonal_segment (x : ℕ → VectorD d) (hj : j < n) (hu : u ∈ cell n j) :
    polygonal n x u = (Real.sqrt n)⁻¹ •
      ((1-ramp n j u) • walk x j + ramp n j u • walk x (j+1)) := by
  change (Real.sqrt n)⁻¹ • (∑ i ∈ range n, ramp n i u • x i) = _
  apply congrArg ((Real.sqrt n)⁻¹ • ·)
  calc
    _ = ∑ i ∈ range (j+1), ramp n i u • x i := by
      refine (sum_subset (range_mono hj) ?_).symm
      intro i _ hi
      have hji : (j:ℝ)+1 ≤ (i:ℝ) := by
        exact_mod_cast (show j+1 ≤ i from le_of_not_gt (fun h ↦ hi (mem_range.mpr h)))
      rw [ramp,max_eq_left (sub_nonpos.mpr (hu.2.trans hji)),min_eq_right zero_le_one,
        zero_smul]
    _ = walk x j + ramp n j u • x j := by
      rw [sum_range_succ]
      apply congrArg (· + ramp n j u • x j)
      apply sum_congr rfl
      intro i hi
      have hij : (i:ℝ)+1 ≤ (j:ℝ) := by
        exact_mod_cast (show i+1 ≤ j from mem_range.mp hi)
      have hh : (1:ℝ) ≤ (n:ℝ)*(u:ℝ)-i := by linarith only [hu.1,hij]
      rw [ramp,min_eq_left (hh.trans (le_max_right _ _)),one_smul]
    _ = _ := by
      rw [show walk x (j+1) = walk x j + x j by unfold walk; rw [sum_range_succ]]
      module

theorem normalized_dist (n : ℕ) (x y : VectorD d) :
    dist ((Real.sqrt n)⁻¹ • x) ((Real.sqrt n)⁻¹ • y) =
      (Real.sqrt n)⁻¹ * dist x y := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),dist_eq_norm]

theorem polygonal_segment_dist (x : ℕ → VectorD d) (hj : j < n) (hu : u ∈ cell n j)
    (z : VectorD d) (h₁ : dist (walk x j) z ≤ a) (h₂ : dist (walk x (j+1)) z ≤ a) :
    dist (polygonal n x u) ((Real.sqrt n)⁻¹ • z) ≤ (Real.sqrt n)⁻¹*a := by
  rw [polygonal_segment x hj hu,normalized_dist]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlo : 0 ≤ ramp n j u := le_min zero_le_one (le_max_left _ _)
  have hhi : ramp n j u ≤ 1 := min_le_left _ _
  exact Metric.mem_closedBall.mp ((convex_closedBall z a) (Metric.mem_closedBall.mpr h₁)
    (Metric.mem_closedBall.mpr h₂) (sub_nonneg.mpr hhi) hlo (sub_add_cancel _ _))

/-- The block containing a positive index is left-open and right-closed.
For index zero we use the first block. -/
def piece (L i : ℕ) := (i-1)/L
def pieceStart (L i : ℕ) := L * piece L i
def pieceEnd (L i : ℕ) := L * (piece L i + 1)

theorem piece_bounds (hL : 0 < L) (i : ℕ) :
    pieceStart L i ≤ i ∧ i ≤ pieceEnd L i ∧ pieceEnd L i ≤ i + L := by
  have ha : L*((i-1)/L) ≤ i-1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (i-1) L
  have hb : i-1 < L*((i-1)/L+1) :=
    (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
      |>.trans_eq (Nat.mul_comm _ _)
  unfold pieceStart pieceEnd piece
  rw [Nat.mul_succ] at hb ⊢
  omega

theorem piece_lt (hK : 0 < K) (hL : 0 < L) (hi : i ≤ K*L) : piece L i < K := by
  have hp := Nat.mul_pos hK hL
  exact (Nat.div_lt_iff_lt_mul hL).mpr (by omega)

theorem piece_eq (hL : 0 < L) (h₁ : L*b < i) (h₂ : i ≤ L*(b+1)) :
    piece L i = b := by
  have hl : b ≤ (i-1)/L := (Nat.le_div_iff_mul_le hL).mpr
    (by rw [Nat.mul_comm]; omega)
  have hu : (i-1)/L < b+1 := (Nat.div_lt_iff_lt_mul hL).mpr
    (by rw [Nat.mul_comm]; omega)
  unfold piece
  omega

theorem in_piece_bound {x : ℕ → VectorD d} (hL : 0 < L) (ha : 0 ≤ a)
    (h : ∀ i ≤ K*L, dist (walk x i) (walk x (pieceStart L i)) ≤ a)
    (hb : b < K) (h₁ : L*b ≤ i) (h₂ : i ≤ L*(b+1)) :
    dist (walk x i) (walk x (L*b)) ≤ a := by
  rcases h₁.eq_or_lt with he|hl
  · rw [he,dist_self]
    exact ha
  have hn := h₂.trans ((Nat.mul_le_mul_left L (show b+1 ≤ K from hb)).trans_eq
    (Nat.mul_comm L K))
  simpa only [pieceStart,piece_eq hL hl h₂] using h i hn

private theorem covers_index {lo hi : ℕ} {t : ℝ} (hlt : lo < hi)
    (hl : (lo:ℝ) ≤ t) (hu : t ≤ hi) :
    ∃ j, lo ≤ j ∧ j < hi ∧ (j:ℝ) ≤ t ∧ t ≤ (j:ℝ)+1 := by
  have hn : 0 ≤ t := (Nat.cast_nonneg lo).trans hl
  have hle : lo ≤ ⌊t⌋₊ := Nat.le_floor hl
  by_cases h : ⌊t⌋₊ < hi
  · exact ⟨_,hle,h,Nat.floor_le hn,(Nat.lt_floor_add_one _).le⟩
  have hh : 1 ≤ hi := by omega
  refine ⟨hi-1,by omega,by omega,?_,?_⟩
  · exact (Nat.cast_le.mpr (by omega : hi-1 ≤ ⌊t⌋₊)).trans (Nat.floor_le hn)
  · rw [Nat.cast_sub hh,Nat.cast_one,sub_add_cancel]
    exact hu

theorem polygonal_piece_dist {x : ℕ → VectorD d} (hL : 0 < L) (ha : 0 ≤ a)
    (h : ∀ i ≤ K*L, dist (walk x i) (walk x (pieceStart L i)) ≤ a)
    (hb : b < K) (hu : u ∈ cell K b) :
    dist (polygonal (K*L) x u) ((Real.sqrt (K*L:ℕ))⁻¹ • walk x (L*b)) ≤
      (Real.sqrt (K*L:ℕ))⁻¹*a := by
  have hl : ((L*b:ℕ):ℝ) ≤ ((K*L:ℕ):ℝ)*(u:ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu.1 (Nat.cast_nonneg L)]
  have hu' : ((K*L:ℕ):ℝ)*(u:ℝ) ≤ ((L*(b+1):ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg L)]
  obtain ⟨j,hj,hj',hu₁,hu₂⟩ := covers_index
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self b) hL) hl hu'
  have hn := hj'.trans_le ((Nat.mul_le_mul_left L hb).trans_eq (Nat.mul_comm L K))
  exact polygonal_segment_dist x hn ⟨hu₁,hu₂⟩ _
    (in_piece_bound hL ha h hb hj hj'.le)
    (in_piece_bound hL ha h hb (by omega) hj')

private theorem oscillation_ordered {x : ℕ → VectorD d} (hK : 0 < K) (hL : 0 < L)
    (ha : 0 ≤ a)
    (h : ∀ i ≤ K*L, dist (walk x i) (walk x (pieceStart L i)) ≤ a)
    {s t : ↥unitInterval} (hle : (s:ℝ) ≤ (t:ℝ)) (hd : dist s t ≤ 1/(K:ℝ)) :
    dist (polygonal (K*L) x s) (polygonal (K*L) x t) ≤
      3*((Real.sqrt (K*L:ℕ))⁻¹*a) := by
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨b,_,hb,hb₁,hb₂⟩ := covers_index hK
    (by rw [Nat.cast_zero]; exact mul_nonneg hk.le s.property.1)
    (mul_le_of_le_one_right hk.le s.property.2)
  have h₁ := polygonal_piece_dist hL ha h hb (show s ∈ cell K b from ⟨hb₁,hb₂⟩)
  have hlo := hb₁.trans (mul_le_mul_of_nonneg_left hle hk.le)
  by_cases ht : (K:ℝ)*(t:ℝ) ≤ (b:ℝ)+1
  · have h₂ := polygonal_piece_dist hL ha h hb (show t ∈ cell K b from ⟨hlo,ht⟩)
    rw [dist_comm] at h₂
    have hz : 0 ≤ (Real.sqrt (K*L:ℕ))⁻¹*a := by positivity
    linarith only [h₁,h₂,hz,dist_triangle (polygonal (K*L) x s)
      ((Real.sqrt (K*L:ℕ))⁻¹ • walk x (L*b)) (polygonal (K*L) x t)]
  have hb' : b+1 < K := by
    have hlt : (b:ℝ)+1 < K := lt_of_not_ge ht |>.trans_le
      (mul_le_of_le_one_right hk.le t.property.2)
    exact_mod_cast hlt
  have ht' : t ∈ cell K (b+1) := by
    change dist (s:ℝ) (t:ℝ) ≤ _ at hd
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    have hdiff := (le_div_iff₀ hk).mp hd
    change ((b+1:ℕ):ℝ) ≤ (K:ℝ)*(t:ℝ) ∧ (K:ℝ)*(t:ℝ) ≤ ((b+1:ℕ):ℝ)+1
    push_cast
    constructor <;> linarith only [ht,hb₂,hdiff]
  have h₂ := polygonal_piece_dist hL ha h hb' ht'
  rw [dist_comm] at h₂
  have h₃ : dist ((Real.sqrt (K*L:ℕ))⁻¹ • walk x (L*b))
      ((Real.sqrt (K*L:ℕ))⁻¹ • walk x (L*(b+1))) ≤ (Real.sqrt (K*L:ℕ))⁻¹*a := by
    rw [dist_comm,normalized_dist]
    exact mul_le_mul_of_nonneg_left
      (in_piece_bound hL ha h hb (Nat.mul_le_mul_left L (Nat.le_succ b)) le_rfl) (by positivity)
  linarith only [h₁,h₂,h₃,dist_triangle (polygonal (K*L) x s)
    ((Real.sqrt (K*L:ℕ))⁻¹ • walk x (L*b)) (polygonal (K*L) x t),
    dist_triangle ((Real.sqrt (K*L:ℕ))⁻¹ • walk x (L*b))
      ((Real.sqrt (K*L:ℕ))⁻¹ • walk x (L*(b+1))) (polygonal (K*L) x t)]

theorem polygonal_oscillation {x : ℕ → VectorD d} (hK : 0 < K) (hL : 0 < L)
    (ha : 0 ≤ a)
    (h : ∀ i ≤ K*L, dist (walk x i) (walk x (pieceStart L i)) ≤ a)
    {s t : ↥unitInterval} (hd : dist s t ≤ 1/(K:ℝ)) :
    dist (polygonal (K*L) x s) (polygonal (K*L) x t) ≤
      3*((Real.sqrt (K*L:ℕ))⁻¹*a) := by
  rcases le_total (s:ℝ) (t:ℝ) with hle|hle
  · exact oscillation_ordered hK hL ha h hle hd
  rw [dist_comm] at hd ⊢
  exact oscillation_ordered hK hL ha h hle hd

#print axioms polygonal_segment
#print axioms polygonal_oscillation
end
end KiwiLean.P5d
