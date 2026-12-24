import KiwiLean.P5e.TileTransfer
import KiwiLean.P5e.VisitGrid

/-! A charged point has a marked spatial interval at each selected
time scale, whichever grid certifies containment of the parent. -/
namespace KiwiLean.P5e.Spatial.Tile
open Finset Visits
open scoped Classical
noncomputable section

def charged (S : Set ℝ) (f : ℝ → ℝ) (δ : ℝ) (R k n : ℕ) (x : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ range n ∧ n ≤ 10*A.card ∧
    ∀ j ∈ A, ∀ T : Tile, T.margin x → (R:ℝ)^j*T.len = 2^k → T.Bad S f δ

def chart (M : ℝ) (f : ℝ → ℝ) (T : Tile) : Plane := (T.mid,M*f T.mid)

def centers (S : Set ℝ) (f : ℝ → ℝ) (δ M : ℝ) (d l : ℕ) (I : Tile) :=
  (many S f δ (fraction d) l I).image (fun u ↦ chart M f (desc l u I))

variable {M δ x : ℝ} {S : Set ℝ} {f : ℝ → ℝ} {I J : Tile} {m R k s n d : ℕ}

theorem chart_covers (hf : Short f) (hM : 1 ≤ M) (hx : I.covers x)
    (hw : M*I.len ≤ 1/(R:ℝ)) :
    InSquare R (chart M f I) (x,M*f x) := by
  have hp := I.pos
  have hm := zero_le_one.trans hM
  have he : |x - I.mid| ≤ I.len/2 := by
    unfold covers hi at hx
    unfold mid
    rw [abs_le]
    constructor <;> linarith
  have hh : M*(I.len/2) ≤ 1/(2*(R:ℝ)) := by
    rw [← mul_div_assoc,show 1/(2*(R:ℝ)) = 1/(R:ℝ)/2 by ring]
    exact div_le_div_of_nonneg_right hw (by norm_num)
  refine ⟨he.trans ((le_mul_of_one_le_left (half_pos hp).le hM).trans hh),?_⟩
  change |M*f x-M*f I.mid| ≤ _
  rw [← mul_sub,abs_mul,abs_of_nonneg hm]
  exact (mul_le_mul_of_nonneg_left ((hf x I.mid).trans he) hm).trans hh

theorem member_square (hf : Short f) (hM : 1 ≤ M) (hs : M ≤ 2^s)
    (hi : I.covers x) (hl : I.len = 2^m*(2:ℝ)^k) (hr : R = 2^d)
    (h : I.word x (m+(k+s)+d*n) ∈ many S f δ (fraction d) (m+(k+s)+d*n) I) :
    ∃ p ∈ centers S f δ M d (m+(k+s)+d*n) I, InSquare (R^n) p (x,M*f x) := by
  refine ⟨_,mem_image_of_mem (fun u ↦ chart M f (desc _ u I)) h,?_⟩
  rw [desc_word]
  refine chart_covers hf hM (branch_covers hi _) ((mul_le_mul_of_nonneg_right hs
    (I.branch x _).pos.le).trans_eq ?_)
  rw [branch_len,hl,hr,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add,pow_add,pow_mul]
  field_simp

theorem charged_square (hf : Short f) (hM : 1 ≤ M) (hs : M ≤ 2^s)
    (hr : R = 2^d) (hd : 0 < d) (hn : m+(k+s) ≤ n)
    (ho : I.offset J) (hl : I.len = 2^m*(2:ℝ)^k)
    (hi : I.covers x) (hj : J.covers x) (hx : x ∈ S) (hc : charged S f δ R k n x) :
    ∃ p ∈ centers S f δ M d (m+(k+s)+d*n) I ∪ centers S f δ M d (m+(k+s)+d*n) J,
      InSquare (R^n) p (x,M*f x) := by
  obtain ⟨A,ha,hc,hb⟩ := hc
  have hl' := ho.1.symm.trans hl
  have hbad (j : ℕ) (hj' : j ∈ A) :
      (I.branch x (m+d*j)).Bad S f δ ∨ (J.branch x (m+d*j)).Bad S f δ := by
    have he : (R:ℝ) = (2:ℝ)^d := by exact_mod_cast hr
    rcases ho.margin_at hi hj (m+d*j) with h | h
    · exact .inl (hb j hj' _ h (by rw [he]; exact branch_scale hl x d j))
    · exact .inr (hb j hj' _ h (by rw [he]; exact branch_scale hl' x d j))
  rcases transfer hi hj hx hd hn ha hc hbad with h | h
  · obtain ⟨p,hp,hq⟩ := member_square hf hM hs hi hl hr h
    exact ⟨p,mem_union_left _ hp,hq⟩
  · obtain ⟨p,hp,hq⟩ := member_square hf hM hs hj hl' hr h
    exact ⟨p,mem_union_right _ hp,hq⟩

#print axioms charged_square
end
end KiwiLean.P5e.Spatial.Tile