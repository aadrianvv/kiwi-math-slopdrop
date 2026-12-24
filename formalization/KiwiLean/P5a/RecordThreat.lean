import KiwiLean.P5a.RecordGeometry
import KiwiLean.P5a.RecordContract

/-! Conversion to the two-clock convention in which the number of
remaining steps decreases. All thresholds are arbitrary real numbers. -/
namespace KiwiLean.P5a.Replay
open Finset Crossing Crossing.Dual Crossing.Dual.Launch
open scoped Classical
noncomputable section

variable {N k u i : ℕ} {R d K A : ℝ} {w : Fin N → Bool} {p : Proposal}

def back (w : Fin N → Bool) (k : ℕ) : Word := (List.ofFn w).drop k
def chrono (w : Fin N → Bool) : Word := (List.ofFn w).reverse

@[simp] theorem chrono_length (w : Fin N → Bool) : (chrono w).length = N := by simp [chrono]

theorem history (w : Fin N → Bool) (hi : i < N) :
    ((chrono w).take i).reverse = back w (N-1-i+1) := by
  rw [chrono,List.take_reverse,List.reverse_reverse,List.length_ofFn,
    show N-i = N-1-i+1 by omega]
  rfl

theorem site_back (w : Fin N → Bool) (R : ℝ) (hk : k ≤ N) :
    site R N (expand w) k = R * (height true (back w k) : ℝ) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have he : back w N = [] := List.drop_eq_nil_iff.mpr (by simp)
    simp [site,he,height]
  | of_succ j hj ih =>
    have hh : site R N (expand w) j =
        (if expand w j then R else -R) + site R N (expand w) (j+1) :=
      sum_eq_sum_Ico_succ_bot hj _
    have hl : j < (List.ofFn w).length := by simpa using hj
    rw [hh,ih,back,back,List.drop_eq_getElem_cons hl,height,List.getElem_ofFn]
    rw [expand,dite_eq_left hj]
    cases w ⟨j,hj⟩ <;> simp [inc] <;> ring

theorem site_back_diff (w : Fin N → Bool) (R : ℝ) (hk : k+i ≤ N) :
    R * (height true ((back w k).take i) : ℝ) =
      site R N (expand w) k - site R N (expand w) (k+i) := by
  have he : height true ((back w k).take i) + height true (back w (k+i)) =
      height true (back w k) := by
    rw [← height_add,back,back,← List.drop_drop,List.take_append_drop]
  rw [site_back w R (show k ≤ N by omega),site_back w R hk,← he,Int.cast_add]
  ring

private theorem threat_interval (hR : 0 < R) (hu : k < u) (hn : u < N)
    (hp : live p) (ht : p ∈ threat R d N (expand w) k u)
    (i : ℕ) (hi : i ≤ u-k) :
    let a (j : ℕ) := (height true ((back w (k+1)).take j) : ℝ);
    -(1+p.1/R) ≤ a (u-k) - a i ∧ a (u-k) - a i ≤ 1+p.2/R := by
  dsimp only
  have hh : site R N (expand w) (u+1)-R-p.1 < site R N (expand w) (k+1+i) ∧
      site R N (expand w) (k+1+i) < site R N (expand w) (u+1)+R+p.2 := by
    rcases hi.eq_or_lt with he|he
    · rw [show k+1+i = u+1 by omega]
      constructor <;> linarith [hp.1,hp.2]
    · exact ht.2 _ (by omega) (by omega)
  have he := site_back_diff (k := k+1) (i := u-k) w R (by omega)
  rw [show k+1+(u-k) = u+1 by omega] at he
  have hf := site_back_diff (k := k+1) (i := i) w R (by omega)
  constructor
  · apply le_of_mul_le_mul_left _ hR
    rw [mul_neg,mul_add,mul_one,mul_div_cancel₀ _ hR.ne',mul_sub,he,hf]
    linarith only [hh.1]
  · apply le_of_mul_le_mul_left _ hR
    rw [mul_sub,he,hf,mul_add,mul_one,mul_div_cancel₀ _ hR.ne']
    linarith only [hh.2]

theorem threat_tests (hR : 0 < R) (hu : k < u) (hn : u < N)
    (hp : live p) (ht : p ∈ threat R d N (expand w) k u) :
    Confined (back w (k+1)) (2+(p.1+p.2)/R) (u-k) ∧
    Low (decide (p.2 ≤ p.1)) (back w (k+1)) (1+min p.1 p.2/R) (u-k) := by
  have hf := threat_interval hR hu hn hp ht
  constructor
  · intro j hj
    have hz := hf 0 (Nat.zero_le _)
    simp only [List.take_zero,height,Int.cast_zero,sub_zero] at hz
    rw [abs_le,add_div]
    constructor <;> linarith only [(hf j hj).1,(hf j hj).2,hz.1,hz.2]
  · intro j hj
    by_cases h : p.2 ≤ p.1
    · simpa only [decide_eq_true h,min_eq_right h] using (hf j hj).2
    · rw [decide_eq_false h,min_eq_left (le_of_not_ge h),height_flip,height_flip,
        Int.cast_neg,Int.cast_neg]
      linarith only [(hf j hj).1]

theorem control_slot (hR : 0 < R) (_hk : k < N) (ha : 0 ≤ A) (hK : 0 ≤ K)
    (hs : Safe K (back w (k+1)))
    (hl : ∃ q v : Word, back w (k+1) = q ++ v ∧ Safe A q ∧ Wide K q) (d : ℝ) :
    controlled R d (25+8*A) N k (expand w) := by
  intro p hp
  let S := (Ioo k N).filter (fun u ↦ p ∈ threat R d N (expand w) k u)
  let f (u : ℕ) := u-k
  let D := 2+(p.1+p.2)/R
  let E := 1+min p.1 p.2/R
  have hm (u : ℕ) (hu : u ∈ S) : (k < u ∧ u < N) ∧ p ∈ threat R d N (expand w) k u :=
    ⟨mem_Ioo.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
  have hinj : Set.InjOn f ↑S := by
    intro i hi j hj he
    have h₁ := (hm i hi).1
    have h₂ := (hm j hj).1
    unfold f at he
    omega
  have h₁ (i : ℕ) (hi : i ∈ S.image f) : i ≤ (back w (k+1)).length ∧
      Confined (back w (k+1)) D i ∧ Low (decide (p.2 ≤ p.1)) (back w (k+1)) E i := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨⟨hku,huN⟩,ht⟩ := hm u hu
    exact ⟨by simp only [f,back,List.length_drop,List.length_ofFn]; omega,
      threat_tests hR hku huN hp ht⟩
  have hD : 1 ≤ D := by
    have hp₁ := hp.1; have hp₂ := hp.2
    exact le_trans (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right (by positivity))
  obtain ⟨q,v,he,hq,hw⟩ := hl
  rw [he] at hs h₁
  have hh := count_all_scales hs hq hw ha hK (show 0 ≤ D by linarith)
    (fun i hi ↦ (h₁ i hi).1) (fun i hi ↦ (h₁ i hi).2.1) (fun i hi ↦ (h₁ i hi).2.2)
  rw [card_image_of_injOn hinj] at hh
  have hE : 1 ≤ (1+E)^2 := by
    have he' : 0 ≤ E := by
      have hp₁ := hp.1; have hp₂ := hp.2
      unfold E; positivity
    exact one_le_pow₀ (le_add_of_nonneg_right he')
  have hmul := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha hD) (sq_nonneg (1+E))
  have hone := one_le_mul_of_one_le_of_one_le hD hE
  change (S.card:ℝ) ≤ (25+8*A)*D*(2+min p.1 p.2/R)^2
  rw [show 2+min p.1 p.2/R = 1+E by unfold E; ring]
  linarith only [hh,hmul,hone]

#print axioms control_slot
end
end KiwiLean.P5a.Replay
