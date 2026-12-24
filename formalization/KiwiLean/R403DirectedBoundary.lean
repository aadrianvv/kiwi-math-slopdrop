import KiwiLean.R403SupportingPlanes

/-! # The codimension-two boundary symbol

At a ridge we move by t m + t² n. The height constraint tests the
sign of the second-order component n. All transverse constraints test
the first-order component m; we may take m to be generic. This direct
path replaces an iterated limiting argument and yields sets in the
single joint variable s + θ.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Classical
noncomputable section
namespace KiwiLean.R403

variable {E T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {K : Set E}

/-- Pull a set in the joint frequency variable back to the fibre at s. -/
def fibreCut (s : E) (D : Set E) : Set E := {θ | s+θ ∈ D}

omit [NormedSpace ℝ E] in
theorem measurable_fibreCut [MeasurableSpace E] [BorelSpace E] {D : Set E}
    (hd : MeasurableSet D) (s : E) : MeasurableSet (fibreCut s D) :=
  hd.preimage (continuous_const.add continuous_id).measurable

namespace Slab

variable (S : Slab E T ι)

/-- Generic motion in the first supporting plane. -/
def RegularMotion (m : E) : Prop := S.height m = 0 ∧ ∀ i, S.wall i m ≠ 0

def directed (m z : E) : Prop :=
  ∀ i, S.wall i z < S.cap i ∨ (S.wall i z = S.cap i ∧ S.wall i m < 0)

def middle (m : E) : Set E :=
  {z | 0 < S.height z ∧ S.height z < S.width ∧ S.directed m z}

def border (m : E) (b : ℝ) : Set E :=
  {z | S.height z = b ∧ S.directed m z}

theorem disjoint_middle_border (m : E) {b : ℝ} (hb : b = 0 ∨ b = S.width) :
    Disjoint (S.middle m) (S.border m b) := by
  refine disjoint_left.mpr fun z hz hb' => ?_
  rcases hb with rfl | rfl
  · exact hz.1.ne' hb'.1
  · exact hz.2.1.ne hb'.1

theorem RegularMotion.neg {m : E} (h : S.RegularMotion m) : S.RegularMotion (-m) :=
  ⟨by rw [map_neg,h.1,neg_zero],fun i => by rw [map_neg]; exact neg_ne_zero.mpr (h.2 i)⟩

theorem directed_closed {m z : E} (h : S.directed m z) (i : ι) :
    S.wall i z ≤ S.cap i := (h i).elim LT.lt.le (fun he => he.1.le)

theorem border_mem (hk : S.ClosedDescription K) {m z : E} {b : ℝ}
    (hb : b = 0 ∨ b = S.width) (hz : z ∈ S.border m b) : S.p + z ∈ K := by
  apply (hk _).mpr
  rw [hz.1]
  refine ⟨?_,?_, S.directed_closed hz.2⟩ <;> rcases hb with rfl|rfl <;>
    first | exact le_rfl | exact S.pos.le

private theorem curved_sign (a b c : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < a+t*(b+t*c) ↔ 0 < a ∨ (a = 0 ∧ (0 < b ∨ (b = 0 ∧ 0 < c))) := by
  have hc : ContinuousAt (fun t : ℝ => a+t*(b+t*c)) 0 := by fun_prop
  have hd : ContinuousAt (fun t : ℝ => b+t*c) 0 := by fun_prop
  rcases lt_trichotomy 0 a with ha|rfl|ha
  · filter_upwards [((continuousAt_const (y := 0)).eventually_lt hc
      (by simpa using ha)).filter_mono nhdsWithin_le_nhds] with t ht
    exact iff_of_true ht (Or.inl ha)
  · rcases lt_trichotomy 0 b with hb|rfl|hb
    · filter_upwards [((continuousAt_const (y := 0)).eventually_lt hd
        (by simpa using hb)).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
        with t ht hpos
      simpa [hb] using mul_pos (show 0 < t from hpos) ht
    · filter_upwards [eventually_mem_nhdsWithin] with t hpos
      simp only [zero_add,lt_self_iff_false,false_or,true_and,
        mul_pos_iff_of_pos_left (show 0 < t from hpos)]
    · filter_upwards [(hd.eventually_lt (continuousAt_const (y := 0))
        (by simpa using hb)).filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin]
        with t ht hpos
      simp [hb.ne,hb.not_gt,mul_pos_iff_of_pos_left (show 0 < t from hpos),ht.not_gt]
  · filter_upwards [(hc.eventually_lt (continuousAt_const (y := 0))
      (by simpa using ha)).filter_mono nhdsWithin_le_nhds] with t ht
    exact iff_of_false ht.not_gt (by simp [ha.not_gt,ha.ne])

private theorem curved_interval (x y b w : ℝ) (hw : 0 < w)
    (hy : (0 < y ∧ b = 0) ∨ (y < 0 ∧ b = w)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (0 < x+t*(t*y) ∧ x+t*(t*y) < w) ↔ (0 < x ∧ x < w) ∨ x = b := by
  filter_upwards [curved_sign x 0 y,curved_sign (w-x) 0 (-y)] with t h₁ h₂
  rw [zero_add,mul_neg,mul_neg,← sub_eq_add_neg,← sub_add_eq_sub_sub,sub_pos] at h₂
  rw [zero_add] at h₁
  rw [h₁,h₂]
  rcases hy with ⟨hp,rfl⟩ | ⟨hn,rfl⟩
  · simp only [hp,lt_self_iff_false,false_or,and_true,neg_pos,
      hp.not_gt,and_false,or_false,sub_pos]
    grind
  · simp only [hn.not_gt,lt_self_iff_false,false_or,and_false,
      or_false,neg_pos,hn,and_true,sub_pos,sub_eq_zero]
    grind

variable [Finite ι] {m : E}

theorem curved_wall (hm : S.RegularMotion m) (z n : E) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, S.clear (z + t • (m+t • n)) ↔ S.directed m z := by
  suffices hh : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      S.wall i (z+t • (m+t • n)) < S.cap i ↔
        S.wall i z < S.cap i ∨ S.wall i z = S.cap i ∧ S.wall i m < 0 from
    hh.mono fun _ h => forall_congr' h
  apply eventually_all.mpr
  intro i
  filter_upwards [curved_sign (S.cap i - S.wall i z) (-(S.wall i m)) (-(S.wall i n))] with t h
  rw [map_add,map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul]
  rw [mul_neg,← neg_add, mul_neg,← sub_eq_add_neg,← sub_add_eq_sub_sub,sub_pos] at h
  simp only [sub_pos,sub_eq_zero,neg_pos,neg_eq_zero,hm.2 i,false_and,or_false] at h
  rw [eq_comm (a := S.wall i z)]
  exact h

/-- Complete one-sided symbol, before invoking the spectral measure. -/
theorem curved_stable (hK : S.Describes K) (hm : S.RegularMotion m)
    {n : E} {b : ℝ} (hn : (0 < S.height n ∧ b = 0) ∨ (S.height n < 0 ∧ b = S.width))
    (s θ : E) : ∀ᶠ t : ℝ in 𝓝[>] 0,
      θ ∈ ray K (S.p+s) m n t t ↔
        θ ∈ fibreCut s (S.middle m ∪ S.border m b) := by
  filter_upwards [curved_interval (S.height (s+θ)) (S.height n) b S.width S.pos hn,
    S.curved_wall hm (s+θ) n] with t hh hclear
  rw [mem_ray_iff,add_assoc S.p,add_assoc S.p,hK,map_add,map_smul,smul_eq_mul,map_add S.height m,
    hm.1,zero_add,map_smul,smul_eq_mul,hclear,← and_assoc,hh,or_and_right]
  rw [and_assoc]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_directed (m : E) : MeasurableSet {z | S.directed m z} := by
  unfold directed
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases hi : S.wall i m < 0
  · simp only [hi,and_true,← le_iff_lt_or_eq]
    exact (isClosed_le (S.wall i).continuous continuous_const).measurableSet
  · simp only [hi,and_false,or_false]
    exact (isOpen_lt (S.wall i).continuous continuous_const).measurableSet

theorem measurable_middle (m : E) : MeasurableSet (S.middle m) :=
  (isOpen_lt continuous_const S.height.continuous).measurableSet.inter
    ((isOpen_lt S.height.continuous continuous_const).measurableSet.inter
      (S.measurable_directed m))

theorem measurable_border (m : E) (b : ℝ) : MeasurableSet (S.border m b) :=
  (isClosed_eq S.height.continuous continuous_const).measurableSet.inter
    (S.measurable_directed m)

end Slab
end KiwiLean.R403
