import KiwiLean.R403FiniteFan
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Set.Card

/-! # Cancellation and descent of normal fans

A compact convex summand is recovered by the condition that translating
the other summand by a point stays in the sum. In particular, if the
sum and the other summand are centrally symmetric then so is the first
summand. The same applies to exposed faces. A collision of two faces
gives strict decrease of the finite fan.
-/

set_option autoImplicit false

open Set
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403.Zones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : Set E} {f g : E →L[ℝ] ℝ} {x y : E}

private theorem of_translates (ha : IsCompact A) (hc : Convex ℝ A)
    (hb : IsCompact B) (hn : B.Nonempty) (h : ∀ y ∈ B, x+y ∈ A+B) : x ∈ A := by
  by_contra h'
  obtain ⟨l,r,h₁,h₂⟩ := geometric_hahn_banach_closed_point hc ha.isClosed h'
  obtain ⟨y,hy⟩ := face_nonempty hb hn l
  obtain ⟨z,hz,w,hw,he⟩ := h y hy.1
  have hh := congrArg l he
  rw [map_add,map_add] at hh
  exact (add_lt_add_of_lt_of_le ((h₁ z hz).trans h₂) (hy.2 _ hw)).ne hh

omit [NormedSpace ℝ E] in
theorem symmetric_of_reflect {c : E} (h : ∀ x ∈ A, c+c-x ∈ A) :
    CentrallySymmetric A :=
  ⟨c,fun x => ⟨h x,fun hx => by simpa using h _ hx⟩⟩

private theorem symmetric_cancel (ha : IsCompact A) (hc : Convex ℝ A)
    (hb : IsCompact B) (hn : B.Nonempty) (hs : CentrallySymmetric (A+B))
    (ht : CentrallySymmetric B) : CentrallySymmetric A := by
  obtain ⟨c,hc'⟩ := hs
  obtain ⟨d,hd⟩ := ht
  apply symmetric_of_reflect (c := c-d)
  intro x hx
  apply of_translates ha hc hb hn
  intro y hy
  rw [show c-d + (c-d) - x + y = c+c-(x+(d+d-y)) by abel]
  exact (hc' _).mp (add_mem_add hx ((hd _).mp hy))

private theorem sum_iff (hx : x ∈ A) (hy : y ∈ B) :
    x+y ∈ face (A+B) f ↔ x ∈ face A f ∧ y ∈ face B f := by
  constructor
  · intro h
    refine ⟨⟨hx,fun z hz => ?_⟩,⟨hy,fun z hz => ?_⟩⟩
    · simpa only [map_add,add_le_add_iff_right] using h.2 _ (add_mem_add hz hy)
    · simpa only [map_add,add_le_add_iff_left] using h.2 _ (add_mem_add hx hz)
  · rintro ⟨h,k⟩
    refine ⟨add_mem_add hx hy,?_⟩
    rintro _ ⟨a,ha,b,hb,rfl⟩
    rw [map_add,map_add]
    exact add_le_add (h.2 _ ha) (k.2 _ hb)

theorem face_sum (A B : Set E) (f : E →L[ℝ] ℝ) :
    face (A+B) f = face A f + face B f := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx.1
    exact add_mem_add ((sum_iff ha hb).mp hx).1 ((sum_iff ha hb).mp hx).2
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    exact (sum_iff ha.1 hb.1).mpr ⟨ha,hb⟩

private theorem face_coarser (hb : IsCompact B) (hn : B.Nonempty)
    (h : face (A+B) f ⊆ face (A+B) g) : face A f ⊆ face A g := by
  intro x hx
  obtain ⟨y,hy⟩ := face_nonempty hb hn f
  exact ((sum_iff hx.1 hy.1).mp (h ((sum_iff hx.1 hy.1).mpr ⟨hx,hy⟩))).1

theorem fan_drop (hb : IsCompact B) (hn : B.Nonempty) (hf : (fan (A+B)).Finite)
    (h : face (A+B) f ≠ face (A+B) g) (he : face A f = face A g) :
    (fan A).Finite ∧ (fan A).ncard < (fan (A+B)).ncard := by
  let T := face A ∘ Function.invFun (face (A+B))
  have ht (l : E →L[ℝ] ℝ) : T (face (A+B) l) = face A l := by
    have hh := Function.invFun_eq (f := face (A+B)) ⟨l,rfl⟩
    exact (face_coarser hb hn hh.subset).antisymm (face_coarser hb hn hh.symm.subset)
  have heq : fan A = T '' fan (A+B) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨l,rfl⟩
      exact ⟨_,⟨l,rfl⟩,ht l⟩
    · rintro _ ⟨_,⟨l,rfl⟩,rfl⟩
      exact ⟨l,(ht l).symm⟩
  rw [heq]
  refine ⟨hf.image T,lt_of_le_of_ne (ncard_image_le hf) ?_⟩
  intro hcard
  exact h ((injOn_of_ncard_image_eq hcard hf) ⟨f,rfl⟩ ⟨g,rfl⟩ (by rw [ht,ht,he]))

theorem compact_segment (v : E) : IsCompact (segment ℝ (0:E) v) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

omit [NormedSpace ℝ E] in
theorem symmetric_small (h : A.Subsingleton) (hn : A.Nonempty) : CentrallySymmetric A := by
  obtain ⟨a,ha⟩ := hn
  refine symmetric_of_reflect (c := a) fun x hx => ?_
  rw [h hx ha,add_sub_cancel_right]
  exact ha

theorem symmetric_segment (p q : E) : CentrallySymmetric (segment ℝ p q) := by
  refine symmetric_of_reflect (c := (1/2:ℝ) • (p+q)) ?_
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨b,a,hb,ha,by rw [add_comm,hab],?_⟩
  rw [show b = 1-a by linarith]
  module

theorem symmetric_segment_face (p q : E) (f : E →L[ℝ] ℝ) :
    CentrallySymmetric (face (segment ℝ p q) f) := by
  by_cases hv : f p = f q
  · have h0 : ∀ x ∈ segment ℝ p q, f x = f q := by
      rintro _ ⟨a,b,_,_,hab,rfl⟩
      rw [map_add,map_smul,map_smul,hv,smul_eq_mul,smul_eq_mul,← add_mul,hab,one_mul]
    rw [face_of_const (f := f) (fun x hx y hy => (h0 x hx).trans (h0 y hy).symm)]
    exact symmetric_segment _ _
  have hc : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  refine symmetric_small ?_ (face_nonempty hc ⟨p,left_mem_segment _ _ _⟩ f)
  intro x hx y hy
  have he := face_const hx hy
  obtain ⟨a,b,_,_,hab,rfl⟩ := hx.1
  obtain ⟨a',b',_,_,hab',rfl⟩ := hy.1
  simp only [map_add,map_smul,smul_eq_mul,show b = 1-a by linarith,
    show b' = 1-a' by linarith] at he ⊢
  have ha : a = a' := mul_right_cancel₀ (sub_ne_zero.mpr hv) (by linarith)
  rw [ha]

theorem symmetric_faces_of_peel (ha : IsCompact A) (hc : Convex ℝ A)
    {v : E} (hs : ∀ l, CentrallySymmetric (face (A + segment ℝ (0:E) v) l))
    (l : E →L[ℝ] ℝ) : CentrallySymmetric (face A l) := by
  have h := hs l
  rw [face_sum] at h
  exact symmetric_cancel (compact_face ha l) ((exposed A l).convex hc)
    (compact_face (compact_segment v) l)
    (face_nonempty (compact_segment v) ⟨0,left_mem_segment _ _ _⟩ l)
    h (symmetric_segment_face 0 v l)

end KiwiLean.R403.Zones
