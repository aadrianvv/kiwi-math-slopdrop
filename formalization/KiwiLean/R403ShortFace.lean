import KiwiLean.R403ZoneTransport
import Mathlib.Order.Preorder.Finite

/-! # Finding a direction to peel

Take a minimal nonsingleton exposed face F. Maximizing a functional on
F gives either the whole face or one point. If a direction is constant
at the two extrema of a nonconstant functional, adding any multiple of
that direction cannot exchange the two extrema. Thus the direction is
constant on F as well. This supplies all normal directions for the
transport argument, without setting up a face lattice or a rank theory.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403.Zones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K F : Set E} {f g l : E →L[ℝ] ℝ} {p q : E}

private theorem minimal_face (hc : IsCompact K) (hn : K.Nonempty)
    (hf : (fan K).Finite) (h : ¬K.Subsingleton) :
    ∃ f, ¬(face K f).Subsingleton ∧
      ∀ g, face (face K f) g ≠ face K f → (face (face K f) g).Subsingleton := by
  let L := {F ∈ fan K | ¬F.Subsingleton}
  have hL : L.Finite := hf.subset (fun _ hx => hx.1)
  have he : L.Nonempty := ⟨_, ⟨0,rfl⟩, by rwa [face_zero]⟩
  obtain ⟨_, ⟨⟨f,rfl⟩,hF⟩, hmin⟩ := hL.exists_minimal he
  refine ⟨f, hF,fun g hg => ?_⟩
  by_contra h'
  obtain ⟨t,ht⟩ := (lexicographic hc hn hf f g).exists
  have hsub := (exposed (face K f) g).subset
  exact hg (hsub.antisymm (hmin ⟨⟨_,ht⟩,h'⟩ hsub))

/-- The selected maximizer cannot move along the line: every face
encountered is proper and hence a singleton. -/
private theorem fixed_max (hc : IsCompact F) (hf : (fan F).Finite)
    (hm : ∀ g, face F g ≠ F → (face F g).Subsingleton)
    (hp : p ∈ F) (hq : q ∈ face F l) (hlt : l p < l q) (he : g q = g p)
    (t : ℝ) : q ∈ face F (l+t • g) := by
  refine constant_predicate (fun u => q ∈ face F (l+u • g)) (by simpa) (fun u => ?_) t
  have hn : face F (l+u • g) ≠ F := by
    intro h
    have hh : p ∈ face F (l+u • g) := h.symm ▸ hp
    have h' : l q + u * g q ≤ l p + u * g p := hh.2 q hq.1
    rw [he] at h'
    exact hlt.not_ge (le_of_add_le_add_right h')
  filter_upwards [nearby hf (l+u • g) g] with s hs
  obtain ⟨z,hz⟩ := face_nonempty hc ⟨p,hp⟩ (l+u • g+s • g)
  rw [add_smul, ← add_assoc]
  exact ⟨fun h => hs h, fun h => (hm _ hn (hs hz) h) ▸ hz⟩

private theorem fixed_const (hc : IsCompact F) (hf : (fan F).Finite)
    (hm : ∀ g, face F g ≠ F → (face F g).Subsingleton)
    (hp : p ∈ F) (hq : q ∈ face F l) (hlt : l p < l q) (he : g q = g p)
    {x : E} (hx : x ∈ F) : g x = g q := by
  by_contra h
  have hne := sub_ne_zero.mpr h
  let t := (l q - l x + 1) / (g x - g q)
  have ht : l x + t * g x ≤ l q + t * g q := (fixed_max hc hf hm hp hq hlt he t).2 x hx
  have he' : t * (g x - g q) = l q - l x + 1 := div_mul_cancel₀ _ hne
  linarith

/-- A minimal face with extremal endpoints. The final field is the
normal-plane condition needed for transport. -/
structure ShortFace (K : Set E) where
  f : E →L[ℝ] ℝ
  l : E →L[ℝ] ℝ
  p : E
  q : E
  hp : p ∈ face (face K f) l
  hq : q ∈ face (face K f) (-l)
  hlt : l q < l p
  single : (face (face K f) l).Subsingleton
  const : ∀ g : E →L[ℝ] ℝ, g q = g p → ∀ x ∈ face K f, g x = g p

theorem short_face (hc : IsCompact K) (hn : K.Nonempty)
    (hf : (fan K).Finite) (h : ¬K.Subsingleton) : Nonempty (ShortFace K) := by
  obtain ⟨f,hn',hm⟩ := minimal_face hc hn hf h
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hn'
  obtain ⟨l,hl⟩ := exists_positive_form (sub_ne_zero.mpr hxy)
  rw [map_sub] at hl
  have hc' := compact_face hc f
  obtain ⟨p,hp⟩ := face_nonempty hc' ⟨x,hx⟩ l
  obtain ⟨q,hq⟩ := face_nonempty hc' ⟨x,hx⟩ (-l)
  have hlt : l q < l p :=
    lt_of_le_of_lt (neg_le_neg_iff.mp (hq.2 _ hy)) ((sub_pos.mp hl).trans_le (hp.2 _ hx))
  have hs : (face (face K f) l).Subsingleton := by
    apply hm
    intro he
    have hq' := hq.1
    rw [← he] at hq'
    exact hlt.not_ge (hq'.2 p hp.1)
  exact ⟨⟨f,l,p,q,hp,hq,hlt,hs,fun g hg x hx =>
    fixed_const hc' (nested_finite hc hn hf f) hm hq.1 hp hlt hg.symm hx⟩⟩

namespace ShortFace

variable (B : ShortFace K)

def v := B.q - B.p

theorem add_v : B.p+B.v = B.q := by rw [v, add_sub_cancel]

theorem lv : B.l B.v < 0 := by rw [v,map_sub]; exact sub_neg.mpr B.hlt

theorem ne : B.v ≠ 0 := fun h => B.lv.ne (by rw [h,map_zero])

theorem fv : B.f B.v = 0 := by rw [v,map_sub,face_const B.hp.1 B.hq.1,sub_self]

theorem mem : B.p ∈ edgeErosion K B.v := ⟨B.hp.1.1,by rw [B.add_v]; exact B.hq.1.1⟩

theorem all_normals (hc : IsCompact K) (hn : K.Nonempty) (hf : (fan K).Finite)
    (hs : ∀ l, CentrallySymmetric (face K l))
    (g : E →L[ℝ] ℝ) (hg : g B.v = 0) : carries (face K g) B.v := by
  rw [v,map_sub,sub_eq_zero] at hg
  refine transport (f := B.f) hc hn hf hs ⟨B.p,B.hp.1,?_⟩
    (fun x hx y hy => (B.const g hg x hx).trans (B.const g hg y hy).symm)
  rw [B.add_v]
  exact B.hq.1

theorem collapsed : face (edgeErosion K B.v) B.f = {B.p} := by
  have hp : B.p ∈ face (edgeErosion K B.v) B.f :=
    ⟨B.mem,fun y hy => B.hp.1.2 y hy.1⟩
  refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.mpr hp)
  have hx' : x ∈ face K B.f := ⟨hx.1.1,fun y hy =>
    (B.hp.1.2 y hy).trans_eq (face_const hx hp)⟩
  have hx'' : x + B.v ∈ face K B.f :=
    ⟨hx.1.2,fun y hy => by rw [map_add,B.fv,add_zero]; exact hx'.2 _ hy⟩
  have he : B.l B.q ≤ B.l (x+B.v) := neg_le_neg_iff.mp (B.hq.2 _ hx'')
  rw [map_add,v,map_sub] at he
  exact B.single (show x ∈ face (face K B.f) B.l from
    ⟨hx',fun y hy => (B.hp.2 _ hy).trans (by linarith)⟩) B.hp

theorem collision (hc : IsCompact K) (hn : K.Nonempty) (hf : (fan K).Finite) :
    ∃ g, face K B.f ≠ face K g ∧
      face (edgeErosion K B.v) B.f = face (edgeErosion K B.v) g := by
  obtain ⟨t,ht⟩ := (lexicographic hc hn hf B.f B.l).exists
  let g := B.f+t • B.l
  have he : face K g = {B.p} := ht.trans (B.single.eq_singleton_of_mem B.hp)
  have hp : B.p ∈ face K g := he.symm ▸ mem_singleton _
  refine ⟨g, ?_, ?_⟩
  · intro h
    have hq := B.hq.1
    rw [h,he,mem_singleton_iff] at hq
    exact B.hlt.ne (congrArg B.l hq)
  · rw [B.collapsed]
    have hp' : B.p ∈ face (edgeErosion K B.v) g := ⟨B.mem, fun y hy => hp.2 y hy.1⟩
    refine Subset.antisymm (singleton_subset_iff.mpr hp') ?_
    intro x hx
    rw [← he]
    exact ⟨hx.1.1,fun y hy => (hp.2 y hy).trans_eq (face_const hx hp')⟩

end ShortFace
end KiwiLean.R403.Zones
