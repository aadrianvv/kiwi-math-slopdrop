module

public import KiwiLean.R420.Separator

public section

/-! # A nontrivial lift forces a crease in the row space

The extra coordinate is affine on every regular closed star. Neighboring
regular stars overlap on a spanning set. The positive and negative sides
of the separating hyperplane therefore carry two affine forms, agreeing
on the hyperplane. Their difference is a nonzero multiple of its height.
-/
namespace KiwiLean.R420
open Module
set_option autoImplicit false

variable {V T : Type*} [Fintype V] {B L : Submodule ℝ (V → ℝ)}
    {adj : V → V → Prop} {C : V → Prop} {z : V → ℝ}

structure Separates (adj : V → V → Prop) (h : V → ℝ) : Prop where
  pos : ∃ v, 0 < h v
  neg : ∃ w, h w < 0
  noCross : ∀ v w, 0 < h v → h w < 0 → ¬ adj v w

namespace PolyGraph
variable (P : PolyGraph B adj) (flat : Flat B C)
    (notBase : z ∉ B) (onFlat : ∃ b ∈ B, ∀ v, C v → z v = b v)
    (localFit : ∀ v, ¬ C v → ∃ b ∈ B, ∀ w, adj v w → z w = b w)
include P

omit [Fintype V] in
private theorem labels (y : V → V → ℝ) (base : ∀ v, y v ∈ B)
    (fit : ∀ v, ¬ C v → ∀ w, adj v w → z w = y v w) : Labelled adj C y := by
  intro v w ov ow e
  apply sub_eq_zero.mp
  apply P.overlap _ _ e _ (B.sub_mem (base v) (base w))
  intro i vi wi
  rw [Pi.sub_apply,← fit v ov i vi,← fit w ow i wi,sub_self]

include flat notBase onFlat in
omit [Fintype V] in
private theorem distinct (y : V → V → ℝ) (base : ∀ v, y v ∈ B)
    (fit : ∀ v, ¬ C v → ∀ w, adj v w → z w = y v w) :
    ∃ u v, ¬ C u ∧ ¬ C v ∧ y u ≠ y v := by
  have some : ∃ u, ¬ C u := by
    obtain ⟨b,hb,e⟩ := onFlat
    by_contra! h
    exact notBase ((funext fun i => e i (h i)).symm ▸ hb)
  obtain ⟨u,ou⟩ := some
  obtain ⟨h,hh,hu⟩ := flat.orient ou
  by_contra! same
  have e : z = y u := by
    funext w
    by_cases hw : C w
    · obtain ⟨i,wi,lt⟩ := P.rise _ hh.1 w u (by rwa [hh.2 _ hw])
      have oi : ¬ C i := fun hi => lt.ne ((hh.2 _ hw).trans (hh.2 _ hi).symm)
      rw [same _ _ ou oi]
      exact fit i oi w (P.symm _ _ wi)
    rw [same _ _ ou hw]
    exact fit w hw w (P.refl _)
  exact notBase (e.symm ▸ base _)

include flat notBase onFlat localFit in
theorem crease (le : B ≤ L) (mem : z ∈ L) :
    ∃ h ∈ B, Separates adj h ∧ (fun i => max (h i) 0) ∈ L := by
  classical
  have allFit (v) : ∃ b ∈ B, ¬ C v → ∀ w, adj v w → z w = b w := by
    by_cases hv : C v
    · exact ⟨0,B.zero_mem,fun h => (h hv).elim⟩
    obtain ⟨b,hb,e⟩ := localFit v hv
    exact ⟨b,hb,fun _ => e⟩
  choose y base fit using allFit
  have label := P.labels y base fit
  obtain ⟨u,v,ou,ov,diff⟩ := P.distinct flat notBase onFlat y base fit
  obtain ⟨h,hh,hu⟩ := flat.orient ou
  have hv : h v < 0 := (P.separates flat label ou ov diff hh hu ov).lt_or_gt.resolve_right
    (fun pos => diff (P.agree label hh hu pos))
  have pos (i) (hi : 0 < h i) := P.agree label hh hu hi
  have neg (i) (hi : h i < 0) : y v = y i :=
    P.agree label ((FlatForms B C).neg_mem hh) (neg_pos.mpr hv) (neg_pos.mpr hi)
  have no (i j) (hi : 0 < h i) (hj : h j < 0) (e : adj i j) : False :=
    diff ((pos _ hi).trans ((label i j (fun a => hi.ne' (hh.2 _ a))
      (fun a => hj.ne (hh.2 _ a)) e).trans (neg _ hj).symm))
  have plus (w) (hw : 0 ≤ h w) : z w = y u w := by
    by_cases e : 0 < h w
    · rw [pos w e]
      exact fit w (fun a => e.ne' (hh.2 _ a)) _ (P.refl _)
    obtain ⟨j,wj,lt⟩ := P.rise _ hh.1 w u (lt_of_le_of_lt (not_lt.mp e) hu)
    have a := hw.trans_lt lt
    rw [pos j a]
    exact fit j (fun b => a.ne' (hh.2 _ b)) _ (P.symm _ _ wj)
  have minus (w) (hw : h w ≤ 0) : z w = y v w := by
    by_cases e : h w < 0
    · rw [neg w e]
      exact fit w (fun a => e.ne (hh.2 _ a)) _ (P.refl _)
    obtain ⟨j,wj,lt⟩ := P.rise _ (B.neg_mem hh.1) w v
      (neg_lt_neg (hv.trans_le (not_lt.mp e)))
    have a := (neg_lt_neg_iff.mp lt).trans_le hw
    rw [neg j a]
    exact fit j (fun b => a.ne (hh.2 _ b)) _ (P.symm _ _ wj)
  have delta : y u - y v ∈ FlatForms B C := by
    refine ⟨B.sub_mem (base _) (base _),fun w hw => ?_⟩
    rw [Pi.sub_apply,← plus w (hh.2 _ hw).ge,← minus w (hh.2 _ hw).le,sub_self]
  obtain ⟨c,eq⟩ := P.proportional flat label ou ov diff hh hu delta
  have nz : c ≠ 0 := fun h => diff (sub_eq_zero.mp (eq.trans (by rw [h,zero_smul])))
  refine ⟨h,hh.1,⟨⟨u,hu⟩,⟨v,hv⟩,no⟩,?_⟩
  have id : (fun i => max (h i) 0) = c⁻¹ • (z-y v) := by
    funext i
    rw [Pi.smul_apply,Pi.sub_apply]
    rcases le_total 0 (h i) with k|k
    · rw [max_eq_left k,plus i k,← Pi.sub_apply,eq,Pi.smul_apply,inv_smul_smul₀ nz]
    rw [max_eq_right k,minus i k,sub_self,smul_zero]
  rw [id]
  exact L.smul_mem _ (L.sub_mem mem (le (base _)))

end PolyGraph

variable [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T] [Nontrivial T]

theorem Lifted.crease (P : Lifted B adj T) (G : PolyGraph B adj) (le : B ≤ L)
    (rows : ∀ x, (fun i => P.z i x) ∈ L) :
    ∃ h ∈ B, Separates adj h ∧ (fun i => max (h i) 0) ∈ L := by
  obtain ⟨E,m⟩ := P.minimal_exists
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.2.1
  have flat : Flat B (P.Cone E) := by
    intro w out
    obtain ⟨b,hb,hc,ne⟩ := Lifted.cone_flat G.refl G.star w out
    exact ⟨b,⟨hb,hc⟩,ne⟩
  apply G.crease flat (fun e => nz (P.independent x e)) (Lifted.interpolate hx) _ le (rows x)
  intro w out
  exact ((m.dichotomy G.refl G.star w).resolve_right out) hx

#print axioms Lifted.crease
end KiwiLean.R420
