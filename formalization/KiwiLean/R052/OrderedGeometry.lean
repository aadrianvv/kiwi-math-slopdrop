module

public import KiwiLean.R052.Geometry
public import KiwiLean.R052.Order
public import Mathlib.Analysis.Convex.Join

@[expose] public section

open Finset Module
open scoped Classical
namespace KiwiLean.R052

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Positive multiples of a convex set form a convex set. -/
private theorem convex_positive_multiples {T : Set V} (hT : Convex ℝ T) :
    Convex ℝ {z | ∃ u ∈ T, ∃ t : ℝ, 0 < t ∧ t • u = z} := by
  rintro _ ⟨u,hu,t,ht,rfl⟩ _ ⟨v,hv,s,hs,rfl⟩ a b ha hb hab
  obtain ⟨w,hw,eq⟩ := hT.exists_mem_add_smul_eq hu hv
    (mul_nonneg ha ht.le) (mul_nonneg hb hs.le)
  refine ⟨w,hw,a * t + b * s,?_,by rw [smul_smul,smul_smul,eq]⟩
  rcases ha.eq_or_lt with h|h
  · have hb' : b = 1 := by linarith
    simpa [← h,hb'] using hs
  exact add_pos_of_pos_of_nonneg (mul_pos h ht) (mul_nonneg hb hs.le)

variable [FiniteDimensional ℝ V]

/-- After translating by `-x`, all other points in the hull lie on positive rays
through the hull of the other generators. This convex set of rays avoids zero. -/
theorem ambient_extreme {P S : Finset V} {x : V} (hx : x ∈ S)
    (out : x ∉ (ambient P).cl (S.erase x)) :
    x ∉ (ambient P).cl (((ambient P).cl S).erase x) := by
  let T := (fun z : V => z + x) ⁻¹' convexHull ℝ (↑(S.erase x) : Set V)
  let C := {z : V | ∃ u ∈ T, ∃ t : ℝ, 0 < t ∧ t • u = z}
  have cv : Convex ℝ C := convex_positive_multiples
    ((convex_convexHull ℝ _).translate_preimage_left x)
  have sub : (↑(((ambient P).cl S).erase x) : Set V) ⊆ (fun z => z + -x) ⁻¹' C := by
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    have hm := (mem_cl.mp hz).2
    rw [← insert_erase hx,coe_insert] at hm
    rcases (↑(S.erase x) : Set V).eq_empty_or_nonempty with h|h
    · simp [h,hne] at hm
    rw [convexHull_insert h,convexJoin_singleton_left] at hm
    obtain ⟨u,hu,a,b,_,hb,hab,eq⟩ := Set.mem_iUnion₂.mp hm
    rw [Convex.combo_eq_smul_sub_add hab] at eq
    refine ⟨u - x,?_,b,?_,?_⟩
    · simpa [T] using hu
    · exact hb.lt_of_ne (fun h => hne (by simpa [← h] using eq.symm))
    · simp [← eq]
  intro hm
  obtain ⟨xp,hx'⟩ := mem_cl.mp hm
  have zero : (0 : V) ∈ C := by
    have hz : x + -x ∈ C := convexHull_min sub (cv.translate_preimage_left (-x)) hx'
    simpa using hz
  obtain ⟨u,hu,t,ht,h⟩ := zero
  have hu0 := (smul_eq_zero.mp h).resolve_left ht.ne'
  apply out
  refine mem_cl.mpr ⟨xp,?_⟩
  simpa [T,hu0] using hu

/-- Order a finite configuration by the ranks of a separating linear functional. -/
theorem ordered_ambient (P : Finset V) : ∃ f : V → ℕ, OrderedHull (ambient P) f := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  let I := {p : P × P // p.1 ≠ p.2}
  obtain ⟨g,hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : I => p.val.1.val - p.val.2.val)
    (fun p => sub_ne_zero.mpr (fun e => p.property (Subtype.ext e)))
  have inj : Set.InjOn g ↑P := by
    intro x hx y hy eq
    by_contra hn
    let i : I := ⟨(⟨x,hx⟩,⟨y,hy⟩),fun e => hn (congrArg Subtype.val e)⟩
    apply hg i
    change g (x-y) = 0
    rw [map_sub,eq,sub_self]
  let L := fun x => P.filter (fun y => g y ≤ g x)
  have mono {x y : V} (h : g x ≤ g y) : L x ⊆ L y := by
    intro z hz
    obtain ⟨hp,le⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hp,le.trans h⟩
  have strict {x y : V} (hy : y ∈ P) (h : g x < g y) : (L x).card < (L y).card := by
    refine card_lt_card ⟨mono h.le,fun sub => h.not_ge ?_⟩
    exact (mem_filter.mp (sub (mem_filter.mpr ⟨hy,le_rfl⟩))).2
  refine ⟨fun x => (L x).card,?_,?_,fun _ _ _ hx => ambient_extreme hx⟩
  · intro x hx y hy eq
    exact inj hx hy (le_antisymm (le_of_not_gt (fun h => (strict hx h).ne eq.symm))
      (le_of_not_gt (fun h => (strict hy h).ne eq)))
  · intro S _ y hy
    have hm := (mem_cl.mp hy).2
    have lo : ∃ a ∈ S, g a ≤ g y := by
      by_contra! h
      exact lt_irrefl _ (convexHull_min (fun z hz => h z hz)
        (convex_halfSpace_gt g.isLinear (g y)) hm)
    have hi : ∃ b ∈ S, g y ≤ g b := by
      by_contra! h
      exact lt_irrefl _ (convexHull_min (fun z hz => h z hz)
        (convex_halfSpace_lt g.isLinear (g y)) hm)
    obtain ⟨a,ha,la⟩ := lo
    obtain ⟨b,hb,lb⟩ := hi
    exact ⟨a,ha,b,hb,card_le_card (mono la),card_le_card (mono lb)⟩

#print axioms ordered_ambient

end KiwiLean.R052
