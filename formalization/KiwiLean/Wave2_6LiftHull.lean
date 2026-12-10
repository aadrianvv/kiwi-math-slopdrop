module

public import KiwiLean.Wave2_6LiftData
public import KiwiLean.Wave2_6Orthants
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
namespace KiwiLean.Wave2_6

open Set Finset

/-- A convex set containing every generating point on a maximal level of a
linear functional also contains all points of the hull on that level. -/
theorem mem_convexHull_at_max {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S B : Set E} (hB : Convex ℝ B) (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hmax : ∀ p ∈ S, f p ≤ c) (hface : ∀ p ∈ S, f p = c → p ∈ B)
    {x : E} (hx : x ∈ convexHull ℝ S) (hxmax : f x = c) : x ∈ B := by
  let U : Set E := {p | f p ≤ c ∧ (f p = c → p ∈ B)}
  have hU : Convex ℝ U := by
    intro u hu v hv a b ha hb hab
    change f u ≤ c ∧ (f u = c → u ∈ B) at hu
    change f v ≤ c ∧ (f v = c → v ∈ B) at hv
    change f (a • u + b • v) ≤ c ∧ (f (a • u + b • v) = c → a • u + b • v ∈ B)
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith only [hab, ha0]
      simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using hv
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith only [hab, hb0]
      simpa only [ha1, hb0, one_smul, zero_smul, add_zero] using hu
    have hf : f (a • u + b • v) = a * f u + b * f v := by
      simp only [map_add, map_smul, smul_eq_mul]
    have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    have hau := mul_le_mul_of_nonneg_left hu.1 ha
    have hbv := mul_le_mul_of_nonneg_left hv.1 hb
    refine ⟨?_, ?_⟩
    · rw [hf, ← hc]
      exact add_le_add hau hbv
    · intro h
      have hu' : f u = c := by
        by_contra! hne
        have hl := mul_lt_mul_of_pos_left (lt_of_le_of_ne hu.1 hne)
          (lt_of_le_of_ne ha (Ne.symm ha0))
        have hbad := add_lt_add_of_lt_of_le hl hbv
        rw [← hf, hc, h] at hbad
        exact (lt_irrefl c) hbad
      have hv' : f v = c := by
        by_contra! hne
        have hl := mul_lt_mul_of_pos_left (lt_of_le_of_ne hv.1 hne)
          (lt_of_le_of_ne hb (Ne.symm hb0))
        have hbad := add_lt_add_of_le_of_lt hau hl
        rw [← hf, hc, h] at hbad
        exact (lt_irrefl c) hbad
      exact hB (hu.2 hu') (hv.2 hv') ha hb hab
  have hsub : S ⊆ U := fun p hp => ⟨hmax p hp, hface p hp⟩
  exact (convexHull_min hsub hU hx).2 hxmax

section Lift
variable {r : ℕ} {Qplus Qminus : Finset Point4}

/-- A lifted generator belongs to the base or to one of the two nonzero
orthants. -/
theorem mem_liftGenerators_split {p : ZLift r} :
    p ∈ liftGenerators r Qplus Qminus ↔
      (p.1 ∈ V4 ∧ p.2 = 0) ∨
        (p.1 ∈ Qplus ∧ p.2 ∈ positiveCorners r) ∨
        (p.1 ∈ Qminus ∧ p.2 ∈ negativeCorners r) := by
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hu | hn
    · rcases Finset.mem_union.mp hu with hb | hp
      · obtain ⟨hv,h0⟩ := Finset.mem_product.mp hb
        exact Or.inl ⟨hv,Finset.mem_singleton.mp h0⟩
      · exact Or.inr (Or.inl (Finset.mem_product.mp hp))
    · exact Or.inr (Or.inr (Finset.mem_product.mp hn))
  · rintro (⟨hv,h0⟩ | hp | hn)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_product.mpr
        ⟨hv,Finset.mem_singleton.mpr h0⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_product.mpr hp))
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr hn)

private theorem generator_height_cases {p : ZLift r} (hp : p ∈ liftGenerators r Qplus Qminus)
    (i : Fin r) : p.2 i = -1 ∨ p.2 i = 0 ∨ p.2 i = 1 := by
  rcases mem_liftGenerators_split.mp hp with ⟨_,h0⟩ | ⟨_,hplus⟩ | ⟨_,hminus⟩
  · exact Or.inr (Or.inl (by rw [h0]; rfl))
  · exact Or.inr ((mem_positiveCorners_iff.mp hplus).2 i)
  · rcases (mem_negativeCorners_iff.mp hminus).2 i with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

private def heightLinear (i : Fin r) : RLift r →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (LinearMap.snd ℝ (Fin 4 → ℝ) (Fin r → ℝ))

/-- Every height coordinate of the lifted hull is between −1 and 1. -/
theorem liftHull_height_bounds {p : RLift r} (hp : p ∈ liftHull r Qplus Qminus)
    (i : Fin r) : (-1 : ℝ) ≤ p.2 i ∧ p.2 i ≤ 1 := by
  let f := heightLinear i
  have hs : liftEmbed '' (liftGenerators r Qplus Qminus : Set (ZLift r)) ⊆
      f ⁻¹' Set.Icc (-1) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    change (-1 : ℝ) ≤ (z.2 i : ℝ) ∧ (z.2 i : ℝ) ≤ 1
    rcases generator_height_cases hz i with he | he | he <;> rw [he] <;> norm_num
  exact convexHull_min hs ((convex_Icc (-1 : ℝ) 1).linear_preimage f) hp

/-- The projection of the lift is contained in the original four-dimensional hull. -/
theorem liftHull_fst_mem
    (hplus : Qplus ⊆ V4 ∪ E4) (hminus : Qminus ⊆ V4 ∪ E4)
    {p : RLift r} (hp : p ∈ liftHull r Qplus Qminus) : p.1 ∈ hull4 := by
  let fst : RLift r →ₗ[ℝ] (Fin 4 → ℝ) := LinearMap.fst ℝ _ _
  have hs : liftEmbed '' (liftGenerators r Qplus Qminus : Set (ZLift r)) ⊆ fst ⁻¹' hull4 := by
    rintro _ ⟨z,hz,rfl⟩
    change realPoint4 z.1 ∈ hull4
    apply (mem_hull4_iff z.1).mpr
    rcases mem_liftGenerators_split.mp hz with ⟨hv,_⟩ | ⟨hq,_⟩ | ⟨hq,_⟩
    · exact Or.inl hv
    · exact Finset.mem_union.mp (hplus hq)
    · exact Finset.mem_union.mp (hminus hq)
  exact convexHull_min hs (hull4_convex.linear_preimage fst) hp

/-- The entire base hull at zero height is contained in the lift. -/
theorem liftHull_zero_mem {x : Fin 4 → ℝ} (hx : x ∈ hull4) :
    (x,0) ∈ liftHull r Qplus Qminus := by
  let f : (Fin 4 → ℝ) →ₗ[ℝ] RLift r := LinearMap.inl ℝ _ _
  have hs : realPoint4 '' (V4 : Set Point4) ⊆ f ⁻¹' liftHull r Qplus Qminus := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : (z,0) ∈ liftGenerators r Qplus Qminus :=
      mem_liftGenerators_split.mpr (Or.inl ⟨hz,rfl⟩)
    have he : liftEmbed ((z,0) : ZLift r) = f (realPoint4 z) := by
      apply Prod.ext
      · rfl
      · funext j
        simp [liftEmbed, f]
    rw [Set.mem_preimage, ← he]
    exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ hz')
  exact convexHull_min hs ((convex_convexHull ℝ _).linear_preimage f) hx

private noncomputable def horizontalHull (Q : Finset Point4) : Set (Fin 4 → ℝ) :=
  convexHull ℝ (realPoint4 '' (Q : Set Point4))

private noncomputable def sectionTarget (Q : Finset Point4) (H : Set (Fin r → ℝ)) :
    Set (RLift r) :=
  (LinearMap.fst ℝ _ _ ⁻¹' horizontalHull Q) ∩ (LinearMap.snd ℝ _ _ ⁻¹' H)

private theorem convex_sectionTarget (Q : Finset Point4) {H : Set (Fin r → ℝ)}
    (hH : Convex ℝ H) : Convex ℝ (sectionTarget Q H) :=
  ((convex_convexHull ℝ _).linear_preimage _).inter (hH.linear_preimage _)

private theorem zero_liftEmbed (x : Point4) :
    liftEmbed ((x,0) : ZLift r) = (realPoint4 x,0) := by
  apply Prod.ext
  · rfl
  · funext j
    simp [liftEmbed]

private theorem pos_gen_at_max {z : ZLift r} (hz : z ∈ liftGenerators r Qplus Qminus)
    {j : Fin r} (hj : z.2 j = 1) : z.1 ∈ Qplus ∧ z.2 ∈ positiveCorners r := by
  rcases mem_liftGenerators_split.mp hz with ⟨_,h0⟩ | hp | ⟨_,hn⟩
  · have h := congrFun h0 j
    change z.2 j = 0 at h
    omega
  · exact hp
  · rcases (mem_negativeCorners_iff.mp hn).2 j with h | h <;> omega

private theorem neg_gen_at_max {z : ZLift r} (hz : z ∈ liftGenerators r Qplus Qminus)
    {j : Fin r} (hj : z.2 j = -1) : z.1 ∈ Qminus ∧ z.2 ∈ negativeCorners r := by
  rcases mem_liftGenerators_split.mp hz with ⟨_,h0⟩ | ⟨_,hp⟩ | hn
  · have h := congrFun h0 j
    change z.2 j = 0 at h
    omega
  · rcases (mem_positiveCorners_iff.mp hp).2 j with h | h <;> omega
  · exact hn

/-- A nonzero positive layer has no negative height coordinates and its
projection lies in the positive attachment. -/
theorem liftHull_pos_layer {z : ZLift r} (hz : liftEmbed z ∈ liftHull r Qplus Qminus)
    {j : Fin r} (hj : z.2 j = 1) :
    z.2 ∈ positiveCorners r ∧
      realPoint4 z.1 ∈ convexHull ℝ (realPoint4 '' (Qplus : Set Point4)) := by
  let H : Set (Fin r → ℝ) := Set.pi Set.univ (fun _ => Set.Ici 0)
  let f := heightLinear j
  have hH : Convex ℝ H := convex_pi fun _ _ => convex_Ici _
  have hface : liftEmbed z ∈ sectionTarget Qplus H := by
    refine mem_convexHull_at_max (convex_sectionTarget Qplus hH) f 1 ?_ ?_ hz ?_
    · intro y hy
      exact (liftHull_height_bounds (subset_convexHull ℝ _ hy) j).2
    · rintro _ ⟨p,hp,rfl⟩ hm
      change (p.2 j : ℝ) = 1 at hm
      have h1 : p.2 j = 1 := by exact_mod_cast hm
      obtain ⟨hq,hp⟩ := pos_gen_at_max hp h1
      refine ⟨subset_convexHull ℝ _ (Set.mem_image_of_mem _ hq), ?_⟩
      intro i _
      change (0 : ℝ) ≤ (p.2 i : ℝ)
      have hi : 0 ≤ p.2 i := by
        rcases (mem_positiveCorners_iff.mp hp).2 i with h | h <;> omega
      exact_mod_cast hi
    · change (z.2 j : ℝ) = 1
      exact_mod_cast hj
  refine ⟨mem_positiveCorners_iff.mpr ⟨?_,?_⟩, hface.1⟩
  · intro he
    have h := congrFun he j
    change z.2 j = 0 at h
    omega
  · intro i
    have hlowR : (0 : ℝ) ≤ (z.2 i : ℝ) := hface.2 i (Set.mem_univ _)
    have hhiR : (z.2 i : ℝ) ≤ 1 := (liftHull_height_bounds hz i).2
    have hlow : 0 ≤ z.2 i := by exact_mod_cast hlowR
    have hhi : z.2 i ≤ 1 := by exact_mod_cast hhiR
    omega

/-- A nonzero negative layer has no positive height coordinates and its
projection lies in the negative attachment. -/
theorem liftHull_neg_layer {z : ZLift r} (hz : liftEmbed z ∈ liftHull r Qplus Qminus)
    {j : Fin r} (hj : z.2 j = -1) :
    z.2 ∈ negativeCorners r ∧
      realPoint4 z.1 ∈ convexHull ℝ (realPoint4 '' (Qminus : Set Point4)) := by
  let H : Set (Fin r → ℝ) := Set.pi Set.univ (fun _ => Set.Iic 0)
  let f := -heightLinear j
  have hH : Convex ℝ H := convex_pi fun _ _ => convex_Iic _
  have hface : liftEmbed z ∈ sectionTarget Qminus H := by
    refine mem_convexHull_at_max (convex_sectionTarget Qminus hH) f 1 ?_ ?_ hz ?_
    · intro y hy
      change -y.2 j ≤ 1
      have h := (liftHull_height_bounds (subset_convexHull ℝ _ hy) j).1
      linarith only [h]
    · rintro _ ⟨p,hp,rfl⟩ hm
      change -(p.2 j : ℝ) = 1 at hm
      have hR : (p.2 j : ℝ) = -1 := by linarith only [hm]
      have h1 : p.2 j = -1 := by exact_mod_cast hR
      obtain ⟨hq,hp⟩ := neg_gen_at_max hp h1
      refine ⟨subset_convexHull ℝ _ (Set.mem_image_of_mem _ hq), ?_⟩
      intro i _
      change (p.2 i : ℝ) ≤ (0 : ℝ)
      have hi : p.2 i ≤ 0 := by
        rcases (mem_negativeCorners_iff.mp hp).2 i with h | h <;> omega
      exact_mod_cast hi
    · change -(z.2 j : ℝ) = 1
      rw [hj]
      norm_num
  refine ⟨mem_negativeCorners_iff.mpr ⟨?_,?_⟩, hface.1⟩
  · intro he
    have h := congrFun he j
    change z.2 j = 0 at h
    omega
  · intro i
    have hlowR : (-1 : ℝ) ≤ (z.2 i : ℝ) := (liftHull_height_bounds hz i).1
    have hhiR : (z.2 i : ℝ) ≤ 0 := hface.2 i (Set.mem_univ _)
    have hlow : -1 ≤ z.2 i := by exact_mod_cast hlowR
    have hhi : z.2 i ≤ 0 := by exact_mod_cast hhiR
    omega

/-- The lattice points of a lift with lattice-empty attachments are exactly
the generators together with the five base lattice points at zero height. -/
theorem liftHull_lattice_mem_iff
    (hplus : Qplus ⊆ V4 ∪ E4) (hminus : Qminus ⊆ V4 ∪ E4)
    (hQplus : ∀ z : Point4, realPoint4 z ∈ convexHull ℝ
      (realPoint4 '' (Qplus : Set Point4)) ↔ z ∈ Qplus)
    (hQminus : ∀ z : Point4, realPoint4 z ∈ convexHull ℝ
      (realPoint4 '' (Qminus : Set Point4)) ↔ z ∈ Qminus)
    (z : ZLift r) :
    liftEmbed z ∈ liftHull r Qplus Qminus ↔
      z ∈ liftGenerators r Qplus Qminus ∨ z ∈ liftExtras r := by
  constructor
  · intro hz
    by_cases h0 : z.2 = 0
    · have hx : realPoint4 z.1 ∈ hull4 := liftHull_fst_mem hplus hminus hz
      rcases (mem_hull4_iff z.1).mp hx with hv | he
      · exact Or.inl (mem_liftGenerators_split.mpr (Or.inl ⟨hv,h0⟩))
      · exact Or.inr (mem_liftExtras_iff.mpr ⟨he,h0⟩)
    · have hne : ∃ j, z.2 j ≠ 0 := by
        by_contra! hd
        exact h0 (funext hd)
      obtain ⟨j,hj⟩ := hne
      have hR := liftHull_height_bounds hz j
      change (-1 : ℝ) ≤ (z.2 j : ℝ) ∧ (z.2 j : ℝ) ≤ 1 at hR
      have hlow : -1 ≤ z.2 j := by exact_mod_cast hR.1
      have hhi : z.2 j ≤ 1 := by exact_mod_cast hR.2
      have hsign : z.2 j = 1 ∨ z.2 j = -1 := by omega
      refine Or.inl (mem_liftGenerators_split.mpr (Or.inr ?_))
      rcases hsign with hp | hm
      · obtain ⟨hc,hq⟩ := liftHull_pos_layer hz hp
        exact Or.inl ⟨(hQplus z.1).mp hq,hc⟩
      · obtain ⟨hc,hq⟩ := liftHull_neg_layer hz hm
        exact Or.inr ⟨(hQminus z.1).mp hq,hc⟩
  · rintro (hv | he)
    · exact liftEmbed_mem_liftHull_of_generator hv
    · obtain ⟨hz,h0⟩ := mem_liftExtras_iff.mp he
      have hx : realPoint4 z.1 ∈ hull4 := (mem_hull4_iff z.1).mpr (Or.inr hz)
      have hz0 : z = (z.1,0) := Prod.ext rfl h0
      rw [hz0, zero_liftEmbed]
      exact liftHull_zero_mem hx

/-- Exact lattice membership in the published lift in every codimension. -/
theorem liftHull4_lattice_mem_iff (z : ZLift r) :
    liftEmbed z ∈ liftHull r Qplus4 Qminus4 ↔
      z ∈ liftGenerators r Qplus4 Qminus4 ∨ z ∈ liftExtras r :=
  liftHull_lattice_mem_iff Qplus4_subset Qminus4_subset
    (fun x => by simpa only [hullQplus4_def] using mem_hullQplus4_iff x)
    (fun x => by simpa only [hullQminus4_def] using mem_hullQminus4_iff x) z

#print axioms liftHull_lattice_mem_iff
#print axioms liftHull4_lattice_mem_iff

end Lift

end KiwiLean.Wave2_6
