import KiwiLean.Wave3_7LatticePoly
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
The local convex graft in the appendix of Wave 3.7. The input describes a
cap by its base half-space and the intersection of its remaining half-spaces.
The result gives the convex assembly, its two interfaces, and the exact
dilated lattice-count identity.
-/

namespace KiwiLean.Wave3_7
open Set
open scoped Pointwise

section Graft
variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

private theorem clip_segment (h : E →ₗ[𝕜] 𝕜) {u v x : E} {a b : 𝕜}
    (hu : h u ≤ a) (hv : b ≤ h v) (hab : a < b)
    (hx : x ∈ segment 𝕜 u v) (hax : a ≤ h x) (hxb : h x ≤ b) :
    ∃ y ∈ segment 𝕜 u v, ∃ z ∈ segment 𝕜 u v,
      h y = a ∧ h z = b ∧ x ∈ segment 𝕜 y z := by
  let t (r : 𝕜) := (r - h u) / (h v - h u)
  have hd : 0 < h v - h u := sub_pos.mpr (hu.trans_lt (hab.trans_le hv))
  have inInterval {r : 𝕜} (hr₁ : h u ≤ r) (hr₂ : r ≤ h v) : t r ∈ Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hr₁) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩
  have height (r : 𝕜) : h (AffineMap.lineMap u v (t r)) = r := by
    rw [AffineMap.lineMap_apply_module]
    simp only [map_add, map_smul, smul_eq_mul, t]
    field_simp
    ring
  let y := AffineMap.lineMap u v (t a)
  let z := AffineMap.lineMap u v (t b)
  refine ⟨y, lineMap_mem_segment 𝕜 _ _ (inInterval hu (hab.le.trans hv)),
    z, lineMap_mem_segment 𝕜 _ _ (inInterval (hu.trans hab.le) hv), height _, height _, ?_⟩
  obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap 𝕜 u v ▸ hx)
  let r : 𝕜 := (h (AffineMap.lineMap u v s) - a) / (b - a)
  have hr : r ∈ Icc (0 : 𝕜) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le),
      (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith)⟩
  have hs' : t (h (AffineMap.lineMap u v s)) = s := by
    simp only [t, AffineMap.lineMap_apply_module, map_add, map_smul, smul_eq_mul]
    apply (div_eq_iff hd.ne').mpr
    ring
  have hmix : (1-r) * t a + r * t b = s := by
    rw [← hs']
    have hr' : r * (b-a) = h (AffineMap.lineMap u v s)-a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
    simp only [t]
    field_simp
    linear_combination hr'
  have heq : AffineMap.lineMap y z r = AffineMap.lineMap u v s := by
    dsimp [y,z]
    simp only [AffineMap.lineMap_apply_module]
    rw [← hmix]
    module
  exact heq ▸ lineMap_mem_segment 𝕜 y z hr

variable (h : E →ₗ[𝕜] 𝕜) (P R : Set E) (a b : 𝕜)

/-- The cap, given by its nonbase inequalities and its base half-space. -/
def graftCap : Set E := R ∩ {x | h x ≤ a}

/-- The retained part of the host above the truncation plane. -/
def graftHost : Set E := P ∩ {x | b ≤ h x}

/-- The corner removed from the host, including the shared truncation face. -/
def graftCorner : Set E := P ∩ {x | h x ≤ b}

/-- The base face of the translated cap. -/
def graftBase : Set E := R ∩ {x | h x = a}

/-- The truncation face of the host. -/
def graftSection : Set E := P ∩ {x | h x = b}

/-- The connector between the two interface faces. -/
def graftConnector : Set E :=
  convexHull 𝕜 (graftBase h R a ∪ graftSection h P b)

/-- The convex hull of the cap and the retained part of the host. -/
def graft : Set E := convexHull 𝕜 (graftCap h R a ∪ graftHost h P b)

variable {h P R a b}

omit [IsStrictOrderedRing 𝕜] in
theorem graft_convex : Convex 𝕜 (graft h P R a b) := convex_convexHull _ _

omit [IsStrictOrderedRing 𝕜] in
theorem graft_subset_host (hP : Convex 𝕜 P)
    (hcap : graftCap h R a ⊆ P) : graft h P R a b ⊆ P :=
  convexHull_min (union_subset hcap inter_subset_left) hP

omit [IsStrictOrderedRing 𝕜] in
private theorem graft_subset_nonbase (hR : Convex 𝕜 R)
    (hhost : graftHost h P b ⊆ R) : graft h P R a b ⊆ R :=
  convexHull_min (union_subset inter_subset_left hhost) hR

omit [IsStrictOrderedRing 𝕜] in
/-- The portion above the truncation plane is exactly the retained host. -/
theorem graft_upper (hP : Convex 𝕜 P) (hcap : graftCap h R a ⊆ P) :
    graft h P R a b ∩ {x | b ≤ h x} = graftHost h P b := by
  apply Subset.antisymm
  · exact inter_subset_inter_left _ (graft_subset_host hP hcap)
  · intro x hx
    exact ⟨subset_convexHull 𝕜 _ (mem_union_right _ hx), hx.2⟩

omit [IsStrictOrderedRing 𝕜] in
/-- Below the cap's base plane the assembly is exactly the cap. -/
theorem graft_lower (hR : Convex 𝕜 R) (hhost : graftHost h P b ⊆ R) :
    graft h P R a b ∩ {x | h x ≤ a} = graftCap h R a := by
  apply Subset.antisymm
  · exact inter_subset_inter_left _ (graft_subset_nonbase hR hhost)
  · intro x hx
    exact ⟨subset_convexHull 𝕜 _ (mem_union_left _ hx), hx.2⟩

/-- In the slab between the two interface planes, the graft is their convex join. -/
theorem graft_middle (hP : Convex 𝕜 P) (hR : Convex 𝕜 R)
    (hcap : graftCap h R a ⊆ P) (hhost : graftHost h P b ⊆ R)
    (hnc : (graftCap h R a).Nonempty) (hnh : (graftHost h P b).Nonempty)
    (hab : a < b) :
    graft h P R a b ∩ {x | h x ∈ Icc a b} = graftConnector h P R a b := by
  apply Subset.antisymm
  · rintro x ⟨hx,hax,hxb⟩
    have hc : Convex 𝕜 (graftCap h R a) := hR.inter (convex_halfSpace_le h.isLinear a)
    have hh : Convex 𝕜 (graftHost h P b) := hP.inter (convex_halfSpace_ge h.isLinear b)
    have hjoin := hx
    rw [graft, hc.convexHull_union hh hnc hnh, mem_convexJoin] at hjoin
    obtain ⟨u,hu,v,hv,hseg⟩ := hjoin
    obtain ⟨y,hy,z,hz,hya,hzb,hxyz⟩ := clip_segment h hu.2 hv.2 hab hseg hax hxb
    have hyz : segment 𝕜 u v ⊆ graft h P R a b :=
      (convex_iff_segment_subset.mp graft_convex)
        (subset_convexHull 𝕜 _ (mem_union_left _ hu))
        (subset_convexHull 𝕜 _ (mem_union_right _ hv))
    have hy' : y ∈ graftBase h R a := ⟨graft_subset_nonbase hR hhost (hyz hy),hya⟩
    have hz' : z ∈ graftSection h P b := ⟨graft_subset_host hP hcap (hyz hz),hzb⟩
    exact (convex_iff_segment_subset.mp (convex_convexHull 𝕜 _))
      (subset_convexHull 𝕜 _ (mem_union_left _ hy'))
      (subset_convexHull 𝕜 _ (mem_union_right _ hz')) hxyz
  · have hslab : Convex 𝕜 {x | h x ∈ Icc a b} :=
      (convex_halfSpace_ge h.isLinear a).inter (convex_halfSpace_le h.isLinear b)
    refine convexHull_min ?_ (graft_convex.inter hslab)
    rintro x (hx | hx)
    · exact ⟨subset_convexHull 𝕜 _ (mem_union_left _ ⟨hx.1,hx.2.le⟩),
        hx.2.ge,hx.2.le.trans hab.le⟩
    · exact ⟨subset_convexHull 𝕜 _ (mem_union_right _ ⟨hx.1,hx.2.ge⟩),
        hab.le.trans hx.2.ge,hx.2.le⟩

/-- The convex graft and the host have exact decompositions into slabs.
Interfaces are included in both adjoining closed pieces. -/
theorem graft_decomposition (hP : Convex 𝕜 P) (hR : Convex 𝕜 R)
    (hcap : graftCap h R a ⊆ P) (hhost : graftHost h P b ⊆ R)
    (hnc : (graftCap h R a).Nonempty) (hnh : (graftHost h P b).Nonempty)
    (hab : a < b) :
    let Q := graftCap h R a
    let M := graftConnector h P R a b
    let Pplus := graftHost h P b
    let Pminus := graftCorner h P b
    let F := graftBase h R a
    let S := graftSection h P b
    graft h P R a b = (Q ∪ M) ∪ Pplus ∧ P = Pplus ∪ Pminus ∧
      Q ∩ M = F ∧ (Q ∪ M) ∩ Pplus = S ∧ Pplus ∩ Pminus = S := by
  dsimp only
  rw [← graft_upper hP hcap,← graft_lower hR hhost,
    ← graft_middle hP hR hcap hhost hnc hnh hab]
  have hKP := graft_subset_host hP hcap (b := b)
  have hKR := graft_subset_nonbase hR hhost (a := a)
  have hBase : graftBase h R a ⊆ graft h P R a b := by
    intro x hx
    have hc : x ∈ graftCap h R a := ⟨hx.1,hx.2.le⟩
    exact subset_convexHull 𝕜 _ (mem_union_left _ hc)
  have hSection : graftSection h P b ⊆ graft h P R a b := by
    intro x hx
    have hh : x ∈ graftHost h P b := ⟨hx.1,hx.2.ge⟩
    exact subset_convexHull 𝕜 _ (mem_union_right _ hh)
  have hle (x : E) (hx : x ∈ P) (hbx : b ≤ h x) : x ∈ graft h P R a b := by
    have hh : x ∈ graftHost h P b := ⟨hx,hbx⟩
    exact subset_convexHull 𝕜 _ (mem_union_right _ hh)
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext x
    simp only [mem_union,mem_inter_iff,mem_ofPred_eq,mem_Icc]
    constructor
    · intro hx
      rcases le_or_gt (h x) a with ha | ha
      · exact Or.inl (Or.inl ⟨hx,ha⟩)
      rcases le_or_gt b (h x) with hb | hb
      · exact Or.inr ⟨hx,hb⟩
      exact Or.inl (Or.inr ⟨hx,ha.le,hb.le⟩)
    · rintro ((⟨hx,_⟩|⟨hx,_⟩)|⟨hx,_⟩) <;> exact hx
  · ext x
    simp only [graftCorner,mem_inter_iff,mem_union,mem_ofPred_eq]
    constructor
    · intro hx
      exact (le_or_gt b (h x)).elim (fun hb => Or.inl ⟨hle x hx hb,hb⟩)
        (fun hb => Or.inr ⟨hx,hb.le⟩)
    · rintro (⟨hx,_⟩|⟨hx,_⟩)
      · exact hKP hx
      · exact hx
  · ext x
    simp only [graftBase,mem_inter_iff,mem_ofPred_eq,mem_Icc]
    constructor
    · rintro ⟨⟨hx,ha⟩,_,ha',_⟩
      exact ⟨hKR hx,ha.antisymm ha'⟩
    · intro hx
      exact ⟨⟨hBase hx,hx.2.le⟩,hBase hx,hx.2.ge,hx.2.le.trans hab.le⟩
  · ext x
    simp only [graftSection,mem_inter_iff,mem_union,mem_ofPred_eq,mem_Icc]
    constructor
    · rintro ⟨⟨_,ha⟩|⟨hx,_,hb⟩,_,hb'⟩
      · exact False.elim (hab.not_ge (hb'.trans ha))
      · exact ⟨hKP hx,hb.antisymm hb'⟩
    · intro hx
      exact ⟨Or.inr ⟨hSection hx,hab.le.trans hx.2.ge,hx.2.le⟩,hSection hx,hx.2.ge⟩
  · ext x
    simp only [graftSection,graftCorner,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun ⟨⟨_,hb⟩,hx,hb'⟩ => ⟨hx,hb'.antisymm hb⟩,
      fun hx => ⟨⟨hSection hx,hx.2.ge⟩,hx.1,hx.2.le⟩⟩

/-- Inclusion-exclusion for the actual pieces of the convex graft. This
uses an arbitrary pullback, so in particular it applies to the lattice
points of every positive dilate, by pulling back through division by k. -/
theorem graft_count (hP : Convex 𝕜 P) (hR : Convex 𝕜 R)
    (hcap : graftCap h R a ⊆ P) (hhost : graftHost h P b ⊆ R)
    (hnc : (graftCap h R a).Nonempty) (hnh : (graftHost h P b).Nonempty)
    (hab : a < b) {L : Type*} (f : L → E) (hfin : (f ⁻¹' P).Finite) :
    (f ⁻¹' graft h P R a b).ncard + (f ⁻¹' graftCorner h P b).ncard +
        (f ⁻¹' graftBase h R a).ncard =
      (f ⁻¹' P).ncard + (f ⁻¹' graftCap h R a).ncard +
        (f ⁻¹' graftConnector h P R a b).ncard := by
  obtain ⟨hK,hP',hF,hS,hS'⟩ := graft_decomposition hP hR hcap hhost hnc hnh hab
  let Q := f ⁻¹' graftCap h R a
  let M := f ⁻¹' graftConnector h P R a b
  let Pplus := f ⁻¹' graftHost h P b
  let Pminus := f ⁻¹' graftCorner h P b
  let F := f ⁻¹' graftBase h R a
  let S := f ⁻¹' graftSection h P b
  have hfQ : Q.Finite := hfin.subset (preimage_mono hcap)
  have hfM : M.Finite := by
    apply hfin.subset
    refine preimage_mono ?_
    have h := Set.inter_subset_left (s := graft h P R a b) (t := {x | h x ∈ Icc a b})
    rw [graft_middle hP hR hcap hhost hnc hnh hab] at h
    exact h.trans (graft_subset_host hP hcap)
  have hfPplus : Pplus.Finite := hfin.subset (preimage_mono inter_subset_left)
  have hfPminus : Pminus.Finite := hfin.subset (preimage_mono inter_subset_left)
  have hu₁ := ncard_union_add_ncard_inter Q M hfQ hfM
  have hu₂ := ncard_union_add_ncard_inter (Q ∪ M) Pplus (hfQ.union hfM) hfPplus
  have hu₃ := ncard_union_add_ncard_inter Pplus Pminus hfPplus hfPminus
  have h₁ : f ⁻¹' graft h P R a b = (Q ∪ M) ∪ Pplus := by rw [hK]; rfl
  have h₂ : Q ∩ M = F := by rw [← preimage_inter,hF]
  have h₃ : (Q ∪ M) ∩ Pplus = S := by rw [← preimage_union,← preimage_inter,hS]
  have h₄ : Pplus ∪ Pminus = f ⁻¹' P := by rw [← preimage_union,← hP']
  have h₅ : Pplus ∩ Pminus = S := by rw [← preimage_inter,hS']
  rw [h₂] at hu₁
  rw [← h₁,h₃] at hu₂
  rw [h₄,h₅] at hu₃
  change _ + Pminus.ncard + F.ncard = _ + Q.ncard + M.ncard
  omega

#print axioms graft_convex
#print axioms graft_decomposition
#print axioms graft_count

end Graft
section LatticeGraft
variable {J : Type*} [Fintype J] {h : (J → ℝ) →ₗ[ℝ] ℝ}
  {P R P₀ : Set (J → ℝ)} {a b : ℝ}

/-- The local convex graft adds the cap's lattice count modulo a single
rational polynomial. The geometric inputs on the two interface faces and
the removed corner are integral vertex presentations. The connector is
itself an integral polytope, and polynomiality of each integral term is
derived by `IsIntegralPolytope.count`. -/
theorem graft_polynomial_correction (hP : Convex ℝ P) (hR : Convex ℝ R)
    (hcap : graftCap h R a ⊆ P) (hhost : graftHost h P b ⊆ R)
    (hnc : (graftCap h R a).Nonempty) (hnh : (graftHost h P b).Nonempty)
    (hab : a < b) (hP₀ : IsIntegralPolytope P₀) (hsub : P ⊆ P₀)
    (hc : IsIntegralPolytope (graftCorner h P b))
    (hf : IsIntegralPolytope (graftBase h R a))
    (hs : IsIntegralPolytope (graftSection h P b)) :
    ∃ B : Polynomial ℚ, ∀ k : ℕ, 0 < k →
      ((dilatedLattice k (graft h P R a b)).ncard : ℚ) =
      (dilatedLattice k P).ncard + (dilatedLattice k (graftCap h R a)).ncard + B.eval (k : ℚ) := by
  obtain ⟨_,hQ⟩ := hP₀.count
  obtain ⟨Bc,hBc⟩ := hc.count
  obtain ⟨Bf,hBf⟩ := hf.count
  have hm : IsIntegralPolytope (graftConnector h P R a b) := hf.hull_union hs
  obtain ⟨Bm,hBm⟩ := hm.count
  refine ⟨Bm-Bc-Bf,fun k hk => ?_⟩
  have hfin : (dilatedLattice k P).Finite :=
    ((hQ k hk).1).subset (fun _ hz => hsub hz)
  have he := graft_count hP hR hcap hhost hnc hnh hab (fun z => (k : ℝ)⁻¹ • castPoint z) hfin
  have eq := congrArg (Nat.cast : ℕ → ℚ) he
  change (((dilatedLattice k (graft h P R a b)).ncard +
        (dilatedLattice k (graftCorner h P b)).ncard +
        (dilatedLattice k (graftBase h R a)).ncard : ℕ) : ℚ) =
      (((dilatedLattice k P).ncard + (dilatedLattice k (graftCap h R a)).ncard +
        (dilatedLattice k (graftConnector h P R a b)).ncard : ℕ) : ℚ) at eq
  push_cast at eq
  rw [(hBc k hk).2,(hBf k hk).2,(hBm k hk).2] at eq
  simp only [Polynomial.eval_sub]
  linarith

#print axioms graft_polynomial_correction
end LatticeGraft

section IntegralTruncation
open Finset
variable {I J : Type*} [Fintype I]

/-- A translated cone given by nonnegative combinations of its lattice rays. -/
def latticeRayCone (apex : J → ℤ) (ray : I → J → ℤ) : Set (J → ℝ) :=
  {x | ∃ t : I → ℝ, (∀ i, 0 ≤ t i) ∧ x = castPoint apex + ∑ i, t i • castPoint (ray i)}

private theorem latticeRayCone_convex (apex : J → ℤ) (ray : I → J → ℤ) :
    Convex ℝ (latticeRayCone apex ray) := by
  rintro _ ⟨t,ht,rfl⟩ _ ⟨u,hu,rfl⟩ A B hA hB hAB
  refine ⟨fun i => A*t i+B*u i,fun i => add_nonneg (mul_nonneg hA (ht i)) (mul_nonneg hB (hu i)),?_⟩
  simp only [add_smul,mul_smul,sum_add_distrib,← smul_sum]
  rw [← add_smul A B, hAB, one_smul]
  module

private theorem integral_of_lattice_vertices (v : I → J → ℤ) :
    IsIntegralPolytope (convexHull ℝ (Set.range fun i => castPoint (v i))) := by
  classical
  refine ⟨univ.image v,?_⟩
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨v i, by simp,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i,rfl⟩

/-- If the cutting height is an integral multiple of each ray height,
both the removed corner and the truncation face have integral vertices.
The rays need not form a unimodular basis for this conclusion. -/
theorem integral_cone_truncation (apex : J → ℤ) (ray : I → J → ℤ)
    (h : (J → ℝ) →ₗ[ℝ] ℝ) (H : ℝ) (hH : 0 < H)
    (m : I → ℕ) (hm : ∀ i, (m i : ℝ) * h (castPoint (ray i)) = H) :
    IsIntegralPolytope (graftCorner h (latticeRayCone apex ray) (h (castPoint apex)+H)) ∧
      IsIntegralPolytope (graftSection h (latticeRayCone apex ray) (h (castPoint apex)+H)) := by
  classical
  let V (i : I) := apex + (m i) • ray i
  let V' : Option I → J → ℤ := fun i => i.elim apex V
  have hmp (i : I) : (m i : ℝ) ≠ 0 := by
    intro hz
    exact hH.ne' (by simpa [hz] using (hm i).symm)
  have he (i : I) : castPoint (V i) = castPoint apex + (m i : ℝ) • castPoint (ray i) := by
    funext j
    simp [V,castPoint,nsmul_eq_mul]
  have hmem (i : I) : castPoint (V i) ∈ latticeRayCone apex ray := by
    refine ⟨fun j => if j = i then m i else 0,fun j => ?_,?_⟩
    · split_ifs <;> positivity
    · simp [he,ite_smul]
  have hlevel (i : I) : h (castPoint (V i)) = h (castPoint apex)+H := by
    rw [he,map_add,map_smul,smul_eq_mul,hm]
  have ha : castPoint apex ∈ latticeRayCone apex ray := ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
  have combo {x : J → ℝ} (t : I → ℝ)
      (hx : x = castPoint apex + ∑ i, t i • castPoint (ray i)) :
      let u (i : I) := t i / (m i : ℝ)
      (∑ i, u i)*H = h x - h (castPoint apex) ∧
      (∑ i, u i • castPoint (V i)) =
        (∑ i, u i) • castPoint apex + (x - castPoint apex) := by
    intro u
    have hu (i : I) : u i * (m i : ℝ) = t i := div_mul_cancel₀ _ (hmp i)
    constructor
    · rw [hx,map_add,add_sub_cancel_left,map_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [← hm i,← mul_assoc,hu,map_smul,smul_eq_mul]
    · rw [hx,add_sub_cancel_left]
      simp only [he,smul_add,smul_smul,sum_add_distrib,sum_smul,hu]
  have positive (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (i : I) : 0 ≤ t i / (m i : ℝ) :=
    div_nonneg (ht i) (Nat.cast_nonneg _)
  let Htop := h (castPoint apex)+H
  have eqCorner : graftCorner h (latticeRayCone apex ray) Htop =
      convexHull ℝ (Set.range fun i => castPoint (V' i)) := by
    apply Subset.antisymm
    · rintro x ⟨⟨t,ht,hx⟩,hle⟩
      let u (i : I) := t i / (m i : ℝ)
      obtain ⟨hs,hw⟩ := combo t hx
      have hsum : ∑ i, u i ≤ 1 := by
        apply le_of_mul_le_mul_right _ hH
        linarith only [hs,(show h x ≤ h (castPoint apex)+H from hle)]
      let w : Option I → ℝ := fun i => i.elim (1-∑ j, u j) u
      apply mem_convexHull_of_exists_fintype w (fun i => castPoint (V' i))
      · intro i
        cases i with
        | none => exact sub_nonneg.mpr hsum
        | some i => exact positive t ht i
      · simp [Fintype.sum_option,w]
      · intro i
        exact mem_range_self i
      · simp only [Fintype.sum_option,w,V',Option.elim_none,Option.elim_some]
        rw [hw]
        module
    · refine convexHull_min ?_ ((latticeRayCone_convex apex ray).inter (convex_halfSpace_le h.isLinear Htop))
      rintro x ⟨i,rfl⟩
      cases i with
      | none => exact ⟨ha,le_add_of_nonneg_right hH.le⟩
      | some i => exact ⟨hmem i,(hlevel i).le⟩
  have eqSection : graftSection h (latticeRayCone apex ray) Htop =
      convexHull ℝ (Set.range fun i => castPoint (V i)) := by
    apply Subset.antisymm
    · rintro x ⟨⟨t,ht,hx⟩,hle⟩
      let u (i : I) := t i / (m i : ℝ)
      obtain ⟨hs,hw⟩ := combo t hx
      have hsum : ∑ i, u i = 1 := by
        apply mul_right_cancel₀ hH.ne'
        linarith only [hs,(show h x = h (castPoint apex)+H from hle)]
      apply mem_convexHull_of_exists_fintype u (fun i => castPoint (V i)) (positive t ht) hsum
        (fun i => mem_range_self i)
      rw [hw,hsum,one_smul,add_sub_cancel]
    · have hPlane : Convex ℝ {x | h x = Htop} := by
        convert (convex_halfSpace_le h.isLinear Htop).inter (convex_halfSpace_ge h.isLinear Htop) using 1
        ext x
        exact eq_iff_le_not_lt.trans (by simp [not_lt])
      refine convexHull_min ?_ ((latticeRayCone_convex apex ray).inter hPlane)
      rintro x ⟨i,rfl⟩
      exact ⟨hmem i,hlevel i⟩
  rw [eqCorner,eqSection]
  exact ⟨integral_of_lattice_vertices V',integral_of_lattice_vertices V⟩

#print axioms integral_cone_truncation
end IntegralTruncation

end KiwiLean.Wave3_7
