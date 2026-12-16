import KiwiLean.R193LargeVolume
import KiwiLean.R193ProductEndpoint

/-!
# R193 large volume: the actual standard-grid width bounds

Connect the homogeneous Hahn–Banach / covering lemmas of §3 to the
successive minima and lattice model of §§1–2.
-/

open Module
open scoped BigOperators Classical Pointwise

namespace KiwiLean.R193LargeVolumeGrid

open R193UpperCollision (Grid Space realGrid evaluation dotBilin LatticeSpanned
  centralSection closedPolar shortNormal_iff_mem_scaled_polar)
open R193Minima (SpansWithLatticePoints successiveMinimum rankRadii rankRadii_polar_nonempty
  initialMinimaProduct successiveMinimum_le_of_rank)
open R193Dyadic (realify shortSpan)
open R193LargeVolume (IntegralOn DualSeparates BodyWidthLower WidthLower bodyGauge bodyGauge_width_iff
  dualWidth exists_shortest_integral_normal)

variable {n : ℕ}

/-- The same standard grid as in the counting chapters, as an integer submodule. -/
def standardLattice (n : ℕ) : Submodule ℤ (Space n) :=
  LinearMap.range (@realify n)

@[simp] theorem mem_standardLattice_iff {x : Space n} :
    x ∈ standardLattice n ↔ ∃ z : Grid n, realGrid z = x := Iff.rfl

private theorem coordinate_single_grid (i : Fin n) :
    (Pi.single i (1 : ℝ) : Space n) ∈ standardLattice n := by
  refine ⟨Pi.single i (1 : ℤ), ?_⟩
  funext k
  by_cases h : k = i
  · subst k
    simp [realify]
  · simp [realify, Pi.single_eq_of_ne h]

theorem standardLattice_spans : Submodule.span ℝ (standardLattice n : Set (Space n)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin n)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  exact coordinate_single_grid i

theorem standardLattice_dualSeparates : DualSeparates (standardLattice n) := by
  intro x hx
  have hne : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hne
  refine ⟨LinearMap.proj i, ?_, hi⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨z i, rfl⟩

/-- The integral functional corresponding to an integer normal. -/
def standardForm (z : Grid n) : Dual ℝ (Space n) := dotBilin.flip (realGrid z)

@[simp] theorem standardForm_apply (z : Grid n) (x : Space n) :
    standardForm z x = evaluation x (realGrid z) := rfl

theorem standardForm_integral (z : Grid n) : IntegralOn (standardLattice n) (standardForm z) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨R193UpperCollision.intDot z x, R193UpperCollision.evaluation_realGrid z x⟩

private theorem standardForm_single (z : Grid n) (i : Fin n) :
    standardForm z (Pi.single i 1) = (z i : ℝ) := by
  change (∑ k, (z k : ℝ) * Pi.single (M := fun _ : Fin n => ℝ) i 1 k) = (z i : ℝ)
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

theorem exists_standardForm_of_integral (f : Dual ℝ (Space n)) (hf : IntegralOn (standardLattice n) f) :
    ∃ z : Grid n, f = standardForm z := by
  choose z hz using fun i => hf (Pi.single i 1) (coordinate_single_grid i)
  refine ⟨z, (Pi.basisFun ℝ (Fin n)).ext ?_⟩
  intro i
  rw [Pi.basisFun_apply, standardForm_single]
  exact hz i

private theorem evaluation_symmetric (x y : Space n) : evaluation x y = evaluation y x := by
  change (∑ i, y i * x i) = ∑ i, x i * y i
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

/-- In the original standard lattice the first polar successive minimum
is a true lower bound on every nonzero integral functional's width. -/
theorem body_width_lower_first_minimum (K : Set (Space n)) (hSym : ∀ x ∈ K, -x ∈ K)
    (hSpan : SpansWithLatticePoints K) :
    BodyWidthLower K (standardLattice n) (successiveMinimum (closedPolar K) 0) := by
  intro f hf hf0 r hr
  obtain ⟨z, rfl⟩ := exists_standardForm_of_integral f hf
  have hPos : 0 < r := by
    by_contra! hr0
    apply hf0
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← hSpan]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change standardForm z (realGrid x) = 0
    exact abs_nonpos_iff.mp ((hr _ hx).trans hr0)
  have hz : realGrid z ≠ 0 := by
    intro hz
    apply hf0
    apply LinearMap.ext
    intro x
    change evaluation x (realGrid z) = 0
    rw [hz, map_zero]
  have hShort : realGrid z ∈ r • closedPolar K :=
    (shortNormal_iff_mem_scaled_polar hSym hPos z).mp hr
  have hzMem : realGrid z ∈ shortSpan (closedPolar K) ⊤ r :=
    Submodule.subset_span ⟨z, ⟨Submodule.mem_top, hShort⟩, rfl⟩
  apply successiveMinimum_le_of_rank _ _ hPos
  exact Submodule.one_le_finrank_iff.mpr
    (fun h => hz (by simpa using (show realGrid z ∈ (⊥ : Submodule ℝ (Space n)) from h ▸ hzMem)))

/-- The actual subgroup of integral points in a real subspace. -/
def latticeIn (H : Submodule ℝ (Space n)) : Submodule ℤ H :=
  (standardLattice n).comap (H.subtype.restrictScalars ℤ)

theorem latticeIn_dualSeparates (H : Submodule ℝ (Space n)) : DualSeparates (latticeIn H) := by
  intro x hx
  have hne : (x : Space n) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨f, hf, hfx⟩ := standardLattice_dualSeparates (x : Space n) hne
  exact ⟨f.domRestrict H, fun y hy => hf (y : Space n) hy, hfx⟩

/-- The upper part of (137) for any codimension-`i` section. No
attainment of the original successive minimum is necessary: every
admissible rank radius gives a form nonzero on the section. -/
theorem section_width_lower_le_succ_minimum (K : Set (Space n)) (hK : IsCompact K)
    (hSym : ∀ x ∈ K, -x ∈ K) (H : Submodule ℝ (Space n))
    {i : ℕ} (hi : i < n) (hDim : Module.finrank ℝ H = n-i) {h : ℝ}
    (hLower : BodyWidthLower (H.subtype ⁻¹' K) (latticeIn H) h) :
    h ≤ successiveMinimum (closedPolar K) i := by
  apply le_csInf (rankRadii_polar_nonempty hSym hK hi)
  rintro r ⟨hr, hrank⟩
  let W := centralSection H
  have hWDim : Module.finrank ℝ W = i := by
    rw [R193UpperCollision.finrank_centralSection, hDim]
    omega
  have hOut : ∃ z : Grid n, realGrid z ∈ r • closedPolar K ∧ realGrid z ∉ W := by
    by_contra! h
    have hle : shortSpan (closedPolar K) ⊤ r ≤ W := by
      apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      exact h z hz.2
    exact Nat.not_succ_le_self i (hrank.trans ((Submodule.finrank_mono hle).trans_eq hWDim))
  obtain ⟨z, hz, hzW⟩ := hOut
  let f : Dual ℝ H := (standardForm z).domRestrict H
  have hfI : IntegralOn (latticeIn H) f := fun x hx => standardForm_integral z (x : Space n) hx
  have hf0 : f ≠ 0 := by
    intro h
    apply hzW
    apply (R193UpperCollision.mem_centralSection_iff H _).mpr
    intro x hx
    change evaluation (realGrid z) x = 0
    rw [evaluation_symmetric]
    exact DFunLike.congr_fun h ⟨x, hx⟩
  have hShort := (shortNormal_iff_mem_scaled_polar hSym hr z).mpr hz
  exact hLower f hfI hf0 r (fun x hx => hShort (x : Space n) hx)

private theorem image_latticeIn (H : Submodule ℝ (Space n)) :
    H.subtype '' (latticeIn H : Set H) = realGrid '' {z : Grid n | realGrid z ∈ H} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := (mem_standardLattice_iff (x := (y : Space n))).mp hy
    have hzH : realGrid z ∈ H := hz.symm ▸ y.property
    exact ⟨z, hzH, hz⟩
  · rintro ⟨z, hz, rfl⟩
    let y : H := ⟨realGrid z, hz⟩
    exact ⟨y, ⟨z, rfl⟩, rfl⟩

theorem latticeIn_spans_iff (H : Submodule ℝ (Space n)) :
    Submodule.span ℝ (latticeIn H : Set H) = ⊤ ↔ LatticeSpanned H := by
  constructor
  · intro hSpan
    let hTop : (⊤ : Submodule ℝ H) ≤ Submodule.span ℝ (latticeIn H : Set H) := hSpan.ge
    let b := Basis.ofSpan hTop
    let := Module.Finite.finite_basis b
    let := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
    have hMember (i) : (b i : Space n) ∈ standardLattice n := Basis.ofSpan_subset hTop ⟨i, rfl⟩
    choose z hz using fun i => mem_standardLattice_iff.mp (hMember i)
    refine ⟨Finset.univ.image z, ?_⟩
    have hSpanB : Submodule.span ℝ (Set.range (H.subtype ∘ b)) = H := by
      rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    have hc : realGrid ∘ z = H.subtype ∘ b := funext hz
    rw [hc]
    exact hSpanB.symm
  · rintro ⟨D, hD⟩
    apply Submodule.map_injective_of_injective H.subtype_injective
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, image_latticeIn]
    have hSub : realGrid '' (D : Set (Grid n)) ⊆ realGrid '' {z : Grid n | realGrid z ∈ H} := by
      apply Set.image_mono
      intro z hz
      exact hD.symm ▸ Submodule.subset_span ⟨z, hz, rfl⟩
    apply le_antisymm _ (hD.trans_le (Submodule.span_mono hSub))
    apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hz

/-- View the kernel of a functional on `H` as a subspace of the
original ambient space, retaining the actual intersection lattice. -/
def restrictSubspace (H : Submodule ℝ (Space n)) (f : Dual ℝ H) : Submodule ℝ (Space n) :=
  f.ker.map H.subtype

private noncomputable def restrictEquiv (H : Submodule ℝ (Space n)) (f : Dual ℝ H) :
    f.ker ≃ₗ[ℝ] restrictSubspace H f :=
  Submodule.equivMapOfInjective H.subtype H.subtype_injective f.ker

private theorem restrict_isLattice (H : Submodule ℝ (Space n)) (f : Dual ℝ H) (x : f.ker) :
    restrictEquiv H f x ∈ latticeIn (restrictSubspace H f) ↔
      x ∈ R193LargeVolume.sectionLattice (latticeIn H) f := Iff.rfl

private theorem restrict_spans (H : Submodule ℝ (Space n)) (f : Dual ℝ H)
    (hSpan : Submodule.span ℝ (R193LargeVolume.sectionLattice (latticeIn H) f : Set f.ker) = ⊤) :
    Submodule.span ℝ (latticeIn (restrictSubspace H f) : Set (restrictSubspace H f)) = ⊤ := by
  let e := restrictEquiv H f
  apply top_unique
  calc
    _ = (Submodule.span ℝ (R193LargeVolume.sectionLattice (latticeIn H) f : Set f.ker)).map
        e.toLinearMap := by rw [hSpan, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
    _ ≤ _ := by
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨x, hx, rfl⟩
      exact (restrict_isLattice H f x).mpr hx

private theorem restrict_body_width_lower (K : Set (Space n)) (H : Submodule ℝ (Space n))
    (f : Dual ℝ H) {h : ℝ}
    (hLower : BodyWidthLower ((fun x : f.ker => (x : H)) ⁻¹' (H.subtype ⁻¹' K))
      (R193LargeVolume.sectionLattice (latticeIn H) f) h) :
    BodyWidthLower ((restrictSubspace H f).subtype ⁻¹' K) (latticeIn (restrictSubspace H f)) h := by
  let e := restrictEquiv H f
  intro w hw hw0 r hUp
  let g : Dual ℝ f.ker := w.comp e.toLinearMap
  have hgI : IntegralOn (R193LargeVolume.sectionLattice (latticeIn H) f) g :=
    fun x hx => hw (e x) ((restrict_isLattice H f x).mpr hx)
  have hg0 : g ≠ 0 := by
    intro hg
    apply hw0
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun hg z
  exact hLower g hgI hg0 r (fun x hx => hUp (e x) hx)

private theorem compact_bodyIn (K : Set (Space n)) (hK : IsCompact K) (H : Submodule ℝ (Space n)) :
    IsCompact (H.subtype ⁻¹' K) :=
  (H.isClosedEmbedding_subtype H.closed_of_finiteDimensional).isCompact_preimage hK

private theorem origin_bodyIn (K : Set (Space n)) (hOrigin : (0 : Space n) ∈ interior K)
    (H : Submodule ℝ (Space n)) : (0 : H) ∈ interior (H.subtype ⁻¹' K) :=
  mem_interior_iff_mem_nhds.mpr
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hOrigin))

private theorem symm_bodyIn (K : Set (Space n)) (hSym : ∀ x ∈ K, -x ∈ K)
    (H : Submodule ℝ (Space n)) : ∀ x ∈ H.subtype ⁻¹' K, -x ∈ H.subtype ⁻¹' K :=
  fun x hx => hSym (x : Space n) hx

/-- A concrete shortest-normal restriction from an arbitrary intermediate
lattice-spanned section, including both bounds of (137) for its chosen
width and the inherited half-width in the next section. -/
theorem exists_short_restriction (K : Set (Space n)) (hK : IsCompact K)
    (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K) (hOrigin : (0 : Space n) ∈ interior K)
    (H : Submodule ℝ (Space n)) (hLat : LatticeSpanned H)
    {i : ℕ} (hi : i < n) (hDim : Module.finrank ℝ H = n-i) {b : ℝ}
    (hLo : BodyWidthLower (H.subtype ⁻¹' K) (latticeIn H) b) :
    ∃ (f : Dual ℝ H) (h : ℝ), 0 < h ∧ b ≤ h ∧ h ≤ successiveMinimum (closedPolar K) i ∧
      IntegralOn (latticeIn H) f ∧ R193LargeVolume.PrimitiveOn (latticeIn H) f ∧
      (∀ x ∈ H.subtype ⁻¹' K, |f x| ≤ h) ∧ (∃ x ∈ H.subtype ⁻¹' K, f x = h) ∧
      BodyWidthLower (H.subtype ⁻¹' K) (latticeIn H) h ∧
      LatticeSpanned (restrictSubspace H f) ∧
      Module.finrank ℝ (restrictSubspace H f) = n-(i+1) ∧
      BodyWidthLower ((restrictSubspace H f).subtype ⁻¹' K) (latticeIn (restrictSubspace H f)) (h/2) := by
  let A := H.subtype ⁻¹' K
  have hA := compact_bodyIn K hK H
  have hAConv := hConv.linear_preimage H.subtype
  have hASym := symm_bodyIn K hSym H
  have hAOrigin := origin_bodyIn K hOrigin H
  let p := bodyGauge A hAConv hASym hAOrigin
  have hBall : {x | p x ≤ 1} = A :=
    Set.ext (R193LargeVolume.bodyGauge_unit_le_iff A hA.isClosed hAConv hASym hAOrigin)
  have hSpan := (latticeIn_spans_iff H).mpr hLat
  have : Nontrivial H := (Module.finrank_pos_iff (R := ℝ) (M := H)).mp
    (hDim.symm ▸ Nat.sub_pos_of_lt hi)
  obtain ⟨f, hfI, hf0, hPos, hBound, hMin, x, hx, hAt⟩ :=
    exists_shortest_integral_normal p (hBall.symm ▸ hA) (latticeIn H) hSpan (latticeIn_dualSeparates H)
  let h := dualWidth p f
  have hUp : ∀ x ∈ A, |f x| ≤ h :=
    (bodyGauge_width_iff A hA.isClosed hAConv hASym hAOrigin f hPos.le).mp hBound
  have hBody : BodyWidthLower A (latticeIn H) h := by
    intro w hw hw0 r hr
    have hr0 : 0 ≤ r := by simpa using hr 0 (interior_subset hAOrigin)
    exact hMin w hw hw0 r
      ((bodyGauge_width_iff A hA.isClosed hAConv hASym hAOrigin w hr0).mpr hr)
  have hSplit := R193LargeVolume.primitive_of_shortest p (latticeIn H) hSpan f hfI hf0 hPos hBound hMin
  have hNextSpan := R193LargeVolume.section_lattice_spans (latticeIn H) hSpan f hfI hSplit
  have hNextDim : Module.finrank ℝ (restrictSubspace H f) = n-(i+1) := by
    have hEq := (restrictEquiv H f).finrank_eq
    have hKer := Module.Dual.finrank_ker_add_one_of_ne_zero hf0
    omega
  have hNextLo := R193LargeVolume.body_section_half_width_lower A hA.isClosed hAConv hASym hAOrigin
    (latticeIn H) hSpan f hfI hf0 hPos hUp hBody
  have hxA : x ∈ A := show x ∈ A from hBall ▸ hx
  exact ⟨f, h, hPos, hLo f hfI hf0 h hUp, section_width_lower_le_succ_minimum K hK hSym H hi hDim hBody,
    hfI, hSplit, hUp, ⟨x, hxA, hAt⟩, hBody, (latticeIn_spans_iff _).mp (restrict_spans H f hNextSpan),
    hNextDim, restrict_body_width_lower K H f hNextLo⟩

/-- Reachable volume-restriction state with the exact inherited lower
width `a₁ / 2^i`. The lattice points span the real section. -/
def RestrictionState (K : Set (Space n)) (i : ℕ) (H : Submodule ℝ (Space n)) : Prop :=
  LatticeSpanned H ∧ Module.finrank ℝ H = n-i ∧
    BodyWidthLower (H.subtype ⁻¹' K) (latticeIn H) (successiveMinimum (closedPolar K) 0 / 2^i)

private theorem top_latticeSpanned (n : ℕ) : LatticeSpanned (⊤ : Submodule ℝ (Space n)) := by
  let u (i : Fin n) : Grid n := Pi.single i 1
  refine ⟨Finset.univ.image u, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp,
    ← (Pi.basisFun ℝ (Fin n)).span_eq]
  congr 2
  funext i k
  rw [Pi.basisFun_apply]
  by_cases h : k = i
  · subst k
    simp [u, realGrid]
  · simp [u, realGrid, Pi.single_eq_of_ne h]

private theorem top_width_lower (K : Set (Space n)) {h : ℝ} (hLower : BodyWidthLower K (standardLattice n) h) :
    BodyWidthLower ((⊤ : Submodule ℝ (Space n)).subtype ⁻¹' K) (latticeIn ⊤) h := by
  let e : (⊤ : Submodule ℝ (Space n)) ≃ₗ[ℝ] Space n := Submodule.topEquiv
  intro f hf hf0 r hBound
  let g : Dual ℝ (Space n) := f.comp e.symm.toLinearMap
  have hgI : IntegralOn (standardLattice n) g := fun x hx => hf (e.symm x) hx
  have hg0 : g ≠ 0 := by
    intro h
    apply hf0
    apply LinearMap.ext
    intro x
    have heq := DFunLike.congr_fun h (e x)
    change f (e.symm (e x)) = 0 at heq
    change f x = 0
    simpa only [LinearEquiv.symm_apply_apply] using heq
  exact hLower g hgI hg0 r (fun x hx => hBound (e.symm x) hx)

/-- Arbitrarily many of the source's shortest-normal restrictions,
starting from the actual standard lattice. -/
theorem exists_restriction_state (K : Set (Space n)) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hSym : ∀ x ∈ K, -x ∈ K) (hOrigin : (0 : Space n) ∈ interior K) (hSpan : SpansWithLatticePoints K)
    (j : ℕ) (hj : j ≤ n) :
    ∃ H : Submodule ℝ (Space n), RestrictionState K j H := by
  induction j with
  | zero =>
      refine ⟨⊤, top_latticeSpanned n, by simp, ?_⟩
      simpa only [pow_zero, div_one] using top_width_lower K (body_width_lower_first_minimum K hSym hSpan)
  | succ j ih =>
      have hjn : j < n := by omega
      obtain ⟨H, hLat, hDim, hLower⟩ := ih hjn.le
      obtain ⟨f, h, _, hLo, _, _, _, _, _, _, hLat', hDim', hLower'⟩ :=
        exists_short_restriction K hK hConv hSym hOrigin H hLat hjn hDim hLower
      refine ⟨restrictSubspace H f, hLat', hDim', ?_⟩
      intro w hw hw0 r hr
      have hCmp : successiveMinimum (closedPolar K) 0 / (2 : ℝ)^(j+1) ≤ h/2 := by
        rw [pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right hLo (by norm_num)
      exact hCmp.trans (hLower' w hw hw0 r hr)

private theorem two_mul_dim_le_two_pow {n : ℕ} (hn : 2 ≤ n) : (2*n : ℝ) ≤ 2^n := by
  have ht := Nat.lt_pow_self (n := n-1) (a := 2) (by decide)
  have hn' : n ≤ 2^(n-1) := by omega
  have h := Nat.mul_le_mul_left 2 hn'
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact_mod_cast h

/-- Exact arithmetic of the small covering scale in (144). -/
theorem covering_scale_le_one_over_four_dim {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n)
    {a : ℝ} (ha : (4 : ℝ)^n < a) :
    ((2 : ℝ)^(n-i)-1)/(2*(a/(2 : ℝ)^i)) ≤ 1/(4*(n : ℝ)) := by
  have ha0 : 0 < a := (by positivity : 0 < (4 : ℝ)^n).trans ha
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hPow : (2 : ℝ)^(n-i) * 2^i = 2^n := by rw [← pow_add, Nat.sub_add_cancel hi]
  calc
    _ ≤ (2 : ℝ)^(n-i)/(2*(a/(2 : ℝ)^i)) :=
      div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)
    _ = ((2 : ℝ)^(n-i) * 2^i)/(2*a) := by field_simp
    _ = (2 : ℝ)^n/(2*a) := by rw [hPow]
    _ ≤ (2 : ℝ)^n/(2*(4 : ℝ)^n) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left ha.le (by norm_num))
    _ = 1/(2*(2 : ℝ)^n) := by
      rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith [two_mul_dim_le_two_pow hn])

private theorem smul_body_mono (A : Set (Space n)) (hConv : Convex ℝ A)
    (h0 : 0 ∈ A) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hle : r ≤ R) :
    r • A ⊆ R • A := by
  rintro x ⟨a, ha, rfl⟩
  let t := r/R
  have ht0 : 0 ≤ t := div_nonneg hr hR.le
  have ht1 : t ≤ 1 := (div_le_one₀ hR).mpr hle
  have hta : t • a ∈ A := by
    simpa only [smul_zero, add_zero] using hConv ha h0 ht0 (sub_nonneg.mpr ht1)
      (by ring : t+(1-t)=1)
  exact Set.mem_smul_set.mpr ⟨t • a, hta, by
    have hEq : R * t = r := by dsimp [t]; field_simp
    rw [smul_smul, hEq]⟩

private theorem smul_bodyIn_mono (K : Set (Space n)) (hConv : Convex ℝ K) (hOrigin : (0 : Space n) ∈ K)
    (H : Submodule ℝ (Space n)) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hle : r ≤ R) :
    r • (H.subtype ⁻¹' K) ⊆ R • (H.subtype ⁻¹' K) := by
  rintro x ⟨a, ha, rfl⟩
  let t := r/R
  have ht0 : 0 ≤ t := div_nonneg hr hR.le
  have ht1 : t ≤ 1 := (div_le_one₀ hR).mpr hle
  have hta : t • a ∈ (H.subtype ⁻¹' K) := by
    have hConv' := hConv.linear_preimage H.subtype
    have hZero : (0 : H) ∈ H.subtype ⁻¹' K := hOrigin
    simpa only [smul_zero, add_zero] using hConv' ha hZero ht0 (sub_nonneg.mpr ht1)
      (by ring : t+(1-t)=1)
  exact Set.mem_smul_set.mpr ⟨t • a, hta, by
    have hEq : R * t = r := by dsimp [t]; field_simp
    rw [smul_smul, hEq]⟩

/-- Every reached section in the large-volume case has the exact small
covering estimate used to apply (8), as a pointwise cover by its actual
lattice. No measure comparison is assumed or claimed here. -/
theorem small_cover_of_restriction_state (K : Set (Space n)) (hn : 2 ≤ n)
    (hK : IsCompact K) (hConv : Convex ℝ K) (hSym : ∀ x ∈ K, -x ∈ K)
    (hOrigin : (0 : Space n) ∈ interior K) {i : ℕ} (hi : i < n) (H : Submodule ℝ (Space n))
    (hState : RestrictionState K i H) (hFirst : (4 : ℝ)^n < successiveMinimum (closedPolar K) 0) :
    ∀ x : H, ∃ y ∈ latticeIn H, x-y ∈ (1/(4*(n : ℝ))) • (H.subtype ⁻¹' K) := by
  obtain ⟨hLat, hDim, hLo⟩ := hState
  let a := successiveMinimum (closedPolar K) 0
  have ha : 0 < a := (by positivity : 0 < (4 : ℝ)^n).trans hFirst
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hPos : 0 < a/(2 : ℝ)^i := by positivity
  have hDPos : 0 < Module.finrank ℝ H := by omega
  have hCover := R193LargeVolume.body_cover_by_width_lower (H.subtype ⁻¹' K)
    (compact_bodyIn K hK H) (hConv.linear_preimage H.subtype) (symm_bodyIn K hSym H)
    (origin_bodyIn K hOrigin H) (latticeIn H) ((latticeIn_spans_iff H).mpr hLat)
    (latticeIn_dualSeparates H) hPos hLo hDPos
  intro x
  obtain ⟨y, hy, hxy⟩ := hCover x
  rw [hDim] at hxy
  have hr0 : 0 ≤ ((2 : ℝ)^(n-i)-1)/(2*(a/(2 : ℝ)^i)) :=
    div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
  exact ⟨y, hy, smul_bodyIn_mono K hConv (interior_subset hOrigin) H hr0
    (by positivity) (covering_scale_le_one_over_four_dim hn hi.le hFirst) hxy⟩

open R193ProductEndpoint (standardVolumeScale standardVolumeScale_pos ReverseVolumeProductBound
  polar_estimates_of_reverse_volume_product)

/-- The hard product branch at genuinely large volume forces the first
polar minimum above `4^n`, with exactly the original threshold. -/
theorem first_minimum_gt_four_pow (K : Set (Space n)) (hn : 2 ≤ n) (hK : IsCompact K)
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    (hSpan : SpansWithLatticePoints K) (hReverse : ReverseVolumeProductBound K)
    {j : ℕ} (hj : 1 ≤ j) (hSmall : 2*j < n)
    (hLarge : (16 : ℝ)^n < standardVolumeScale K)
    (hHard : (1/2 : ℝ)^n * standardVolumeScale K^j < initialMinimaProduct (closedPolar K) j) :
    (4 : ℝ)^n < successiveMinimum (closedPolar K) 0 := by
  let T := standardVolumeScale K
  have hT : 0 < T := standardVolumeScale_pos K (by omega) hK hOrigin
  have hAll := (polar_estimates_of_reverse_volume_product K hn hK hOrigin hSym hSpan hReverse).1
  have ha := R193Minima.polar_initial_products_of_total_and_hard_case hK hSym hSpan hT hSmall hAll
    hHard 1 hj
  have hA1 : (1/4 : ℝ)^n * T ≤ successiveMinimum (closedPolar K) 0 := by
    simpa [initialMinimaProduct] using ha
  calc
    _ = (1/4 : ℝ)^n * 16^n := by rw [← mul_pow]; norm_num
    _ < (1/4 : ℝ)^n * T := mul_lt_mul_of_pos_left hLarge (by positivity)
    _ ≤ _ := hA1

/-- Actual small covering on both endpoint lattices in the large-volume
hard-product case. This is the geometric input to (8) at the endpoints
of the original sequence of central restrictions, not (8) or (9). -/
theorem large_volume_hard_branch_small_endpoint_cover
    (K : Set (Space n)) (hn : 2 ≤ n) (hK : IsCompact K) (hConv : Convex ℝ K)
    (hOrigin : (0 : Space n) ∈ interior K) (hSym : ∀ x ∈ K, -x ∈ K)
    (hSpan : SpansWithLatticePoints K) (hReverse : ReverseVolumeProductBound K)
    {j : ℕ} (hj : 1 ≤ j) (hSmall : 2*j < n)
    (hLarge : (16 : ℝ)^n < standardVolumeScale K)
    (hHard : (1/2 : ℝ)^n * standardVolumeScale K^j < initialMinimaProduct (closedPolar K) j) :
    (∀ x : Space n, ∃ y ∈ standardLattice n, x-y ∈ (1/(4*(n : ℝ))) • K) ∧
      ∃ H : Submodule ℝ (Space n), RestrictionState K j H ∧
        ∀ x : H, ∃ y ∈ latticeIn H, x-y ∈ (1/(4*(n : ℝ))) • (H.subtype ⁻¹' K) := by
  have hFirst := first_minimum_gt_four_pow K hn hK hOrigin hSym hSpan hReverse hj hSmall hLarge hHard
  let a := successiveMinimum (closedPolar K) 0
  have ha : 0 < a := (by positivity : 0 < (4 : ℝ)^n).trans hFirst
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDimPos : 0 < Module.finrank ℝ (Space n) := by
    rw [Module.finrank_fin_fun]
    omega
  have hCover := R193LargeVolume.body_cover_by_width_lower K hK hConv hSym hOrigin
    (standardLattice n) standardLattice_spans standardLattice_dualSeparates ha
    (body_width_lower_first_minimum K hSym hSpan) hDimPos
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := hCover x
    rw [Module.finrank_fin_fun] at hxy
    have hr : 0 ≤ ((2 : ℝ)^n-1)/(2*a) :=
      div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)
    have hScale : ((2 : ℝ)^n-1)/(2*a) ≤ 1/(4*(n : ℝ)) := by
      simpa only [Nat.sub_zero, pow_zero, div_one] using
        covering_scale_le_one_over_four_dim hn (Nat.zero_le n) (i := 0) hFirst
    exact ⟨y, hy, smul_body_mono K hConv (interior_subset hOrigin) hr (by positivity) hScale hxy⟩
  · obtain ⟨H, hState⟩ := exists_restriction_state K hK hConv hSym hOrigin hSpan j (by omega)
    exact ⟨H, hState, small_cover_of_restriction_state K hn hK hConv hSym hOrigin
      (by omega) H hState hFirst⟩

end KiwiLean.R193LargeVolumeGrid
