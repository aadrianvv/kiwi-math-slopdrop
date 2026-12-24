import KiwiLean.R404.Dec24GPSNativeMacroBoolean
import KiwiLean.R404.TriangularPrimitiveMacroLimit
import Mathlib.Topology.Sequences

/-! All sampled macroscopic numerators and denominators follow from the
actual GPS interior topology on one ordinary law. The states are coupled
only with the discrete events at their own mesh; no limit coupling is
assumed. One cofinal set of cutoffs works for *ALL* finite marked tuples. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology symmDiff BigOperators
private theorem tendstoOfPositiveSequences
    {Y : Type*} {f : ℝ → Y} {l : Filter Y}
    (h : ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop → Tendsto (f ∘ R) atTop l) :
    Tendsto f atTop l := by
  apply Filter.tendsto_iff_seq_tendsto.2
  intro R hR
  let R' (n : ℕ) := max (R n) 1
  have he : R =ᶠ[atTop] R' := ((tendsto_atTop.1 hR) 1).mono (fun n hn=>(max_eq_left hn).symm)
  exact (h R' (fun n=>zero_lt_one.trans_le (le_max_right _ _)) (hR.congr' he)).congr' (he.fun_comp f).symm

structure NativeWeakMacro {ι σ : Type*} (ν:ProbabilityMeasure State)
    {z : ι→PhysicalPlane} {o:ι} {lam:ℝ} (f:σ→NearCriticalMultipointPath z o lam) where
  straighten : GPSArc.InteriorArcCharts PhysicalPlane
  ordinary : ∀j,∃q C β:ℝ,0<q ∧ q≤1 ∧ 0≤C ∧ 0<β ∧ ShortcutUnitPublishedInputs (f j).p q C β
  cofinal : ∀j (R:ℕ→ℝ) (rp:∀n,0<R n),Tendsto R atTop atTop →
    Tendsto (fun n=>meshStateLaw (⟨R n,rp n⟩,(f j).p (R n))) atTop (𝓝 ν)
  maxArmRadius : ℝ
  maxArmRadius_pos : 0<maxArmRadius
  annulusLower : ∀j (i:ι) (a b:ℝ),0<a→a<b→b<maxArmRadius→
    ∃ c:ℝ,0<c ∧ ∀ᶠ R in atTop,c ≤ (siteLaw ((f j).p R)).real (locatedDiskArm R (z i) a b)

theorem NativeWeakMacro.goodMultipointDiskRadii_of_good_tests
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : NativeWeakMacro ν f)
    {Kcut b δ a b₀ : ℝ} (ha : 0 < a) (haδ : a ≤ δ) (hδb : δ < b)
    (hb : b < b₀) (hbPort : b < raw.maxArmRadius) (hCut : δ < Kcut) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    (hArmGood : ∀ i, ShortcutDiagonalGood (fun t => (ν : Measure State).real (interiorQuadTopology.limitAnnulus (z i) t.1 t.2)) a b)
    (hPairGood : ∀ i : {i // i ≠ o}, ShortcutRightGood
      (fun r => (ν : Measure State).real (interiorQuadTopology.limitPair (z o) (z i.val) r)) δ)
    (hExitGood : ShortcutDiagonalGood (fun t => (ν : Measure State).real (interiorQuadTopology.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    GoodMultipointDiskRadii f Kcut b δ a := by
  classical
  let LA := ⋂ i, interiorQuadTopology.limitAnnulus (z i) a b
  let LP := ⋂ i : {i // i ≠ o}, interiorQuadTopology.limitPair (z o) (z i.val) δ
  let LE := interiorQuadTopology.limitAnnulus 0 δ Kcut
  have haB : a < b := haδ.trans_lt hδb
  have hδ : 0 < δ := ha.trans_le haδ
  have hSeq (j : σ) (R : ℕ → ℝ) (hR₀ : ∀ n, 0 < R n) (hR : Tendsto R atTop atTop) :
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real (jointLocatedDiskArms (R n) a b z)) atTop (𝓝 ((ν : Measure State).real LA)) ∧
      Tendsto (fun n => (siteLaw ((f j).p (R n))).real
        (jointLocatedDiskArms (R n) a b z ∩ euclideanProxyEvent (R n) δ Kcut z o)) atTop
        (𝓝 ((ν : Measure State).real (LA ∩ (LP ∩ LEᶜ)))) := by
    obtain ⟨q,C,β,hq,hq₁,hC,hβ,H⟩ := raw.ordinary j
    exact native_macro_boolean ν hR₀ hR (raw.cofinal j R hR₀ hR)
      raw.straighten hq hq₁ hC hβ H z o hz0 ha haδ haB hCut
      (fun i => by have h := hSep (Ne.symm i.property); linarith only [h,hδb,hb,hδ])
      hArmGood hPairGood hExitGood
  have hA (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real (jointLocatedDiskArms R a b z))
      atTop (𝓝 ((ν : Measure State).real LA)) :=
    tendstoOfPositiveSequences (fun R hp hR => (hSeq j R hp hR).1)
  have hN (j : σ) : Tendsto (fun R : ℝ => (siteLaw ((f j).p R)).real
      (jointLocatedDiskArms R a b z ∩ euclideanProxyEvent R δ Kcut z o))
      atTop (𝓝 ((ν : Measure State).real (LA ∩ (LP ∩ LEᶜ)))) :=
    tendstoOfPositiveSequences (fun R hp hR => (hSeq j R hp hR).2)
  let j : σ := Classical.choice inferInstance
  have hOne (i : ι) := raw.annulusLower j i a b ha haB hbPort
  choose c hc hLower using hOne
  have hProd : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  have ht : ∀ᶠ R : ℝ in atTop, (∏ i, c i) ≤ (siteLaw ((f j).p R)).real (jointLocatedDiskArms R a b z) := by
    have hAll := eventually_all.2 hLower
    have hGeom := eventual_multipoint_arm_geometry (f j) (half_pos (ha.trans haB))
      (half_lt_self (ha.trans haB)) hb hSep
    filter_upwards [hAll,hGeom] with R hn ⟨hR,_,hDis,_⟩
    rw [measureReal_joint_locatedDiskArms_eq_prod _ hR z haB hDis]
    exact Finset.prod_le_prod₀ (fun i _ => (hc i).le) (fun i _ => hn i)
  have hPos : 0 < (ν : Measure State).real LA := hProd.trans_le (ge_of_tendsto (hA j) ht)
  exact ⟨_,_,hPos,fun j => ⟨hN j,hA j⟩⟩


theorem native_good_in_interval {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂(volume : Measure ℝ), P r) {a b : ℝ} (h : a < b) :
    ∃ r ∈ Ioo a b, P r := by
  by_contra! hNo
  have H := hP.mono (fun x hx hxI => hNo x hxI hx)
  have H₀ : (volume : Measure ℝ) (Ioo a b) = 0 := measure_eq_zero_iff_ae_notMem.2 H
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at H₀
  exact (not_le_of_gt (sub_pos.mpr h)) H₀

theorem NativeWeakMacro.macroDiskLimits_of_good_cutoff
    {ι σ : Type*} [Fintype ι] [Nontrivial ι] [Nonempty σ] {ν : ProbabilityMeasure State}
    {z : ι → PhysicalPlane} {o : ι} {lam : ℝ} {f : σ → NearCriticalMultipointPath z o lam}
    (raw : NativeWeakMacro ν f)
    {Kcut b₀ : ℝ} (hb₀ : 0 < b₀) (hCut : 0 < Kcut) (hz0 : z o = 0)
    (hSep : Pairwise (fun i j => 4*b₀ < dist (z i) (z j)))
    (hCutGood : ∀ᵐ δ ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (interiorQuadTopology.limitAnnulus 0 t.1 t.2)) δ Kcut) :
    MultipointMacroDiskLimits f Kcut := by
  have hAllB : ∀ᵐ b ∂(volume : Measure ℝ), ∀ i, ∀ᵐ r ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (interiorQuadTopology.limitAnnulus (z i) t.1 t.2)) r b :=
    ae_all_iff.2 (fun i => interiorQuadTopology.ae_good_annulus_radii (z i) (ν : Measure State))
  have hAllPair : ∀ᵐ δ ∂(volume : Measure ℝ), ∀ i : {i // i ≠ o},
      ShortcutRightGood (fun r => (ν : Measure State).real (interiorQuadTopology.limitPair (z o) (z i.val) r)) δ :=
    ae_all_iff.2 (fun i => interiorQuadTopology.ae_good_pair_radii (z o) (z i.val) (ν : Measure State))
  intro B hB
  obtain ⟨b,hb,hbG⟩ := native_good_in_interval hAllB
    (lt_min hB (lt_min hb₀ raw.maxArmRadius_pos))
  have hb₀' : b < b₀ := hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hbPort : b < raw.maxArmRadius := hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b,⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩,fun E hE => ?_⟩
  obtain ⟨δ,hδ,⟨hδPair,hδCut⟩⟩ := native_good_in_interval (hAllPair.and hCutGood)
    (lt_min hE (lt_min hb.1 hCut))
  have hδb : δ < b := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδK : δ < Kcut := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ,⟨hδ.1,hδ.2.trans_le (min_le_left _ _)⟩,fun N hN => ?_⟩
  have haGood : ∀ᵐ r ∂(volume : Measure ℝ), ∀ i,
      ShortcutDiagonalGood (fun t => (ν : Measure State).real (interiorQuadTopology.limitAnnulus (z i) t.1 t.2)) r b := ae_all_iff.2 hbG
  obtain ⟨a,ha,haG⟩ := native_good_in_interval haGood (lt_min hN hδ.1)
  exact ⟨a,⟨ha.1,ha.2.trans_le (min_le_left _ _)⟩,
    raw.goodMultipointDiskRadii_of_good_tests ha.1 (ha.2.trans_le (min_le_right _ _)).le hδb hb₀'
      hbPort hδK hz0 hSep haG hδPair hδCut⟩



theorem native_cofinal_good_cutoff (ν : ProbabilityMeasure State) (L:ℝ) :
    ∃K : ℝ,L≤K ∧ 0<K ∧ ∀ᵐ δ ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun t=>(ν:Measure State).real (interiorQuadTopology.limitAnnulus 0 t.1 t.2)) δ K := by
  obtain ⟨K,hK,good⟩:=native_good_in_interval (interiorQuadTopology.ae_good_annulus_radii 0 (ν:Measure State))
    (show max L 0 < max L 0+1 by linarith)
  exact ⟨K,(le_max_left L 0).trans hK.1.le,lt_of_le_of_lt (le_max_right L 0) hK.1,good⟩
#print axioms NativeWeakMacro.macroDiskLimits_of_good_cutoff
#print axioms native_cofinal_good_cutoff
end KiwiLean.R404.Triangular.GPSPlane
end
