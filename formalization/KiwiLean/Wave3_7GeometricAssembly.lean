import KiwiLean.Wave3_7ChartCut
import KiwiLean.Wave3_7GeneratorTrace
import KiwiLean.Wave3_7SymmetricPatches
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Assemble a prescribed finite list of caps and strict cuts on disjoint
charts of one integral host. The subtraction from the penultimate cuts
and the polynomial corrections from the grafts are both exact. -/
namespace KiwiLean.Wave3_7
open Set Polynomial
noncomputable section

variable {J : Type*} [Fintype J]

/-- The assigned closed corner neighborhood in the common host. -/
def requestedNeighborhood (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q))
    (cuts : List ℕ) (p : ℕ)
    (chart : Fin grafts.length ⊕ Fin cuts.length → LatticeLinearEquiv J)
    (apex : Fin grafts.length ⊕ Fin cuts.length → J → ℤ) :
    Fin grafts.length ⊕ Fin cuts.length → Set (J → ℝ)
  | .inl i =>
    let g := grafts.get i
    (chart (.inl i)).place (apex (.inl i)) ''
      graftCorner g.2.height (closedOrthant J) g.2.cutHeight
  | .inr i =>
    (chart (.inr i)).place (apex (.inr i)) ''
      graftCorner (cutHeightOn J p) (closedOrthant J) (cuts.get i)

/-- The allowed set in a request's local coordinates, prior to placement. -/
def requestedPatch (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q))
    (cuts : List ℕ) (p : ℕ) : Fin grafts.length ⊕ Fin cuts.length → Set (J → ℝ)
  | .inl i =>
    let g := (grafts.get i).2
    graftCap g.height g.freeRegion g.baseHeight ∪
      graftConnector g.height (closedOrthant J) g.freeRegion g.baseHeight g.cutHeight ∪
      {x | (g.cutHeight:ℝ) ≤ g.height x}
  | .inr i => {x | (cuts.get i : ℝ) ≤ cutHeightOn J p x}

/-- Geometric provenance of a realization on one integral host. The positions
in the two request lists identify all potentially nonintegral generators. -/
structure RequestTrace
    (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q)) (cuts : List ℕ)
    (p : ℕ) (K : Set (J → ℝ)) where
  host : Set (J → ℝ)
  chart : Fin grafts.length ⊕ Fin cuts.length → LatticeLinearEquiv J
  apex : Fin grafts.length ⊕ Fin cuts.length → J → ℤ
  integral : IsIntegralPolytope host
  subset : K ⊆ host
  disjoint : ∀ s t, s ≠ t → Disjoint (requestedNeighborhood grafts cuts p chart apex s)
    (requestedNeighborhood grafts cuts p chart apex t)
  keep : ∀ x ∈ host, (∀ s, x ∉ requestedNeighborhood grafts cuts p chart apex s) → x ∈ K
  mem_iff : ∀ x : J → ℝ, x ∈ K ↔ x ∈ host ∧ ∀ s,
    x ∈ (chart s).place (apex s) '' requestedPatch grafts cuts p s
  cap_near : ∀ i : Fin grafts.length,
    let g := (grafts.get i).2
    (chart (.inl i)).place (apex (.inl i)) '' graftCap g.height g.freeRegion g.baseHeight ⊆
      requestedNeighborhood grafts cuts p chart apex (.inl i)
  generated : ∀ A : Set (J → ℝ), range (castPoint (J := J)) ⊆ A →
    (∀ i : Fin grafts.length,
      let g := (grafts.get i).2
      GeneratedIn ((chart (.inl i)).place (apex (.inl i)) '' graftCap g.height g.freeRegion g.baseHeight) A) →
    (∀ i : Fin cuts.length, GeneratedIn ((chart (.inr i)).place (apex (.inr i)) ''
      graftSection (cutHeightOn J p) (closedOrthant J) (cuts.get i)) A) →
    GeneratedIn K A

/-- If the placed patches occur in reflected pairs on a reflection-invariant
host, the actual assembled polytope is reflection-invariant. -/
theorem RequestTrace.reflect_invariant
    {grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q)} {cuts : List ℕ}
    {p : ℕ} {K : Set (J → ℝ)} (trace : RequestTrace grafts cuts p K)
    (v : J → ℤ) (hhost : centralReflect v '' trace.host = trace.host)
    (hpairs : ∀ s, ∃ t,
      centralReflect v '' ((trace.chart s).place (trace.apex s) '' requestedPatch grafts cuts p s) =
        (trace.chart t).place (trace.apex t) '' requestedPatch grafts cuts p t) :
    centralReflect v '' K = K := by
  have inv := centralReflect_involutive v
  have keep (x : J → ℝ) (hx : x ∈ K) : centralReflect v x ∈ K := by
    obtain ⟨hxH,hxP⟩ := (trace.mem_iff x).mp hx
    apply (trace.mem_iff _).mpr
    refine ⟨hhost ▸ mem_image_of_mem _ hxH,?_⟩
    intro s
    obtain ⟨t,ht⟩ := hpairs s
    obtain ⟨y,hy,hyx⟩ := ht.symm ▸ hxP t
    rwa [← hyx,inv]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact keep y hy
  · intro hx
    exact ⟨_,keep x hx,inv x⟩

/-- With disjoint fitted corner charts in a common lattice host, a convex
rational polytope realizes the exact prescribed signed list of counts,
modulo an ordinary polynomial. Every unused host point is retained. -/
theorem realize_graft_and_cut_requests_with_charts
    (P₀ : Set (J → ℝ)) (h₀ : IsIntegralPolytope P₀) (hconv : Convex ℝ P₀)
    (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q))
    (cuts : List ℕ) (p : ℕ) (hp : 0 < p) (hM : ∀ i : Fin cuts.length, 0 < cuts.get i)
    (chart : Fin grafts.length ⊕ Fin cuts.length → LatticeLinearEquiv J)
    (apex : Fin grafts.length ⊕ Fin cuts.length → J → ℤ)
    (cover : ∀ s, P₀ ⊆ (chart s).place (apex s) '' closedOrthant J)
    (inside : ∀ s, requestedNeighborhood grafts cuts p chart apex s ⊆ P₀)
    (hdisj : ∀ s t, s ≠ t → Disjoint (requestedNeighborhood grafts cuts p chart apex s)
      (requestedNeighborhood grafts cuts p chart apex t))
    (anchor : J → ℝ) (ha : anchor ∈ P₀)
    (hfar : ∀ s, anchor ∉ requestedNeighborhood grafts cuts p chart apex s) :
    ∃ K : Set (J → ℝ), Convex ℝ K ∧ IsRationalPolytope K ∧ K ⊆ P₀ ∧
      (∀ x ∈ P₀, (∀ s, x ∉ requestedNeighborhood grafts cuts p chart apex s) → x ∈ K) ∧
      (∀ i : Fin grafts.length,
        let D := (grafts.get i).2
        let L := chart (.inl i)
        let t := apex (.inl i)
        let O := {x | chartHeight L D.height x < chartLevel L t D.height D.baseHeight}
        K ∩ O = (L.place t '' graftCap D.height D.freeRegion D.baseHeight) ∩ O) ∧
      (∀ i : Fin cuts.length, IsExposed ℝ K ((chart (.inr i)).place (apex (.inr i)) ''
        graftSection (cutHeightOn J p) (closedOrthant J) (cuts.get i))) ∧
      (∃ tr : RequestTrace grafts cuts p K, tr.host = P₀ ∧ tr.chart = chart ∧ tr.apex = apex) ∧
      ∃ B : ℚ[X], ∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard : ℚ) = B.eval (k : ℚ) +
        (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum -
          (cuts.map fun m => (Nat.card (StrictCut (Fintype.card J) p (m*k)) : ℚ)).sum := by
  let N := requestedNeighborhood grafts cuts p chart apex
  let cs (i : Fin cuts.length) : ChartCutSite P₀ := {
    chart := chart (.inr i)
    apex := apex (.inr i)
    p := p
    offset := cuts.get i
    denominatorPositive := hp
    offsetPositive := hM i
    cover := cover (.inr i)
    inside := inside (.inr i) }
  let gs (i : Fin grafts.length) : GraftSite P₀ :=
    (grafts.get i).2.toGraftSite (chart (.inl i)) (apex (.inl i)) (cover (.inl i)) (inside (.inl i))
  have eqG (i : Fin grafts.length) : graftCorner (gs i).h P₀ (gs i).b = N (.inl i) :=
    (grafts.get i).2.toGraftSite_corner _ _ _ _
  let cutList := List.ofFn cs
  let graftList := List.ofFn gs
  have cd : cutList.Pairwise (fun s t => Disjoint s.neighborhood t.neighborhood) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hdisj (.inr i) (.inr j) (fun he => hij.ne (Sum.inr.inj he))
  have gd : graftList.Pairwise (fun s t => Disjoint (graftCorner s.h P₀ s.b) (graftCorner t.h P₀ t.b)) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    rw [eqG,eqG]
    exact hdisj (.inl i) (.inl j) (fun he => hij.ne (Sum.inl.inj he))
  obtain ⟨hsub,hPr,hPc,hkeep,hcuts⟩ := cut_family_count h₀ hconv cutList cd
  let P := cutFamily cutList P₀
  have local_eq (s : GraftSite P₀) (hs : s ∈ graftList) :
      graftCorner s.h P s.b = graftCorner s.h P₀ s.b := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    ext x
    constructor
    · intro hx
      exact ⟨hsub hx.1,hx.2⟩
    · intro hx
      refine ⟨hkeep x hx.1 (fun t ht => ?_),hx.2⟩
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
      have hx' := hx
      rw [eqG] at hx'
      exact fun hh => disjoint_left.mp (hdisj (.inl i) (.inr j) (by simp)) hx' hh
  have above {x : J → ℝ} (hx : x ∈ P₀) (hf : ∀ i, x ∉ N (.inl i)) (s : GraftSite P₀)
      (hs : s ∈ graftList) : s.b ≤ s.h x := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    by_contra! h
    have hc : x ∈ graftCorner (gs i).h P₀ (gs i).b := ⟨hx,h.le⟩
    rw [eqG] at hc
    exact hf i hc
  have haP : anchor ∈ P := hkeep anchor ha (by
    intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact hfar (.inr i))
  obtain ⟨hKc,hKr,hKsub,C,hgrafts⟩ := graft_family_count
    h₀ graftList gd P hPc hPr hsub local_eq anchor haP (above ha fun i => hfar (.inl i))
  obtain ⟨A,hA⟩ := h₀.count
  refine ⟨graftFamily graftList P,hKc,hKr,hKsub.trans hsub,?_,?_,?_,?_,A+C,?_⟩
  · intro x hx hxN
    apply graftFamily_keeps graftList (hkeep x hx (by
      intro c hc
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
      exact hxN (.inr i)))
    exact above hx (fun i => hxN (.inl i))
  · intro i
    have hh := graftFamily_lower graftList gd hPc hsub
      (fun s hs ↦ (local_eq s hs).symm ▸ inter_subset_left) (gs i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change graftFamily graftList P ∩ {x | (gs i).h x < (gs i).a} = _
    rw [hh]
    congr 1
    exact chart_cap_eq ..
  · intro i
    let s := cs i
    let H := cutHeightOn J p
    let F := (chart (.inr i)).place (apex (.inr i)) ''
        graftSection H (closedOrthant J) (cuts.get i)
    let G := graftFamily graftList P
    have low {x : J → ℝ} (hx : x ∈ G) :
        (s.offset:ℝ) ≤ H ((s.chart.place s.apex).symm x) :=
      ((mem_cutFamily_iff cutList P₀ x).mp (hKsub hx)).2 s (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hF {x : J → ℝ} (hx : x ∈ F) :
        x ∈ G ∧ H ((s.chart.place s.apex).symm x) = (s.offset:ℝ) := by
      obtain ⟨y,hy,rfl⟩ := hx
      have hyN : (s.chart.place s.apex) y ∈ s.neighborhood := ⟨y,⟨hy.1,hy.2.le⟩,rfl⟩
      have hh : H ((s.chart.place s.apex).symm ((s.chart.place s.apex) y)) = (s.offset:ℝ) := by
        rw [AffineEquiv.symm_apply_apply]
        exact hy.2
      have hP : (s.chart.place s.apex) y ∈ P := by
        apply (mem_cutFamily_iff cutList P₀ _).mpr
        refine ⟨s.inside hyN,?_⟩
        intro c hc
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
        by_cases hji : j = i
        · subst j
          exact hh.ge
        · exact ((cs j).cut_keeps (P := P₀) Subset.rfl ⟨s.inside hyN,
            fun hn ↦ disjoint_left.mp (hdisj (.inr i) (.inr j)
              (fun he ↦ hji (Sum.inr.inj he).symm)) hyN hn⟩).2
      refine ⟨graftFamily_keeps graftList hP (above (s.inside hyN) ?_),hh⟩
      intro j hn
      exact disjoint_left.mp (hdisj (.inr i) (.inl j) (by simp)) hyN hn
    have coord (x : J → ℝ) : H ((s.chart.place s.apex).symm x) =
        chartHeight s.chart H x - chartHeight s.chart H (castPoint s.apex) := by
      rw [s.chart.place_symm_apply]
      exact map_sub (chartHeight s.chart H) _ _
    let f := LinearMap.toContinuousLinearMap (-chartHeight s.chart H)
    have order (x y : J → ℝ) : f y ≤ f x ↔
        H ((s.chart.place s.apex).symm x) ≤ H ((s.chart.place s.apex).symm y) := by
      rw [coord,coord]
      change -chartHeight s.chart H y ≤ -chartHeight s.chart H x ↔ _
      rw [neg_le_neg_iff,sub_le_sub_iff_right]
    change IsExposed ℝ G F
    intro hn
    obtain ⟨y,hy⟩ := hn
    refine ⟨f,?_⟩
    ext x; constructor
    · intro hx
      refine ⟨(hF hx).1,fun z hz ↦ (order x z).mpr ?_⟩
      rw [(hF hx).2]
      exact low hz
    · rintro ⟨hx,hxmax⟩
      have eq : H ((s.chart.place s.apex).symm x) = (s.offset:ℝ) :=
        le_antisymm (((order x y).mp (hxmax y (hF hy).1)).trans_eq (hF hy).2) (low hx)
      obtain ⟨z,hz,rfl⟩ := s.cover (hsub (hKsub hx))
      rw [AffineEquiv.symm_apply_apply] at eq
      exact ⟨z,⟨hz,eq⟩,rfl⟩
  · refine ⟨{
      host := P₀
      chart := chart
      apex := apex
      integral := h₀
      subset := hKsub.trans hsub
      disjoint := hdisj
      keep := ?_
      mem_iff := ?_
      cap_near := ?_
      generated := ?_ },rfl,rfl,rfl⟩
    · intro x hx hxN
      apply graftFamily_keeps graftList (hkeep x hx (by
        intro c hc
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
        exact hxN (.inr i)))
      exact above hx (fun i => hxN (.inl i))
    · intro x
      have hh := graftFamily_mem_iff graftList gd hPc hsub
        (fun s hs ↦ (local_eq s hs).symm ▸ inter_subset_left) anchor haP
        (above ha fun i ↦ hfar (.inl i)) x
      rw [hh,mem_cutFamily_iff]
      have hcap (i : Fin grafts.length) : (gs i).patch =
          (chart (.inl i)).place (apex (.inl i)) '' requestedPatch grafts cuts p (.inl i) :=
        (grafts.get i).2.patch_chart ..
      have hcut (i : Fin cuts.length) :
          ((cuts.get i:ℕ):ℝ) ≤ cutHeightOn J p (((chart (.inr i)).place (apex (.inr i))).symm x) ↔
            x ∈ (chart (.inr i)).place (apex (.inr i)) '' requestedPatch grafts cuts p (.inr i) := by
        let e := (chart (.inr i)).place (apex (.inr i))
        constructor
        · intro hx
          exact ⟨e.symm x,hx,e.apply_symm_apply x⟩
        · rintro ⟨y,hy,rfl⟩
          change ((cuts.get i:ℕ):ℝ) ≤ cutHeightOn J p y at hy
          simpa only [AffineEquiv.symm_apply_apply] using hy
      constructor
      · rintro ⟨⟨hx,hhc⟩,hhg⟩
        refine ⟨hx,?_⟩
        rintro (i | i)
        · exact hcap i ▸ hhg (gs i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
        · exact (hcut i).mp (hhc (cs i) (List.mem_ofFn.mpr ⟨i,rfl⟩))
      · rintro ⟨hx,hall⟩
        refine ⟨⟨hx,?_⟩,?_⟩
        · intro c hc
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
          exact (hcut i).mpr (hall (.inr i))
        · intro g hg
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
          exact (hcap i).symm ▸ hall (.inl i)
    · intro i
      exact image_mono (grafts.get i).2.capInCorner
    · intro W hW hCg hCs
      have hPg : GeneratedIn P W := cutFamily_generators h₀ hconv cutList cd W hW (by
        intro t ht
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
        exact hCs i)
      apply graftFamily_generators graftList gd W hW hPc hsub hPg
        (fun s hs ↦ (local_eq s hs).symm ▸ inter_subset_left)
      intro s hs
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact (chart_cap_eq ..).symm ▸ hCg i
  · intro k hk
    have heG : (graftList.map fun s => s.capCount k).sum =
        (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum := by
      unfold graftList
      rw [List.map_ofFn,← List.ofFn_getElem_eq_map grafts _]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact (grafts.get i).2.toGraftSite_count _ _ _ _ hk
    have heC : (cutList.map fun s => s.removedCount k).sum =
        (cuts.map fun m => Nat.card (StrictCut (Fintype.card J) p (m*k))).sum := by
      unfold cutList
      rw [List.map_ofFn,← List.ofFn_getElem_eq_map cuts _]
      rfl
    have hCut := congrArg (Nat.cast : ℕ → ℚ) (hcuts k hk)
    rw [heC,Nat.cast_add,Nat.cast_list_sum,List.map_map,(hA k hk).2] at hCut
    rw [hgrafts k hk,heG,eval_add]
    simpa [Function.comp_def] using (show
        ((dilatedLattice k P).ncard : ℚ) + (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum +
          C.eval (k : ℚ) = A.eval (k : ℚ) + C.eval (k : ℚ) +
          (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum -
          (cuts.map fun m => (Nat.card (StrictCut (Fintype.card J) p (m*k)) : ℚ)).sum from by
        simp only [Function.comp_def] at hCut
        linarith only [hCut])

/-- The count-only formulation of the same simultaneous construction. -/
theorem realize_graft_and_cut_requests
    (P₀ : Set (J → ℝ)) (h₀ : IsIntegralPolytope P₀) (hconv : Convex ℝ P₀)
    (grafts : List (Σ Q : Set (J → ℝ), PreparedOrthantGraft Q))
    (cuts : List ℕ) (p : ℕ) (hp : 0 < p) (hM : ∀ i : Fin cuts.length, 0 < cuts.get i)
    (chart : Fin grafts.length ⊕ Fin cuts.length → LatticeLinearEquiv J)
    (apex : Fin grafts.length ⊕ Fin cuts.length → J → ℤ)
    (cover : ∀ s, P₀ ⊆ (chart s).place (apex s) '' closedOrthant J)
    (inside : ∀ s, requestedNeighborhood grafts cuts p chart apex s ⊆ P₀)
    (hdisj : ∀ s t, s ≠ t → Disjoint (requestedNeighborhood grafts cuts p chart apex s)
      (requestedNeighborhood grafts cuts p chart apex t))
    (anchor : J → ℝ) (ha : anchor ∈ P₀)
    (hfar : ∀ s, anchor ∉ requestedNeighborhood grafts cuts p chart apex s) :
    ∃ K : Set (J → ℝ), Convex ℝ K ∧ IsRationalPolytope K ∧ K ⊆ P₀ ∧
      (∀ x ∈ P₀, (∀ s, x ∉ requestedNeighborhood grafts cuts p chart apex s) → x ∈ K) ∧
      ∃ B : ℚ[X], ∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard : ℚ) = B.eval (k : ℚ) +
        (grafts.map fun g => ((dilatedLattice k g.1).ncard : ℚ)).sum -
          (cuts.map fun m => (Nat.card (StrictCut (Fintype.card J) p (m*k)) : ℚ)).sum := by
  obtain ⟨K,hKc,hKr,hKsub,hkeep,_,_,_,B,hB⟩ := realize_graft_and_cut_requests_with_charts
    P₀ h₀ hconv grafts cuts p hp hM chart apex cover inside hdisj anchor ha hfar
  exact ⟨K,hKc,hKr,hKsub,hkeep,B,hB⟩

#print axioms realize_graft_and_cut_requests_with_charts
#print axioms realize_graft_and_cut_requests
end
end KiwiLean.Wave3_7
