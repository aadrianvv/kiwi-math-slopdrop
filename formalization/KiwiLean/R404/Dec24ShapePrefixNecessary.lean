import KiwiLean.R404.Dec24ShapePhysicalPrefix
import KiwiLean.R404.Dec24ShapeGoodPays
import KiwiLean.R404.Dec24ShapeDisjointCost
/-! An actual root-cluster radius/volume event forces a separated prefix
on which all but a uniformly bounded number of local annuli have failed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Function MeasureTheory
open scoped ENNReal Classical BigOperators
def coarseReach (H m:ℕ):ℕ:=H*(101*(m+1)+2)
def prefBox {m:ℕ}(H:ℕ)(P:CoarsePrefix m)(i:Fin m):Set Site:=
  boxAround (patchCenter H (P.center i.succ)) (40*H)
def prefBad {m:ℕ}(H k:ℕ)(P:CoarsePrefix m)(i:Fin m):Set Config:=
  badAt (patchCenter H (P.center i.succ)) (5*H) k
theorem prefix_boxes_disjoint {m H:ℕ}(hp:0<H)(P:CoarsePrefix m){i j:Fin (m+1)}(ne:i≠j):
    Disjoint (boxAround (patchCenter H (P.center i)) (40*H)) (boxAround (patchCenter H (P.center j)) (40*H)):=by
  have far:100<latticeDist (P.center i) (P.center j):=by
    rcases lt_or_gt_of_ne ne with a|a
    · exact P.sep i j a
    · rw [latticeDist_comm];exact P.sep j i a
  apply boxAround_disjoint_of_radius_lt
  rw [latticeDist_patchCenter]
  have F:=Nat.mul_lt_mul_of_pos_left far hp
  omega
theorem prefix_away {m H:ℕ}(hp:0<H)(P:CoarsePrefix m)(i:Fin m):
    Disjoint (boxAround (0:Site) H) (prefBox H P i):=by
  have d:=prefix_boxes_disjoint hp P (Fin.succ_ne_zero i).symm
  rw [P.start,show patchCenter H (0:Site)=0 by simp [patchCenter]] at d
  exact d.mono_left (fun x hx=>by change latticeDist 0 x≤40*H;exact (show latticeDist 0 x≤H from hx).trans (by omega))
theorem prefix_necessary {H m k G V:ℕ}(hp:0<H)(cap:V<(G+1)*k):
    {ω:Config | ((coarseReach H m:ℕ):ℝ≥0∞)≤clusterRadius ω ∧ clusterVolume ω≤(V:ℕ∞)}⊆
      ⋃P:CoarsePrefix m,manyBad (fullPlaneArm 0 H) (prefBad H k P) (m-G):=by
  rintro ω ⟨radius,mass⟩
  have L:0<coarseReach H m:=by dsimp [coarseReach];positivity
  obtain ⟨y,dy,wy⟩:=(le_clusterRadius_iff_hitsLayer L).mp radius
  have cy:y∈originCluster ω:=mem_originCluster_iff_walk.mpr (wy.mono inter_subset_left)
  have f:(originCluster ω).Finite:=Set.encard_ne_top_iff.mp
    (show clusterVolume ω≠⊤ from (mass.trans_lt (ENat.natCast_lt_top _)).ne)
  have cnt:(originCluster ω).ncard≤V:=by
    have exactc:=f.cast_ncard_eq
    change (originCluster ω).encard≤(V:ℕ∞) at mass
    rw [←exactc] at mass
    exact_mod_cast mass
  obtain ⟨P,visit,size⟩:=centers_from_open_path (m:=m) hp (by rw [dy];exact le_rfl) cy
  let B:=prefBad H k P
  let S:=Finset.univ.filter (fun i:Fin m=>ω∉B i)
  have pays (i:S):k≤(originCluster ω∩prefBox H P i.val).ncard:=by
    obtain ⟨v,cv,near⟩:=visit i.val.succ
    have dist:latticeDist 0 (patchCenter H (P.center i.val.succ))=H*latticeDist 0 (P.center i.val.succ):=by
      have zz:patchCenter H (0:Site)=0:=by ext <;> simp [patchCenter]
      simpa only [zz] using latticeDist_patchCenter H 0 (P.center i.val.succ)
    have zlen:latticeDist 0 (P.center i.val.succ)≤101*m:=(size _).trans (Nat.mul_le_mul_left _ (by omega))
    have yfar:20*H≤latticeDist (patchCenter H (P.center i.val.succ)) y:=by
      have tr:=latticeDist_triangle 0 (patchCenter H (P.center i.val.succ)) y
      change siteRadius (y-0)≤_ at tr
      rw [sub_zero,dy,dist] at tr
      dsimp [coarseReach] at tr
      have scale:=Nat.mul_le_mul_left H zlen
      nlinarith
    have notbad:ω∉B i.val:=(Finset.mem_filter.mp i.property).2
    have geom:=pays_sites (by omega:0<5*H) cv cy (by
      exact (show latticeDist _ v≤H from near).trans (by omega)) (by simpa only [show 4*(5*H)=20*H by omega] using yfar) notbad
    simpa only [prefBox,show 8*(5*H)=40*H by omega] using geom
  have D:Pairwise (Disjoint on fun i:S=>prefBox H P i.val):=by
    intro i j h
    exact prefix_boxes_disjoint hp P (fun eq=>h (Subtype.ext (Fin.succ_injective _ eq)))
  have count:= (pay_disjoint f (fun i:S=>prefBox H P i.val) (fun _=>finite_boxAround _ _) D pays).trans cnt
  have finiteNum:S.card*k≤V:=by simpa only [Fintype.card_coe] using count
  have goods:S.card≤G:=by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_right k h).trans finiteNum)) cap
  let F:=Finset.univ.filter fun i:Fin m=>ω∈B i
  have num:F.card+S.card=m:=by
    simpa only [F,S,Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i:Fin m=>ω∈B i)
  refine mem_iUnion.mpr ⟨P,?_,F,by omega,fun i hi=>(Finset.mem_filter.mp hi).2⟩
  rw [origin_fullPlaneArm_eq_radius hp]
  exact (show (H:ℝ≥0∞)≤(coarseReach H m:ℕ) by exact_mod_cast
    (show H≤coarseReach H m by dsimp [coarseReach];nlinarith)).trans radius
#print axioms prefix_necessary
end KiwiLean.R404.Triangular.Shape
