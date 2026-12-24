import KiwiLean.R404.Dec24ShapeLocalMass
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Data.Set.Card.Arithmetic
/-! Read the local failed mass event at an actual translated center, and
charge every good box hit by the root cluster to actual sites of that
same cluster, not merely to open sites in arbitrary components. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Function MeasureTheory
open scoped ENNReal Classical BigOperators
def badAt (z:Site)(s k:ℕ):Set Config:=shiftConfig z ⁻¹' annularLight s k
private theorem d_shift (z x:Site):latticeDist z (z+x)=latticeDist 0 x:=by
  simpa only [add_zero] using latticeDist_add_left z 0 x
lemma rad_sub (z x:Site):siteRadius (-z+x)=latticeDist z x:=by
  change siteRadius (-z+x) = siteRadius (x-z)
  congr 1;abel
theorem badAt_reads (z:Site)(s k:ℕ):ReadsColors (boxAround z (8*s)) (badAt z s k):=by
  intro ω ν he
  apply light_reads s k
  intro x hx
  exact he (show z+x∈boxAround z (8*s) from (d_shift z x).trans_le hx)
theorem badAt_price (p:Set.Icc (0:ℝ) 1)(z:Site)(s k:ℕ):
    (siteLaw p).real (badAt z s k)=(siteLaw p).real (annularLight s k):=
  (measurePreserving_shiftConfig p z).measureReal_preimage
    ((light_reads s k).measurableSet (finite_boxAround _ _)).nullMeasurableSet
private theorem hit_from_inner {U:Set Site}{x y:Site}{r:ℕ}(w:Walk U x y)(hin:siteRadius x<r)
    (out:r≤siteRadius y):∃v,siteRadius v=r ∧ Walk (U∩boxAround 0 (2*r)) x v:=by
  rcases w.stay_or_first_exit (D:={z | siteRadius z<r}) hin with stays | ⟨a,b,wa,ab,op,notin⟩
  · exact False.elim ((not_lt_of_ge out) stays.target_mem.2)
  · have ar:siteRadius a<r:=wa.target_mem.2
    have br:r≤siteRadius b:=le_of_not_gt notin
    have up:=adjacent_siteRadius_le ab
    refine ⟨b,by omega,?_⟩
    exact (wa.mono (V:=U∩boxAround 0 (2*r)) (fun v h=>⟨h.1,boxZero_iff.mpr (by have t:siteRadius v<r:=h.2;omega)⟩)).tail ab
      ⟨op,boxZero_iff.mpr (by omega)⟩
theorem pays_sites {z x y:Site}{s k:ℕ}{ω:Config}(sp:0<s)(cx:x∈originCluster ω)(cy:y∈originCluster ω)
    (inn:latticeDist z x≤4*s/10)(far:4*s≤latticeDist z y)(good:ω∉badAt z s k):
    k≤(originCluster ω∩boxAround z (8*s)).ncard:=by
  let ν:=shiftConfig z ω
  let u:Site:=-z+x
  let v:Site:=-z+y
  have wx:=mem_originCluster_iff_walk.mp cx
  have wy:=mem_originCluster_iff_walk.mp cy
  have shifted:Walk (openSites ν) u v :=(wx.symm.trans wy).add_left (-z) (fun w hw=>by
    change ω (z+(-z+w))=true
    simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ω w=true from hw))
  have in0:siteRadius u≤4*s/10:=by simpa only [u,rad_sub] using inn
  have out0:4*s≤siteRadius v:=by simpa only [v,rad_sub] using far
  obtain ⟨b,br,ww⟩:=hit_from_inner shifted (by omega:siteRadius u<4*s) out0
  let W:=boxAround (0:Site) (8*s)
  have w:Walk (openSites ν∩W) u b:=by simpa only [show 2*(4*s)=8*s by omega] using ww
  have cost:k≤(reachedIn W u ν).ncard:=by
    by_contra! no
    apply good
    exact ⟨u,boxZero_iff.mpr in0,b,br,w,no⟩
  apply cost.trans
  apply Set.ncard_le_ncard_of_injOn (fun a:Site=>z+a) _ (add_right_injective z).injOn
    ((finite_boxAround z (8*s)).subset inter_subset_right)
  intro a ha
  have green:Walk (openSites ω) (z+u) (z+a):=(ha.mono inter_subset_left).add_left z (fun _ hh=>hh)
  have ee:z+u=x:=by dsimp [u];abel
  rw [ee] at green
  exact ⟨mem_originCluster_iff_walk.mpr (wx.trans green),(d_shift z a).trans_le ha.target_mem.2⟩
theorem pay_disjoint {ι:Type*} [Fintype ι] {C:Set Site} (cf:C.Finite)(D:ι→Set Site)
    (fin:∀i,(D i).Finite)(pa:Pairwise (Disjoint on D)) {k:ℕ} (each:∀i,k≤(C∩D i).ncard):
    Fintype.card ι*k ≤ C.ncard:=by
  have dis:Pairwise (Disjoint on fun i=>C∩D i):=fun _ _ h=>(pa h).mono inter_subset_right inter_subset_right
  calc
    _ = ∑ _i:ι,k:=by simp
    _ ≤ ∑i:ι,(C∩D i).ncard:=Finset.sum_le_sum fun i _=>each i
    _ = (⋃i,C∩D i).ncard:=by rw [Set.ncard_iUnion_of_finite (fun i=>(fin i).subset inter_subset_right) dis,finsum_eq_sum_of_fintype]
    _ ≤ C.ncard:=Set.ncard_le_ncard (iUnion_subset fun _=>inter_subset_left) cf
#print axioms pays_sites
#print axioms pay_disjoint
end KiwiLean.R404.Triangular.Shape
