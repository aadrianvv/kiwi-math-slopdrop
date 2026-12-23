import KiwiLean.R404.Dec23PeriodicClipping
import KiwiLean.R404.Dec23PeriodicGateProduct
/-! Genuine finite-cutoff error for the arbitrary tagged full-plane
cluster, for either sign of the physical Bernoulli parameter.
The *same* local exceptional event controls the two laws, so there is
no independent torus estimate and no boundary-pivotal cost. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Function MeasureTheory Pivotal
open scoped ENNReal Classical BigOperators

theorem single_local_discrepancy {Γ ι:Type*} [AddCommGroup Γ](π:Site→+Γ)(a:Site)(u:ι→Site)
    {U:Set Site}(fin:U.Finite)(chart:Set.InjOn π U)(p:Icc (0:ℝ) 1){G:Set Config}(read:ReadsSites U G)
    (plane:planeRoot a u⊆boundedRoot U a u∪G)
    (quot:periodicRoot π a u⊆{w|broadcast π w∈boundedRoot U a u}∪{w|broadcast π w∈G}):
    |(quotientBits Γ p).real (periodicRoot π a u)-(siteLaw p).real (planeRoot a u)|≤(siteLaw p).real G:=by
  have B:=price_bounded π fin chart a u p
  have g:(quotientBits Γ p).real {w|broadcast π w∈G}=(siteLaw p).real G:=chart_probability π fin chart read p
  have lo:=measureReal_mono (μ:=siteLaw p) (bounded_subset_plane U a u) (measure_ne_top _ _)
  have both:=measureReal_mono (μ:=quotientBits Γ p) (bounded_subset_periodic π U a u) (measure_ne_top _ _)
  have hi:=(measureReal_mono (μ:=siteLaw p) plane (measure_ne_top _ _)).trans (measureReal_union_le ..)
  have quo:=(measureReal_mono (μ:=quotientBits Γ p) quot (measure_ne_top _ _)).trans (measureReal_union_le ..)
  rw [B] at both
  rw [B,g] at quo
  exact abs_le.mpr ⟨by linarith only [hi,both],by linarith only [quo,lo]⟩

theorem walk_to_outer_test {w:Config}{a b:Site}{s N:ℕ}(sp:1≤s)(sn:s≤N)(out:b∉boxAround a N)
    (path:Walk (openSites w) a b):OpenAnnulus w a s N:=by
  obtain ⟨y,atN,P⟩:=walk_first_hit_radius_prefix path (show a∈boxAround a N by simp [boxAround,latticeDist_self]) out
  have ins:a∈boxAround a (s-1):=by simp [boxAround,latticeDist_self]
  obtain ⟨x,atS,Q⟩:=after_last_inner sp P ins (show y∉boxAround a (s-1) from fun e=>(show ¬latticeDist a y≤s-1 by omega) e)
  exact ⟨x,y,atS,atN,by simpa only [inter_assoc] using Q⟩

theorem tagged_cutoff_price {Γ ι:Type*} [AddCommGroup Γ](π:Site→+Γ)(tags:ι→Site)(z:ι)(p:Icc (0:ℝ) 1)
    (I:Finset ι)(r:ι→ℕ)(v:ι→ι){s N:ℕ}(sp:1≤s)(sn:s≤N)
    (chart:Set.InjOn π (boxAround (tags z) N))(inside:∀j,tags j∈boxAround (tags z) N)
    (early:masks (fun j=>boxAround (tags j) (r j)) I⊆boxAround (tags z) (s-1))
    (far:∀j∈I,Disjoint (boxAround (tags j) (r j)) (π ⁻¹' {π (tags (v j))}))
    (positive:∀j∈I,0<r j)(separate:(I:Set ι).PairwiseDisjoint (fun j=>boxAround (tags j) (r j))):
    |(quotientBits Γ p).real (periodicRoot π (tags z) tags)-(siteLaw p).real (planeRoot (tags z) tags)|≤
      (∏j∈I,(siteLaw p).real (fullPlaneArm (tags j) (r j)))*(siteLaw p).real {w|OpenAnnulus w (tags z) s N}:=by
  let a:=tags z
  let D(j:ι):Set Site:=boxAround (tags j) (r j)
  let A(j:ι):Set Config:=fullPlaneArm (tags j) (r j)
  let G:Set Config:={w|OpenAnnulus w a s N}
  let U:=boxAround a N
  let V:=U∩(boxAround a (s-1))ᶜ
  have f(j:ι)(_hj:j∈I):(D j).Finite:=finite_boxAround _ _
  have g(j:ι)(_hj:j∈I):ReadsSites (D j) (A j):=reads_fullPlaneArm _ _
  have rad:a∈U:=by simp [U,boxAround,latticeDist_self]
  have small:masks D I⊆U:=fun y hy=>(show latticeDist a y≤s-1 from early hy).trans (by omega)
  have pair:ReadsSites U (tests A I∩G):=by
    intro w b eq
    exact and_congr (all_reads D A I g w b (fun y hy=>eq y (small hy))) (reads_openAnnulus a s N w b (fun y hy=>eq y hy.1))
  have cap: |(quotientBits Γ p).real (periodicRoot π a tags)-(siteLaw p).real (planeRoot a tags)|≤(siteLaw p).real (tests A I∩G):=by
    apply single_local_discrepancy π a tags (finite_boxAround _ _) chart p pair
    · intro w root
      by_cases good:w∈boundedRoot U a tags
      · exact Or.inl good
      obtain ⟨b,out,path⟩:=planar_failed_cut a a tags N rad root good
      refine Or.inr ⟨?_,walk_to_outer_test sp sn out path⟩
      intro j hj
      have away:tags (v j)∉D j:=fun h=>Set.disjoint_left.mp (far j hj) h rfl
      exact ⟨tags (v j),(Nat.lt_of_not_ge away).le,(root j).symm.trans (root (v j))⟩
    · intro w root
      by_cases good:broadcast π w∈boundedRoot U a tags
      · exact Or.inl good
      obtain ⟨b,out,path⟩:=periodic_failed_cut π a a tags N rad inside chart root good
      refine Or.inr ⟨?_,walk_to_outer_test sp sn out path⟩
      have all:= (together_iff_root π tags z w).mpr root
      intro j hj
      exact (link_tag_gates π w (tags j) {π (tags (v j))} (s:=1) le_rfl (positive j hj) (far j hj) (all j (v j))).1
  apply cap.trans_eq
  have off:Disjoint (masks D I) V:=Set.disjoint_left.mpr fun _ l q=>q.2 (early l)
  have H:=measureReal_inter_of_reads p (finite_masks D I f) ((finite_boxAround a N).subset (inter_subset_left:V⊆U)) off (all_reads D A I g) (reads_openAnnulus a s N)
  rw [H,planar_gate_product p D A I f separate g]

#print axioms single_local_discrepancy
#print axioms tagged_cutoff_price
end KiwiLean.R404.Triangular.PeriodicPlateau