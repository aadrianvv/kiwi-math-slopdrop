import KiwiLean.R404.TriangularMultiToGrowth

/-!
# Disjoint inner source and annular tests on the rounded lattice

Every source arm of length r > 2t exhibits two arms on disjoint
supports: the source test in the box of size s-1 and a box arm
between layers s and t. The annular tests at the origin also compare
directly to the two relocated-start tests in the inside-out coupling.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open MeasureTheory Set
noncomputable section

variable {s t : ℕ} {r a b C R : ℝ} {x : Site} {z : PhysicalPlane}
  {p : Icc (0:ℝ) 1}

theorem annulus_extract {ω : Config} {u v : Site} (hs : 1 ≤ s) (st : s ≤ t)
    (hu : u ∈ boxAround 0 (s-1)) (hv : v ∉ boxAround 0 t)
    (path : Walk (openSites ω) u v) : OpenAnnulus ω 0 s t := by
  have lu : latticeDist 0 u ≤ s-1 := hu
  obtain ⟨y,hy,P⟩ := walk_first_hit_radius_prefix path
    (show u ∈ boxAround 0 t from (show latticeDist 0 u ≤ t by omega)) hv
  obtain ⟨w,hw,Q⟩ := after_last_inner hs P hu
    (show y ∉ boxAround 0 (s-1) from fun e => (show ¬ latticeDist 0 y ≤ s-1 by omega) e)
  exact ⟨w,y,hw,hy,by simpa only [inter_assoc] using Q⟩

theorem point_annulus_split (hs : 1 ≤ s) (st : s ≤ t) (far : 2*(t:ℝ) < r)
    (p : Icc (0:ℝ) 1) : euclideanArmProb p r ≤
      (siteLaw p).real (fullPlaneArm 0 (s-1)) * (siteLaw p).real {ω | OpenAnnulus ω 0 s t} := by
  have d : Disjoint (boxAround 0 (s-1)) (boxAround 0 t ∩ (boxAround 0 (s-1))ᶜ) :=
    Set.disjoint_left.mpr fun _ h h' => h'.2 h
  rw [← measureReal_inter_of_reads p (finite_boxAround 0 (s-1))
    ((finite_boxAround 0 t).subset inter_subset_left) d
    (reads_fullPlaneArm 0 (s-1)) (reads_openAnnulus 0 s t)]
  refine measureReal_mono ?_
  rintro ω ⟨y,hy,yr⟩
  have w := mem_originCluster_iff_walk.mp hy
  have out : t < latticeDist 0 y := by
    have le : (t:ℝ) < (latticeDist 0 y:ℝ) := by
      linarith only [far,yr,euclideanRadius_le_two_latticeDist_zero y]
    exact_mod_cast le
  refine ⟨⟨y,by omega,w⟩,annulus_extract hs st ?_ (not_le.mpr out) w⟩
  simp [boxAround,latticeDist,siteRadius]

theorem annulus_prob_shift (p : Icc (0:ℝ) 1) (x : Site) (s t : ℕ) :
    (siteLaw p).real (shiftConfig x ⁻¹' {ω | OpenAnnulus ω 0 s t}) =
      (siteLaw p).real {ω | OpenAnnulus ω 0 s t} := by
  have meas := (reads_openAnnulus 0 s t).asColors.measurableSet
    ((finite_boxAround 0 t).subset inter_subset_left)
  rw [← map_measureReal_apply (measurePreserving_shiftConfig p x).measurable meas,
    (measurePreserving_shiftConfig p x).map_eq]

theorem annulus_into_located (hR : 0 < R)
    (hx : dist (scaledEquilateral R x) z ≤ C/R) (inner : 2*(s:ℝ)+C ≤ a*R)
    (outer : 2*(b*R+C) ≤ (t:ℝ)) (p : Icc (0:ℝ) 1) :
    (siteLaw p).real {ω | OpenAnnulus ω 0 s t} ≤ (siteLaw p).real (locatedDiskArm R z a b) := by
  rw [← annulus_prob_shift p x]
  refine measureReal_mono ?_
  rintro ω ⟨u,v,hu,hv,path⟩
  refine ⟨x+u,?_,x+v,?_,path.add_left x (fun _ h => h.1)⟩
  · have near := (dist_triangle (scaledEquilateral R (x+u))
        (scaledEquilateral R x) z).trans (add_le_add le_rfl hx)
    rw [dist_scaledEquilateral_eq hR,add_sub_cancel_left,
      ← add_div,le_div_iff₀ hR] at near
    have ubd := euclideanRadius_le_two_latticeDist_zero u
    rw [hu] at ubd
    exact (mul_le_mul_iff_left₀ hR).mp (near.trans (by linarith only [ubd,inner]))
  · have far := (dist_triangle (scaledEquilateral R (x+v)) z
        (scaledEquilateral R x))
    rw [dist_comm z] at far
    have f := far.trans (add_le_add le_rfl hx)
    rw [dist_scaledEquilateral_eq hR,add_sub_cancel_left,div_le_iff₀ hR,
      add_mul,div_mul_cancel₀ _ hR.ne'] at f
    have vbd := latticeRadius_le_twice_euclidean v
    simp only [latticeDist,sub_zero] at hv
    rw [hv] at vbd
    change b ≤ dist (scaledEquilateral R (x+v)) z
    exact (mul_le_mul_iff_left₀ hR).mp (by linarith only [vbd,outer,f])

theorem box_into_annulus (hR : 0 < R)
    (hx : dist (scaledEquilateral R x) z ≤ C/R) (st : s+1 ≤ t)
    (outer : 2*(t:ℝ)+C < b*R) (p : Icc (0:ℝ) 1) :
    (siteLaw p).real {ω | OpenBetween ω (boxAround x s) (locatedExterior R z b)} ≤
      (siteLaw p).real {ω | OpenAnnulus ω 0 (s+1) t} := by
  rw [← annulus_prob_shift p x]
  refine measureReal_mono ?_
  rintro ω ⟨u,hu,v,hv,path⟩
  have w := path.add_left (-x) (V := openSites (shiftConfig x ω)) (fun k hk => by
    change ω (x+(-x+k)) = true
    simpa only [← add_assoc,add_neg_cancel,zero_add] using (show ω k = true from hk))
  apply annulus_extract (by omega) st _ _ w
  · change latticeDist 0 (-x+u) ≤ s+1-1
    rw [Nat.add_sub_cancel,latticeDist,sub_zero,add_comm,← sub_eq_add_neg]
    exact hu
  intro hv'
  have r : siteRadius (v-x) ≤ t := by
    change latticeDist 0 (-x+v) ≤ t at hv'
    simpa only [latticeDist,sub_zero,add_comm (-x),← sub_eq_add_neg] using hv'
  have rv : (siteRadius (v-x):ℝ) ≤ t := by exact_mod_cast r
  have lower : b ≤ dist (scaledEquilateral R v) z := hv
  have d := lower.trans ((dist_triangle (scaledEquilateral R v)
    (scaledEquilateral R x) z).trans (add_le_add le_rfl hx))
  rw [dist_scaledEquilateral_eq hR,← add_div,le_div_iff₀ hR] at d
  linarith only [d,outer,rv,euclideanRadius_le_two_siteRadius (v-x)]

end
end KiwiLean.R404.Triangular.Pivotal
