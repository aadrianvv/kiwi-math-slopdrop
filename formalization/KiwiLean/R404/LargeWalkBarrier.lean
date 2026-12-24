import KiwiLean.R404.ProjectionBK
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R398.Dec23CriticalColorReversal
import KiwiLean.R398.FiniteHarrisFamily
import KiwiLean.R404.TriangularRectangleWalkTrim

/-! # Closed barriers for long walks in a finite box

At criticality require both a vertical and a horizontal closed crossing
in each strip of a fixed mesh. Positive association gives this grid a
probability bounded below independently of scale. A walk spanning two
mesh spacings would have to meet a closed crossing. -/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection

open Set MeasureTheory KiwiLean.R398 KiwiLean.R398.Arm
open scoped Classical
noncomputable section

private def strips (M d : ℕ) (i : Fin M) :=
  horizontalRect 0 (i.val*d) (M*d) d ∩ verticalRect (i.val*d) 0 d (M*d)

private def grid (M d : ℕ) := ⋂ i : Fin M, strips M d i

private theorem grid_bound {M : ℕ} (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 32 ≤ d →
      MeasurableSet (grid M d) ∧ c ≤ (siteLaw critical).real (grid M d) := by
  obtain ⟨p,hp,H⟩ := critical_fixed_aspect M hM
  refine ⟨(p*p)^M, by positivity, ?_⟩
  intro d hd
  let W (i : Fin M) := axisRectangle 0 (i.val*d) (M*d) d ∪
    axisRectangle (i.val*d) 0 d (M*d)
  have fin (i : Fin M) : (W i).Finite :=
    (axisRectangle_finite _ _ _ _).union (axisRectangle_finite _ _ _ _)
  have loc (i : Fin M) : SiteLocal (W i) (strips M d i) :=
    (local_horizontalRect _ _ _ _).inter (local_verticalRect _ _ _ _)
  have up (i : Fin M) : IsUpperSet (strips M d i) :=
    (upper_horizontalRect _ _ _ _).inter (upper_verticalRect _ _ _ _)
  refine ⟨MeasurableSet.iInter (fun i => (loc i).measurableSet (fin i)), ?_⟩
  have lower (i : Fin M) : p*p ≤ (siteLaw critical).real (strips M d i) := by
    let x := (i.val:ℤ)*d
    have V : p ≤ (siteLaw critical).real (verticalRect x 0 d (M*d)) := by
      have sub : orientConfig true false ⁻¹' horizontalRect 0 x (M*d) d ⊆
          verticalRect x 0 d (M*d) := by
        rintro ω ⟨l,r,hl,hr,q⟩
        exact ⟨orientSite true false l,orientSite true false r,hl,hr,
          q.orient_of_mapsTo true false (fun _ h => ⟨h.1,h.2.2,h.2.1⟩)⟩
      have meas := (local_horizontalRect 0 x (M*d) d).measurableSet (axisRectangle_finite _ _ _ _)
      exact ((H d hd 0 x).trans
        ((measurePreserving_orientConfig true false critical).measureReal_preimage
          meas.nullMeasurableSet).symm.le).trans (measureReal_mono sub)
    exact (mul_le_mul (H d hd 0 x) V hp.le measureReal_nonneg).trans
      (critical_harris (axisRectangle_finite _ _ _ _) (axisRectangle_finite _ _ _ _)
        (upper_horizontalRect _ _ _ _) (upper_verticalRect _ _ _ _)
        (local_horizontalRect _ _ _ _) (local_verticalRect _ _ _ _))
  have L := critical_harris_iInter (finite_iUnion fin)
    (fun i => (loc i).mono (subset_iUnion W i)) up
  simpa [grid] using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun _ _ => mul_nonneg hp.le hp.le) (fun i _ => lower i)).trans L


private theorem mesh_inside {x y : ℤ} {M d : ℕ} (hd : 0 < d)
    (hx : 0 ≤ x) (hy : y ≤ (M:ℤ)*d) (gap : x + 2*d ≤ y) :
    ∃ i : Fin M, x ≤ (i.val:ℤ)*d ∧ (i.val:ℤ)*d + d ≤ y := by
  let j := x.toNat / d + 1
  have above : x.toNat < j*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have below : j*d ≤ x.toNat + d := by
    unfold j
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have bound : j*d < M*d := by
    have H : y ≤ ((M*d:ℕ):ℤ) := by simpa using hy
    omega
  have hj : j < M := lt_of_mul_lt_mul_right bound (Nat.zero_le _)
  refine ⟨⟨j,hj⟩,?_⟩
  change x ≤ (j:ℤ)*d ∧ (j:ℤ)*d + d ≤ y
  rw [← Nat.cast_mul]
  omega

private theorem grid_excludes {M d n : ℕ} {r : ℤ} (hd : 0 < d)
    (size : 20*n ≤ M*d) (step : 4*(d:ℤ) ≤ r) :
    Disjoint (largeWalk (strictBox 0 0 n (20*n)) r) (flipColors ⁻¹' grid M d) := by
  apply Set.disjoint_left.mpr
  rintro ω ⟨a,b,w,disp⟩ hgrid
  have lines := mem_iInter.mp (show flipColors ω ∈ ⋂ i, strips M d i from hgrid)
  let A := openSites ω ∩ strictBox 0 0 n (20*n)
  have inside {z : Site} (hz : z ∈ A) :
      z.1 ∈ Icc 0 (0+((M*d:ℕ):ℤ)) ∧ z.2 ∈ Icc 0 (0+((M*d:ℕ):ℤ)) := by
    obtain ⟨_,x₀,x₁,y₀,y₁⟩ := hz
    simp only [mem_Icc]
    omega
  have hbad {z : Site} (ho : z ∈ openSites ω) (hc : z ∈ openSites (flipColors ω)) : False := by
    change ω z = true at ho
    change (!ω z) = true at hc
    simp [ho] at hc
  have boundX {u v : Site} (P : Walk A u v) (gap : u.1 + 2*d ≤ v.1) : False := by
    obtain ⟨i,lo,hi⟩ := mesh_inside (M := M) hd (inside P.1).1.1
      (by simpa using (inside P.target_mem).1.2) gap
    obtain ⟨l,s,hl,hs,Q⟩ := P.cross_coord_strip Prod.fst
      (fun {_ _} h => adjacent_first_le_add_one h) (le_add_of_nonneg_right (by positivity)) lo hi
    obtain ⟨u',v',hu,hv,R⟩ := (lines i).2
    obtain ⟨z,U,V⟩ := perpendicular_walks_meet hd
      (fun _ hz => ⟨hz.2,(inside hz.1).2⟩) inter_subset_right hl hs hu hv Q R
    exact hbad U.target_mem.1.1 V.target_mem.1
  have boundY {u v : Site} (P : Walk A u v) (gap : u.2 + 2*d ≤ v.2) : False := by
    obtain ⟨i,lo,hi⟩ := mesh_inside (M := M) hd (inside P.1).2.1
      (by simpa using (inside P.target_mem).2.2) gap
    obtain ⟨l,s,hl,hs,Q⟩ := P.cross_coord_strip Prod.snd
      (fun {_ _} h => adjacent_second_le_add_one h) (le_add_of_nonneg_right (by positivity)) lo hi
    obtain ⟨u',v',hu,hv,R⟩ := (lines i).1
    obtain ⟨z,U,V⟩ := perpendicular_walks_meet (show 0 < M*d by
        have := i.isLt; exact Nat.mul_pos (by omega) hd)
      inter_subset_right (fun _ hz => ⟨(inside hz.1).1,hz.2⟩) hu hv hl hs R Q
    exact hbad V.target_mem.1.1 U.target_mem.1
  rcases disp with dx|dy
  · rw [abs_eq_max_neg] at dx
    have := mt (boundX w) id
    exact boundX (walk_reverse w) (by omega)
  · rw [abs_eq_max_neg] at dy
    have := mt (boundY w) id
    exact boundY (walk_reverse w) (by omega)


private theorem mesh_scale {n C : ℕ} {r : ℤ}
    (hn : 32 * (4*(C+1)) ≤ n) (hr : (n:ℤ) ≤ C*r) :
    ∃ d : ℕ, 32 ≤ d ∧ 20*n ≤ (160*(C+1))*d ∧ 4*(d:ℤ) ≤ r := by
  let L := 4 * (C+1)
  let d := n / L
  have hL : 0 < L := by unfold L; omega
  have hd : 32 ≤ d := (Nat.le_div_iff_mul_le hL).mpr hn
  have low : d*L ≤ n := Nat.div_mul_le_self n L
  have high : n < (d+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
  have hn' : 0 < n := lt_of_lt_of_le (Nat.mul_pos (by decide : 0 < 32) hL) hn
  have cp : 0 < (C:ℤ) := by
    by_contra! h
    have e : (C:ℤ) = 0 := by omega
    rw [e, zero_mul] at hr
    omega
  refine ⟨d,hd,?_,?_⟩
  · have H := high.le.trans (Nat.mul_le_mul_right L (by omega : d+1 ≤ 2*d))
    convert Nat.mul_le_mul_left 20 H using 1
    unfold L
    ring
  · apply le_of_mul_le_mul_left _ cp
    refine le_trans ?_ hr
    have : C * (4*d) ≤ n := le_trans (le_of_eq (by ring : C * (4*d) = d*(4*C)))
      ((Nat.mul_le_mul_left _ (by unfold L; omega : 4*C ≤ L)).trans low)
    exact_mod_cast this

/-- Uniformly below one, including at the critical parameter. -/
theorem largeWalk_bound (C : ℕ) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ N : ℕ, ∀ p : Set.Icc (0:ℝ) 1, p ≤ critical →
      ∀ n : ℕ, N ≤ n → ∀ r : ℤ, (n : ℤ) ≤ C*r →
        (siteLaw p).real (largeWalk (strictBox 0 0 n (20*n)) r) ≤ q := by
  let M := 160*(C+1)
  obtain ⟨c,hc,G⟩ := grid_bound (M := M) (by unfold M; omega)
  refine ⟨1-c,sub_nonneg.mpr (((G 32 le_rfl).2).trans measureReal_le_one),
    sub_lt_self _ hc, 32 * (4*(C+1)), ?_⟩
  intro p hp n hn r hr
  obtain ⟨d,hd,size,step⟩ := mesh_scale hn hr
  obtain ⟨hm,hprob⟩ := G d hd
  have fin : (strictBox 0 0 n (20*n)).Finite := by
    apply (axisRectangle_finite 0 0 n (20*n)).subset
    exact fun _ h => ⟨⟨h.1.le,h.2.1.le⟩,h.2.2.1.le,h.2.2.2.le⟩
  refine (siteLaw_real_mono_of_increasing hp ((largeWalk_reads _ _).measurableSet fin)
    (largeWalk_increasing _ _)).trans ?_
  have rev : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors, criticalLaw_map_flip⟩
  have B := measureReal_union (μ := siteLaw critical) (grid_excludes (by omega : 0 < d) size step)
    (rev.measurable hm)
  rw [rev.measureReal_preimage hm.nullMeasurableSet] at B
  exact le_sub_iff_add_le.mpr ((add_le_add_right hprob _).trans
    (B.symm.le.trans measureReal_le_one))

#print axioms largeWalk_bound
end
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Projection
