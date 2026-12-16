import KiwiLean.R404.TriangularPivotalProducts

/-! # Explicit near-critical arm inputs for the Russo bound

Only the ordinary one-, three-, and four-arm probability estimates
are supplied to this interface by the near-critical theory. The
pivotal products themselves and the bit-normalization are proved. -/

namespace KiwiLean.R404.Triangular.Pivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

structure ArmPower (p : Set.Icc (0:ℝ) 1) (r K : ℝ) : Prop where
  pLow : 1/4 ≤ (p:ℝ)
  pHigh : (p:ℝ) ≤ 3/4
  scale : 1 ≤ K
  one : ∀ u : ℕ, 1≤u → (u:ℝ)≤2*r →
    (siteLaw p).real (fullPlaneArm 0 u) ≤ K*(u:ℝ)^(-armExponent)
  annOne : ∀ s t : ℕ, 2≤s → s≤t → (t:ℝ)≤2*r →
    (siteLaw p).real {ω | OpenAnnulus ω 0 s t} ≤ K*((s:ℝ)/(t:ℝ))^armExponent
  four : ∀ x : Site, ∀ k : ℕ, 1≤k → (k:ℝ)≤2*r →
    (siteLaw p).real {ω | FourBox ω x k} ≤ K*(k:ℝ)^(-(5/4:ℝ))
  three : ∀ x : Site, ∀ s t : ℕ, 2≤s → s≤t → (t:ℝ)≤2*r →
    (siteLaw p).real {ω | ThreeAnnulus ω x s t} ≤ K*((s:ℝ)/(t:ℝ))^(5/16:ℝ)

def pivotalProb (p : Set.Icc (0:ℝ) 1) (r : ℝ) (x : Site) : ℝ :=
  (siteLaw p).real {ω | armPivotal r x ω}

theorem pivotalProb_le_four_mul (p : Set.Icc (0:ℝ) 1) {r : ℝ} {x : Site} {B : ℝ}
    (hi : (p:ℝ)≤3/4) (h : pivotalProb p r x*(1-(p:ℝ))≤B) :
    pivotalProb p r x≤4*B := by
  have pos : 0≤pivotalProb p r x := measureReal_nonneg
  have hh := mul_le_mul_of_nonneg_left (show 1/4≤1-(p:ℝ) by linarith only [hi]) pos
  linarith only [hh,h]

theorem white_pivotal_factor (p : Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 0<r) (x : Site) :
    (siteLaw p).real ({ω | armPivotal r x ω} ∩ {ω | ω x=true}) = pivotalProb p r x*(p:ℝ) := by
  have off : Disjoint (euclideanRussoDisk r ∩ {x}ᶜ) ({x} : Set Site) :=
    Set.disjoint_left.mpr fun _ h hx => h.2 hx
  have one : ReadsSites ({x} : Set Site) {ω | ω x=true} := by
    intro a b h
    change (a x=true) ↔ (b x=true)
    rw [h x (Set.mem_singleton x)]
  rw [measureReal_inter_of_reads p ((finite_euclideanDisk (r+1)).subset inter_subset_left)
    (finite_singleton _) off (reads_pivot hr x) one,open_site_mass]
  rfl

theorem origin_pivotal_le_open_arm (p : Set.Icc (0:ℝ) 1) {r : ℝ} (hr : 0<r)
    (low : 1/4≤(p:ℝ)) {u : ℕ} (uR : 2*(u:ℝ)≤r) :
    pivotalProb p r 0≤4*(siteLaw p).real (fullPlaneArm 0 u) := by
  have con : {ω | armPivotal r 0 ω}∩{ω | ω 0=true} ⊆ fullPlaneArm 0 u := by
    intro ω h
    have pivot : armPivotal r 0 ω := h.1
    have bit : ω 0=true := h.2
    have eq : Function.update ω 0 true=ω := bit ▸ Function.update_eq_self _ _
    have arm := pivot.1
    rw [eq] at arm
    obtain ⟨y,hy,hrY⟩ := arm
    refine ⟨y,?_,mem_originCluster_iff_walk.mp hy⟩
    have H := euclideanRadius_le_two_latticeDist_zero y
    have low' : (u:ℝ)≤(latticeDist 0 y:ℝ) := by linarith only [uR,hrY,H]
    exact_mod_cast low'
  have tail := measureReal_mono (μ:=siteLaw p) con (measure_ne_top _ _)
  rw [white_pivotal_factor p hr 0] at tail
  have q := mul_le_mul_of_nonneg_left low (show 0≤pivotalProb p r 0 from measureReal_nonneg)
  linarith only [tail,q]

theorem small_nonzero_pivotal_le_annulus (p : Set.Icc (0:ℝ) 1) {r : ℝ} {x : Site} (hr : 0<r)
    (hx : x≠0) {s t : ℕ} (hs : 2≤s) (hst : s≤t)
    (gap : latticeDist 0 x+1<s) (outside : 2*(t:ℝ)<r) :
    pivotalProb p r x≤(siteLaw p).real {ω | OpenAnnulus ω 0 s t} := by
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro ω h
  obtain ⟨W⟩ := exists_circuitWitness hr hx h
  apply W.far_origin_annulus hs hst gap
  intro o
  have bd : (latticeDist 0 W.target:ℝ)≤t := by exact_mod_cast (show latticeDist 0 W.target≤t from o)
  linarith only [bd,W.target_radius,euclideanRadius_le_two_latticeDist_zero W.target,outside]

theorem outer_product_without_inner (p : Set.Icc (0:ℝ) 1) {r : ℝ} {x : Site} {u s t : ℕ}
    (hr : 0<r) (hx : x≠0) (hu : u+1<latticeDist 0 x)
    (hs : 2≤s) (hst : s≤t) (ho : t<latticeDist x 0) (off : u+t<latticeDist 0 x) :
    pivotalProb p r x≤(siteLaw p).real (fullPlaneArm 0 u) *
      (siteLaw p).real {ω | ThreeAnnulus ω x s t} := by
  have uv : Disjoint (boxAround 0 u) (boxAround x t∩(boxAround x (s-1))ᶜ) :=
    (box_disjoint' off).mono Subset.rfl inter_subset_left
  rw [← measureReal_inter_of_reads p (finite_boxAround 0 u)
    ((finite_boxAround x t).subset inter_subset_left) uv (reads_fullPlaneArm 0 u) (reads_threeAnnulus x s t)]
  exact measureReal_mono (fun _ h => outer_tests hr hx h hu hs hst ho) (measure_ne_top _ _)

theorem negative_power_of_div_le {x y c a : ℝ} (yp : 0<y) (cp : 0<c) (an : 0≤a)
    (h : y/c≤x) : x^(-a)≤c^a*y^(-a) := by
  have le := Real.rpow_le_rpow_of_nonpos (div_pos yp cp) h (neg_nonpos.mpr an)
  rw [Real.div_rpow yp.le cp.le,Real.rpow_neg cp.le,div_inv_eq_mul,mul_comm] at le
  exact le

theorem ratio_power_le {x y X Y c a : ℝ} (xn : 0≤x) (yn : 0≤y) (Yn : 0≤Y)
    (cn : 0≤c) (an : 0≤a) (hx : x≤c*X) (hy : Y≤y) (Yp : 0<Y) (Xn : 0≤X) :
    (x/y)^a≤c^a*X^a*Y^(-a) := by
  have hypo : x/y≤(c*X)/Y := (div_le_div_of_nonneg_left xn Yp hy).trans
    (div_le_div_of_nonneg_right hx Yn)
  have h := Real.rpow_le_rpow (div_nonneg xn yn) hypo an
  rw [Real.div_rpow (mul_nonneg cn Xn) Yn,Real.mul_rpow cn Xn] at h
  simpa only [Real.rpow_neg Yn,div_eq_mul_inv] using h

#print axioms origin_pivotal_le_open_arm
#print axioms outer_product_without_inner

end
end KiwiLean.R404.Triangular.Pivotal

