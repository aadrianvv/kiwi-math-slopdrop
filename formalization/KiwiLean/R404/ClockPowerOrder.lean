import KiwiLean.R404.Dec24CanonicalPhysicalDisk

/-! A positive lower bound and finite upper bound on the normalized
four-arm probability suffice when bias is measured directly in lattice
units. The original sharp asymptotic implies these bounds. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Clock
open Set Filter MeasureTheory KiwiLean.R398.Arm
open scoped Topology

/-- The normalized probability has lower limit at least `d` and finite upper limit. -/
structure PowerOrder (f : ℝ → ℝ) (d : ℝ) : Prop where
  lower : ∀ b : ℝ, b < d → ∀ᶠ R : ℝ in atTop, b < f R * R^(5/4:ℝ)
  upper : ∃ U : ℝ, 0 < U ∧ ∀ᶠ R : ℝ in atTop, f R * R^(5/4:ℝ) < U

variable {f g h : ℝ → ℝ} {d b : ℝ}

theorem Sharp.powerOrder (H : Sharp f d) : PowerOrder f d :=
  ⟨fun _ a => H.eventually_const_lt a, |d|+1, by positivity,
   H.eventually_lt_const (by linarith only [le_abs_self d])⟩

/-- Eventual, non-strict bounds already give the required estimates. -/
theorem powerOrder_of_bounds {u : ℝ}
    (bounds : ∀ᶠ R : ℝ in atTop, d ≤ f R * R^(5/4:ℝ) ∧ f R * R^(5/4:ℝ) ≤ u) :
    PowerOrder f d :=
  ⟨fun _ a => bounds.mono fun _ hr => a.trans_le hr.1,
    |u|+1,by positivity,bounds.mono fun _ hr =>
      hr.2.trans_lt (by linarith only [le_abs_self u])⟩

theorem PowerOrder.dilate (H : PowerOrder f d) (bp : 0 < b) :
    PowerOrder (fun R => f (b*R)) (d/b^(5/4:ℝ)) := by
  have scale : Tendsto (fun R : ℝ => b*R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id
  have pos := Real.rpow_pos_of_pos bp (5/4:ℝ)
  obtain ⟨U,up,high⟩ := H.upper
  refine ⟨?_,U/b^(5/4:ℝ),by positivity,?_⟩
  · intro a ha
    filter_upwards [scale.eventually (H.lower _ ((lt_div_iff₀ pos).mp ha)),
      eventually_gt_atTop (0:ℝ)] with R bound rp
    change a*b^(5/4:ℝ) < f (b*R)*(b*R)^(5/4:ℝ) at bound
    rw [Real.mul_rpow bp.le rp.le,mul_comm (b^_),←mul_assoc] at bound
    exact (mul_lt_mul_iff_left₀ pos).mp bound
  filter_upwards [scale.eventually high,eventually_gt_atTop (0:ℝ)] with R bound rp
  change f (b*R)*(b*R)^(5/4:ℝ) < U at bound
  rw [Real.mul_rpow bp.le rp.le,mul_comm (b^_),←mul_assoc] at bound
  exact (lt_div_iff₀ pos).mpr bound

theorem PowerOrder.shift (H : PowerOrder f d) (a : ℝ) :
    PowerOrder (fun R => f (R+a)) d := by
  have shift : Tendsto (fun R : ℝ => R+a) atTop atTop :=
    tendsto_atTop_add_const_right atTop a tendsto_id
  have err : Tendsto (fun R : ℝ => a*(R+a)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (tendsto_inv_atTop_zero.comp shift).const_mul a
  have ratio : Tendsto (fun R : ℝ => R/(R+a)) atTop (𝓝 1) := by
    have e : Tendsto (fun R : ℝ => 1-a*(R+a)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub err
    refine e.congr' ?_
    filter_upwards [shift.eventually (eventually_gt_atTop (0:ℝ))] with R pos
    change 0 < R+a at pos
    field_simp
    ring
  let w (R : ℝ) := (R/(R+a))^(5/4:ℝ)
  have lim (c : ℝ) : Tendsto (fun R => c*w R) atTop (𝓝 c) := by
    simpa only [w,Real.one_rpow,mul_one] using
      (ratio.rpow_const (p := (5/4:ℝ)) (Or.inl one_ne_zero)).const_mul c
  have law : ∀ᶠ R : ℝ in atTop, 0 < w R ∧
      f (R+a)*R^(5/4:ℝ) = f (R+a)*(R+a)^(5/4:ℝ)*w R := by
    filter_upwards [eventually_gt_atTop (0:ℝ),shift.eventually (eventually_gt_atTop (0:ℝ))]
      with R rp pos
    change 0 < R+a at pos
    unfold w
    refine ⟨by positivity,?_⟩
    rw [Real.div_rpow rp.le pos.le]
    have h := Real.rpow_pos_of_pos pos (5/4:ℝ)
    field_simp
  obtain ⟨U,up,high⟩ := H.upper
  refine ⟨?_,U+1,by positivity,?_⟩
  · intro b bd
    obtain ⟨c,bc,cd⟩ := exists_between bd
    filter_upwards [law,shift.eventually (H.lower c cd),(lim c).eventually_const_lt bc]
      with R facts bound below
    rw [facts.2]
    exact below.trans (mul_lt_mul_of_pos_right bound facts.1)
  filter_upwards [law,shift.eventually high,(lim U).eventually_lt_const (lt_add_one _)]
    with R facts bound above
  rw [facts.2]
  exact (mul_lt_mul_of_pos_right bound facts.1).trans above

theorem PowerOrder.sandwich (F : PowerOrder f d) (G : PowerOrder g d)
    (low : ∀ᶠ R in atTop, f R ≤ h R) (high : ∀ᶠ R in atTop, h R ≤ g R) :
    PowerOrder h d := by
  obtain ⟨U,up,top⟩ := G.upper
  refine ⟨?_,U,up,?_⟩
  · intro b bd
    filter_upwards [low,F.lower b bd,eventually_ge_atTop (0:ℝ)] with R l bnd rp
    exact bnd.trans_le (mul_le_mul_of_nonneg_right l (Real.rpow_nonneg rp _))
  filter_upwards [high,top,eventually_ge_atTop (0:ℝ)] with R u bnd rp
  exact (mul_le_mul_of_nonneg_right u (Real.rpow_nonneg rp _)).trans_lt bnd

theorem center_from_physical_order {D : ℝ → Set Site} {C : ℝ} (H : DiskDomains D C)
    (_dp : 0 < d) (order : PowerOrder (fun R => annularWeight (D R)) d) :
    PowerOrder (fun R => weight (diskExit R)) d := by
  have rim := H.sandwich.and H.neighbors
  apply (order.shift (C+1)).sandwich (order.shift (-(C+1)))
  · filter_upwards [(tendsto_atTop_add_const_right atTop (C+1) tendsto_id).eventually rim]
      with R h
    simp only [id_eq] at h
    rw [annularWeight,annularArms_eq _ h.2,←weight]
    exact weight_mono (by simpa only [add_sub_cancel_right] using h.1.2)
  filter_upwards [(tendsto_atTop_add_const_right atTop (-(C+1)) tendsto_id).eventually rim]
    with R h
  simp only [id_eq] at h
  rw [annularWeight,annularArms_eq _ h.2,←weight]
  exact weight_mono (by simpa only [neg_add_cancel_right] using h.1.1)

theorem canonical_annular_order (order : PowerOrder (fun R => weight (diskExit R)) d) :
    PowerOrder (fun R => annularWeight (disk R)) d := by
  have H := disk_domains_of_boundary_circles canonical_boundary_circles
  apply (order.shift (1+2+1)).sandwich (order.shift (-(1+2+1)))
  · filter_upwards [H.sandwich,H.neighbors] with R hs hn
    rw [annularWeight,annularArms_eq _ hn,←weight]
    exact weight_mono hs.1
  filter_upwards [H.sandwich,H.neighbors] with R hs hn
  rw [annularWeight,annularArms_eq _ hn,←weight,← sub_eq_add_neg]
  exact weight_mono hs.2

#print axioms center_from_physical_order
#print axioms canonical_annular_order
end KiwiLean.R404.Triangular.Clock
