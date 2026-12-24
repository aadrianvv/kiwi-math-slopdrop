import KiwiLean.R404.Dec23PaperToFourBox
import KiwiLean.R404.Dec23GoodRecordsFromDisk

/-! At the full near-critical spatial exponent 3/4, one common choice of
constants works across the whole compact parameter window, all physical
reservoir counts and all sufficiently large integer radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set MeasureTheory Filter Real KiwiLean.R398.Arm RectPivotal
open scoped ENNReal Classical Topology BigOperators

def UniformGoodRecords (Λ:ℝ) : Prop :=
  ∃ c t B:ℝ,0<c ∧ 0<t ∧ t≤1 ∧ 0<B ∧
  ∀ᶠ l:ℕ in atTop, ∀ k:ℕ,∀ hk:0<k, ∀p:Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)|≤Λ*(l:ℝ)^(-(3/4:ℝ)) → ∀ hpos:0<l,
    let hConf := shieldConfinement_of_rectangle_intersection (k:=k) recordRectangleCrossingsIntersect hpos
    let R := canonicalShieldPartition p hk hpos hConf
    ∃ I : Finset (CanonicalShieldCode hk hpos hConf),
      c*t^k*(l:ℝ)^(-armExponent) ≤ ∑ i∈I,(siteLaw p).real (R.record i) ∧
      ∀ i∈I, siteLaw p (R.record i)≠0 ∧ R.recordMomentScore ((l:ℝ)^volumeExponent) i≤B*k

theorem good_records_of_full_joint_geometry {Λ a q b K:ℝ} (G:JointFisherGeometry Λ 3 a q b K) :
    UniformGoodRecords Λ := by
  let J:=max 100 ⌈44/a⌉₊
  let v:=q^(2*J+1)
  let u:=v^4
  have Jbig:100≤J:=le_max_left _ _
  have Ja:44≤(J:ℝ)*a:=(div_le_iff₀ G.mesh).mp ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 100 ⌈44/a⌉₊)))
  have vp:0<v:=pow_pos G.strip_pos _
  have v1:v≤1:=pow_le_one₀ G.strip_pos.le G.strip_le_one
  have up:0<u:=pow_pos vp _
  have u1:u≤1:=pow_le_one₀ vp.le v1
  have uv:u≤v:=by
    calc u = v*v^3 := by dsimp only [u];ring
         _ ≤v*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ vp.le v1) vp.le
         _ =v := mul_one v
  let b₀:=b*(2:ℝ)^(-armExponent)
  have bp:0<b₀:=mul_pos G.lower_pos (Real.rpow_pos_of_pos (by norm_num) _)
  let B:=reservoirMomentBudgetConstant (u^3) (b₀*u^3) K 368
  have Bp:0<B:=reservoirMomentBudgetConstant_pos (pow_pos up _) (mul_pos bp (pow_pos up _)) G.upper_pos.le 368
  refine ⟨b₀*u^3/2,(u^3)^40,2*B,by positivity,by positivity,
    pow_le_one₀ (pow_nonneg up.le _) (pow_le_one₀ up.le u1),by positivity,?_⟩
  have tall:∀ᶠ l:ℕ in atTop,2≤a*(l:ℝ):=
    ((tendsto_const_mul_atTop_of_pos G.mesh).mpr tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually G.laws,tall,eventually_ge_atTop (2000:ℕ)] with l H ht hl k hk p close hpos
  obtain ⟨red,black,arm⟩:=H p close
  let m:=⌊a*(l:ℝ)⌋₊
  have m1:1≤m:=Nat.le_floor (by linarith only [ht])
  have mh:a*(l:ℝ)/2≤(m:ℝ):=by linarith only [Nat.lt_floor_add_one (a*(l:ℝ)),ht]
  have room:22*l≤J*m:=by
    have r:=mul_le_mul_of_nonneg_right Ja (Nat.cast_nonneg l)
    have z:=mul_le_mul_of_nonneg_left mh (Nat.cast_nonneg J)
    exact_mod_cast (show 22*(l:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [r,z])
  obtain ⟨rt,op⟩:=literal_bridges_strip_lower red m1 (l:=l) (by omega) (J:=J) (by omega)
    ((by omega:8*l≤22*l).trans room)
  have ring (z:Site):u≤(siteLaw p).real (SupportedColorTest.annularOpenTest z l).event:=
    red.open_circuit m1 z (t:=l) (j:=J) (by omega) (by omega) ((by omega:2*l≤22*l).trans room)
  have lo:b₀*(l:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm 0 (2*l)):=by
    calc _ = b*((2*(l:ℝ))^(-armExponent)) := by
            rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) (Nat.cast_nonneg l)];dsimp only [b₀];ring
         _ ≤ _ := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using
            (arm 0 (2*l) (by omega) (by exact_mod_cast (show 2*l≤3*l by omega))).1
  have upper (r:ℕ) (hr:0<r) (rl:r≤l):
      (siteLaw p).real {ω|(r:ℝ≥0∞)≤clusterRadius ω}≤K*(r:ℝ)^(-armExponent):=by
    rw [←origin_fullPlaneArm_eq_radius hr]
    exact (arm 0 r hr (by exact_mod_cast (show r≤3*l by omega))).2
  let hConf:=shieldConfinement_of_rectangle_intersection (k:=k) recordRectangleCrossingsIntersect hpos
  obtain ⟨I,mass,budget⟩:=canonicalShield_good_record_mass_of_ordinary_inputs p hk hl hConf up u1 bp G.upper_pos.le
    (fun j=>ring (shieldCenter l j)) (fun i hi=>uv.trans (op i hi)) (uv.trans rt)
    (fun j _=>uv.trans (literal_closed_strip_lower black m1 hpos (J:=J) (by omega)
      ((by omega:12*l≤22*l).trans room) j)) lo upper
  exact ⟨I,by convert mass using 1; ring,
    fun i hi => ⟨(budget i hi).1,by simpa only [B,mul_assoc] using (budget i hi).2⟩⟩

theorem full_aperture_good_records_from_physical_papers {c η Λ:ℝ} (hc:0<c) (hη:0<η)
    (disk:DiskPrefactor c η) (Λ0:0≤Λ)
    {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B) (powers:Nolin.DiskPowers D B C₄ C₆ β)
    {L:Icc (0:ℝ) 1→ℕ} {u₀ a G:ℝ} (raw:Nolin.NearLength L u₀ a G) : UniformGoodRecords Λ := by
  obtain ⟨K,K1,W⟩:=four_box_windows_from_physical_two_paper_inputs disks powers raw Λ0
  obtain ⟨a,q,b,U,H⟩:=joint_geometry_from_uniform_four_boxes hc hη disk Λ0 K1 (by norm_num:(0:ℝ)<3) W
  exact good_records_of_full_joint_geometry H

#print axioms good_records_of_full_joint_geometry
#print axioms full_aperture_good_records_from_physical_papers
end KiwiLean.R404.Triangular.RecordCross
end
