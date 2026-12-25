import KiwiLean.R404.RingRoughCompactSharp

/-! The two separate positive path tests in the interior can be taken
at different port and core widths. This permits strict inclusions in
opposite directions in a comparison of the two prices. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open GPSPlane.Cutoff.Moment RimRead
open scoped Topology

def squarePrice (Q : Quad) (ρ δ η N : ℝ) (b : Bool) : ℝ :=
  Bridge.probe (Rim.rings (ρ*N) ⌊η*N⌋₊ {0}) (square ⌊δ*N⌋₊ b ⁻¹' Q.event) *
    (radius Q.sites/N)^(5/4:ℝ)

def deepPrice {V : Set Site} (D : Pointed V) (z : Triple) (p q ρ δ η N : ℝ) (b : Bool) : ℝ :=
  Bridge.probe (Rim.rings (ρ*N) ⌊η*N⌋₊ {0})
    {ω | across ((openSites (square ⌊δ*N⌋₊ b ω) ∩ V) ∩ {x | ‖D.relative (center x)‖ < 1-p})
      (D.arcTube 0 (z 0) q) (D.arcTube (z 1) (z 2) q)} *
    (radius V/N)^(5/4:ℝ)

theorem price_difference (Q : Quad) (ρ δ η N : ℝ) :
    ringExperiment ρ δ η N Q = squarePrice Q ρ δ η N true - squarePrice Q ρ δ η N false := by
  let G := Rim.rings (ρ*N) ⌊η*N⌋₊ {0}
  let r := ⌊δ*N⌋₊
  let A := square r true ⁻¹' Q.event
  let B := square r false ⁻¹' Q.event
  have read : ReadsColors Q.sites B := by
    intro ω ν eq
    apply Q.local_event
    intro x hx
    by_cases hit : x ∈ boxAround 0 r
    · simp [square,hit]
    simp only [square,ite_eq_right hit,eq hx]
  have sub : B ⊆ A := by
    rintro ω ⟨x,hx,y,hy,path⟩
    refine ⟨x,hx,y,hy,path.mono (inter_subset_inter ?_ Subset.rfl)⟩
    intro z hz
    by_cases hit : z ∈ boxAround 0 r
    · simp [openSites,square,hit]
    simpa [openSites,square,hit] using hz
  have sum : Bridge.mass ((G ∩ A) ∩ B) + Bridge.mass ((G ∩ A) \ B) = Bridge.mass (G ∩ A) :=
    measureReal_inter_add_sdiff (read.measurableSet Q.domain.1)
  have rest : (G ∩ A) \ B = G ∩ switched r Q := by
    ext ω
    exact and_assoc
  rw [inter_assoc,inter_eq_self_of_subset_right sub,rest] at sum
  unfold ringExperiment squarePrice Bridge.probe
  rw [← sub_mul,← sub_div,← eq_sub_of_add_eq' sum]

theorem deep_price_error {V : Set Site} (dom : Domain V) (D : Pointed V)
    {z : Triple} {N d w ε : ℝ} (ep : 0 < ε)
    (price : (siteLaw critical).real {ω | ¬ D.interiorRead z d w ω} < ε)
    (np : 20000 ≤ N) (size : N ≤ radius V) (bound : radius V ≤ 2*N) {ρ δ : ℝ}
    (rs : ρ ≤ 1/10000) (δp : 0 ≤ δ) (δs : δ ≤ 1/10000) (η : ℝ)
    {p q : ℝ} (hp : p ≤ d) (hq : q ∈ Icc w (2*w)) (b : Bool) :
    |squarePrice (D.quad dom z) ρ δ η N b - deepPrice D z p q ρ δ η N b| < ε*2^(5/4:ℝ) := by
  have pos : 0 < N := by linarith only [np]
  have fac : 0 < (radius V/N)^(5/4:ℝ) := Real.rpow_pos_of_pos (div_pos D.pos pos) _
  have cap : (radius V/N)^(5/4:ℝ) ≤ (2:ℝ)^(5/4:ℝ) := Real.rpow_le_rpow
    (div_pos D.pos pos).le ((div_le_iff₀ pos).mpr bound) (by norm_num)
  unfold squarePrice deepPrice
  change |(_ : ℝ) * (radius V/N)^(5/4:ℝ) - (_ : ℝ) * (radius V/N)^(5/4:ℝ)| < _
  rw [← sub_mul,abs_mul,abs_of_pos fac]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ fac) (mul_le_mul_of_nonneg_left cap ep.le)
  refine D.interior_probe_error dom ep price (finite_euclideanDisk (ρ*N+2))
    (Pointed.origin_ring_reads _ _) ?_ ?_
  · intro x hx
    have low : euclideanRadius x < ρ*N+2 := hx
    exact Or.inl (D.physical_center_deep (by
      linarith only [low,np,size,mul_le_mul_of_nonneg_right rs pos.le])).2
  intro ω read
  let S := {x | ‖D.relative (center x)‖ < 1-p}
  have core : D.deepSites d ⊆ S ∪ Vᶜ := by
    intro x hx
    by_cases vx : x ∈ V
    · exact Or.inl (((D.deepSites_iff vx d).mp hx).trans_le (sub_le_sub_left hp 1))
    exact Or.inr vx
  have mono (a c : ℝ) : Monotone (D.arcTube a c) := by
    rintro u v uv x ⟨t,ht,near⟩
    exact ⟨t,ht,near.trans uv⟩
  let W := openSites (square ⌊δ*N⌋₊ b ω)
  have same : (W ∩ V) ∩ (S ∪ Vᶜ) = (W ∩ V) ∩ S := by
    ext x
    by_cases vx : x ∈ V <;> simp [vx]
  change across (W ∩ V) (D.quad dom z).source (D.quad dom z).target ↔
    across ((W ∩ V) ∩ S) _ _
  rw [(D.quad_banks dom z).1,(D.quad_banks dom z).2,← same]
  refine read _ ?_ _ _ _ core (mono _ _ hq.1) (mono _ _ hq.2) (mono _ _ hq.1) (mono _ _ hq.2)
  intro x _ t low
  have miss : x ∉ boxAround 0 ⌊δ*N⌋₊ :=
    fun hit => low.not_gt ((D.physical_square_deep pos size δp δs hit).2 t)
  simp only [W,openSites,square,mem_ofPred_eq,ite_eq_right miss]

#print axioms price_difference
#print axioms deep_price_error
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
