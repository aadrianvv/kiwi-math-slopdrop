import KiwiLean.R404.Dec24ShapeFisherMarkedEnvelope
import KiwiLean.R404.Dec24ShapeEnergyInversion
import KiwiLean.R404.Dec24ShapeTestWeight

/-! K1613: at an arbitrary terminal shell 4s≤R all integer forward
differences of the true marked exact-volume atom obey the Fisher power.
Constants depend on the sup norm and the fixed spatial support box only.
No bound on a marked derivative or conditional tightness is postulated. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators
open RectangleCrossing

theorem actual_marked_differences {m : ℕ} (mp : 0<m) {t₀ : ℕ} (ht₀ : 20 ≤ t₀)
    {K k cShield c₀ c₁ c₂ c₃ ε : ℝ}
    (hK : 0 ≤ K) (hk : 0 < k) (hShield : 0 < cShield) (hε : 0 < ε)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (hFace : SimpleOuterFaceBoundary) :
    ∃ E≥0, ∃ γ>0, ∀ {s:ℕ},0<s → CrosscutTwoSides s →
      ∀ p : Set.Icc (0:ℝ) 1, ε≤(p:ℝ) → ε≤1-(p:ℝ) →
      FisherPublishedInputs s t₀ p K k cShield c₀ c₁ c₂ c₃ →
      ∀ {R T A:ℝ},1≤R→((4*s:ℕ):ℝ)≤R→1≤T→0≤A→
      (∀ L:ℕ,0<L → (L:ℝ)≤T*R/2 →
        (siteLaw p).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤A*(L:ℝ)^(-armExponent)) →
      ∀ (φ:Fin m→(ℝ×ℝ)→ᵇℝ≥0), (∀i z,z∉shapeSiteBox R T→φ i (RecordCross.areaPoint R z)=0) →
      ∀ j n:ℕ,
        let Q := ‖shapeSpatialProduct φ‖^2*((latticeVolumeMomentConstant A*T^volumeExponent)^(m*2)*((m*2).factorial:ℝ))
        let r := ((4*s:ℕ):ℝ)
        |diff j (markedRadiusAtom φ p R (4*s)) n| ≤
          (fourierConstant volumeExponent γ j *(Real.sqrt Q*E))*r^(-(armExponent+volumeExponent*(1+j))) := by
  obtain ⟨E,E0,γ,gp,env⟩:= exists_actual_terminal_marked_envelope m ht₀ hK hk hShield hε hc₀ hc₀₁ h₁ h₂ h₃ hFace
  refine ⟨E,E0,γ,gp,?_⟩
  intro s sp sides p hp hp' F R T A R1 sr t1 a0 arm φ supp j n Q r
  have rp : 0<r := by change (0:ℝ)<((4*s:ℕ):ℝ); exact_mod_cast (show 0<4*s by omega)
  have Rp : 0<R:=zero_lt_one.trans_le R1
  let L:=shapeTupleBox m R T
  let w:=shapeWeight φ R
  let wc (x : Fin m→Site) := (w x:ℂ)
  have Qp : 0≤Q := by
    have cp := latticeVolumeMomentConstant_pos A
    have tp:=zero_lt_one.trans_le t1
    dsimp only [Q]; positivity
  have energy := marked_energy_sq_budget (r:=r) mp R1 t1 (norm_nonneg (shapeSpatialProduct φ)) p a0 arm wc
    (fun x _ => shapeWeight_bound φ Rp x)
  rw [markedRadiusAtom_eq_polynomial φ p Rp supp]
  exact marked_diff_from_terminal p rp sr Qp E0 gp L w energy (env sp sides p hp hp' F L wc) j n

#print axioms actual_marked_differences
end KiwiLean.R404.Triangular
end
