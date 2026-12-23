import KiwiLean.R404.Dec23PhysicalMassBands
import KiwiLean.R404.Dec23DyadicVolumeEvent

/-! Continuum ensembles need only be read at continuity levels for **area**
as well as for spatial apertures. At criticality the cost of shrinking either
true volume threshold is controlled uniformly, even after intersecting an
arbitrary spatial detector. A missing atomlessness theorem is not assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

def innerMassBand (u v:ℕ):Set Config:={ω|(u:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω<(v:ℕ∞)}

theorem exact_trimmed_band_subset (n u v:ℕ) (nu:n≤u) (_uv:u≤v) (vn:v≤2*n) (E:Set Config):
    innerMassBand u v∩E⊆dyadicFiniteVolumeBand n∩E ∧
    dyadicFiniteVolumeBand n∩E ⊆ innerMassBand u v∩E∪(volumeCardinalInterval n (u-n) ∪ volumeCardinalInterval v (2*n-v)):=by
  constructor
  · intro ω hw
    exact ⟨⟨(show (n:ℕ∞)≤u by exact_mod_cast nu).trans hw.1.1,hw.1.2.trans_le (by exact_mod_cast vn)⟩,hw.2⟩
  · rintro ω ⟨pair,mem⟩
    by_cases low:(u:ℕ∞)≤clusterVolume ω
    · by_cases hi:clusterVolume ω<(v:ℕ∞)
      · exact Or.inl ⟨⟨low,hi⟩,mem⟩
      · right;right
        exact ⟨le_of_not_gt hi,by simpa only [show v+(2*n-v)=2*n by omega] using pair.2⟩
    · right;left
      exact ⟨pair.1,by simpa only [show n+(u-n)=u by omega] using lt_of_not_ge low⟩

theorem critical_clipped_mass_band_boundary {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)):
    ∃ B:ℝ,0≤B ∧ ∀ᶠ n:ℕ in atTop,∀ u v:ℕ,n≤u→u≤v→v≤2*n→∀E:Set Config,
      (n:ℝ)^(5/91:ℝ)*|(siteLaw critical).real (dyadicFiniteVolumeBand n∩E)-
        (siteLaw critical).real (innerMassBand u v∩E)|≤B*(((u-n)+(2*n-v):ℕ):ℝ)/(n:ℝ):=by
  obtain ⟨B,hB,prices⟩:=critical_mass_band_boundary_uniform hc disk
  refine ⟨B,hB,?_⟩
  filter_upwards [prices] with n P u v nu uv vn E
  obtain ⟨incl,split⟩:=exact_trimmed_band_subset n u v nu uv vn E
  let L:=volumeCardinalInterval n (u-n)
  let H:=volumeCardinalInterval v (2*n-v)
  let A:=innerMassBand u v∩E
  let D:=dyadicFiniteVolumeBand n∩E
  let Pr:= (siteLaw critical).real
  have pos:0≤Pr D-Pr A:=sub_nonneg.mpr (measureReal_mono incl (measure_ne_top _ _))
  have cap:Pr D≤Pr A+(Pr L+Pr H):=(measureReal_mono split (measure_ne_top _ _)).trans
    ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  change (n:ℝ)^(5/91:ℝ)*|Pr D-Pr A|≤_
  rw [abs_of_nonneg pos]
  calc _ ≤ (n:ℝ)^(5/91:ℝ)*(Pr L+Pr H):=mul_le_mul_of_nonneg_left (by linarith only [cap]) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
       _ = (n:ℝ)^(5/91:ℝ)*Pr L + (n:ℝ)^(5/91:ℝ)*Pr H:=mul_add .. 
       _ ≤ B*(((u-n:ℕ):ℝ)/(n:ℝ))+B*(((2*n-v:ℕ):ℝ)/(n:ℝ)):=add_le_add (P n le_rfl (u-n)) (P v (nu.trans uv) (2*n-v))
       _ = _:=by push_cast;ring

#print axioms exact_trimmed_band_subset
#print axioms critical_clipped_mass_band_boundary
end KiwiLean.R404.Triangular.RecordCross
end
