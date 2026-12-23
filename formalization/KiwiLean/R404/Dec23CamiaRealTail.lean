import KiwiLean.R404.Dec23CamiaRealSoft
import KiwiLean.R404.Dec23FinitePhysicalTail
/-! No boundary atom at the target size is assumed. The pointwise continuous test at n and the same test at n/(1+1/h) bracket the *actual* finite-cluster tail. Existence of the normalized critical tail therefore uses no local Fourier/characteristic-function or arm-separation theorem. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

private theorem finite_threshold {n:ℕ} (np:0<n)(ω:Config):
    (n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤ ↔ n≤(clusterVolume ω).toNat:=by
  by_cases top:clusterVolume ω=⊤
  · simp [top,Nat.not_le.mpr np]
  · have eq:(((clusterVolume ω).toNat:ℕ):ℕ∞)=clusterVolume ω:=ENat.natCast_toNat top
    rw [and_iff_left top,←eq,ENat.toNat_natCast]
    exact_mod_cast Iff.rfl

theorem true_tail_bracket {h n:ℕ}(hp:0<h)(np:0<n):
    realSoftTail h (n:ℝ)≤(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n ∧
    (n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n≤(tailStretch h)^(5/91:ℝ)*realSoftTail h ((n:ℝ)/tailStretch h):=by
  let a:=tailStretch h
  let E:Set Config:={ω|(n:ℕ∞)≤clusterVolume ω ∧ clusterVolume ω≠⊤}
  let f:=fun ω=>tailProbe h (realSizeCard n ω)
  let g:=fun ω=>tailProbe h (realSizeCard ((n:ℝ)/a) ω)
  let χ:=E.indicator (fun _=>(1:ℝ))
  have hh:0<(h:ℝ):=Nat.cast_pos.mpr hp
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr np
  have ap:0<a:=zero_lt_one.trans_le (one_le_tailStretch _)
  have mE:MeasurableSet E:=measurable_clusterVolume (Set.to_countable {x:ℕ∞|(n:ℕ∞)≤x ∧ x≠⊤}).measurableSet
  have ff:Integrable f (siteLaw critical):=realSoft_integrable _ _ (realSizeCard_measurable _)
  have gg:Integrable g (siteLaw critical):=realSoft_integrable _ _ (realSizeCard_measurable _)
  have ee:Integrable χ (siteLaw critical):=(integrable_const 1).indicator mE
  have bound (ω:Config):f ω≤χ ω ∧ χ ω≤g ω:=by
    by_cases yes:ω∈E
    · have k:(n:ℝ)≤((clusterVolume ω).toNat:ℝ):=by exact_mod_cast (finite_threshold np ω).mp yes
      have frac:a≤realSizeCard ((n:ℝ)/a) ω:=by
        unfold realSizeCard
        rw [le_div_iff₀ (div_pos nn ap)]
        calc a * ((n:ℝ)/a) = (n:ℝ) := by field_simp [ap.ne']
             _ ≤ _ := k
      have v:1≤(h:ℝ)*(realSizeCard ((n:ℝ)/a) ω-1):=by
        have pay: (h:ℝ)*(a-1)=1:=by dsimp only [a,tailStretch];field_simp [hh.ne'];ring
        calc 1=(h:ℝ)*(a-1):=pay.symm
             _≤_:=mul_le_mul_of_nonneg_left (sub_le_sub_right frac 1) hh.le
      change f ω≤E.indicator (fun _=>(1:ℝ)) ω ∧ E.indicator (fun _=>(1:ℝ)) ω≤g ω
      rw [Set.indicator_of_mem yes]
      exact ⟨(tailProbe_bounds h _).2,(tailProbe_one v).ge⟩
    · have k:((clusterVolume ω).toNat:ℝ)≤n:=by exact_mod_cast (lt_of_not_ge (mt (finite_threshold np ω).mpr yes)).le
      change tailProbe h (realSizeCard n ω)≤E.indicator (fun _=>(1:ℝ)) ω ∧ E.indicator (fun _=>(1:ℝ)) ω≤g ω
      have sm : realSizeCard (n:ℝ) ω ≤ 1 := (div_le_one nn).mpr k
      rw [Set.indicator_of_notMem yes,tailProbe_zero h sm]
      exact ⟨le_rfl,(tailProbe_bounds h _).1⟩
  have lo:=integral_mono ff ee (fun ω=>(bound ω).1)
  have hi:=integral_mono ee gg (fun ω=>(bound ω).2)
  have id:(∫ω,χ ω ∂siteLaw critical)=finiteClusterVolumeTail critical n:=integral_indicator_one mE
  rw [id] at lo hi
  refine ⟨mul_le_mul_of_nonneg_left lo (Real.rpow_nonneg nn.le _),?_⟩
  change (n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n≤a^(5/91:ℝ)*(((n:ℝ)/a)^(5/91:ℝ)*∫ω,g ω ∂siteLaw critical)
  rw [Real.div_rpow nn.le ap.le]
  have eq:a^(5/91:ℝ)*(((n:ℝ)^(5/91:ℝ)/a^(5/91:ℝ))*∫ω,g ω ∂siteLaw critical)=(n:ℝ)^(5/91:ℝ)*∫ω,g ω ∂siteLaw critical:=by
    field_simp [(Real.rpow_pos_of_pos ap (5/91:ℝ)).ne']
  rw [eq]
  exact mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg nn.le _)

theorem critical_tail_from_ordinary_multipoints {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (raw:CamiaWholePlaneMultipoints):
    ∃cV:ℝ,Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV):=by
  apply multiplicative_tail_squeeze (by norm_num:(0:ℝ)≤5/91) _ realSoftTail
  · exact fun h _=>real_soft_camia_limit hc disk raw h
  · intro h hp
    exact (eventually_gt_atTop (0:ℕ)).mono fun n np=>true_tail_bracket hp np

#print axioms true_tail_bracket
#print axioms critical_tail_from_ordinary_multipoints
end KiwiLean.R404.Triangular.RecordCross
end
