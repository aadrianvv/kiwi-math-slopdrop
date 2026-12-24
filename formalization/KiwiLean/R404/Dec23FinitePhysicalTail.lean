import KiwiLean.R404.TriangularDyadicDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
noncomputable section
open Set Filter Function Finset MeasureTheory
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
def finiteClusterVolumeTail (p : Set.Icc (0:ℝ) 1) (n : ℕ) : ℝ :=
  (siteLaw p).real {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤}

theorem hasSum_finiteClusterVolumeTail (p : Set.Icc (0:ℝ) 1) (n : ℕ) :
    HasSum (fun k : ℕ => fullVolumeMass p (n+k)) (finiteClusterVolumeTail p n) := by
  let A (k : ℕ) : Set Config := {ω | clusterVolume ω = ((n+k : ℕ):ℕ∞)}
  have hM (k : ℕ) : MeasurableSet (A k) := measurable_clusterVolume (measurableSet_singleton _)
  have hD : Pairwise (Disjoint on A) := by
    intro k l hkl
    apply Set.disjoint_left.mpr
    intro ω hk hl
    have H : ((n+k : ℕ):ℕ∞) = ((n+l : ℕ):ℕ∞) := hk.symm.trans hl
    exact hkl (Nat.add_left_cancel (by exact_mod_cast H))
  have hU : (⋃ k, A k) = {ω | (n : ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤} := by
    ext ω
    constructor
    · intro hw
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
      change clusterVolume ω = ((n+k : ℕ):ℕ∞) at hk
      rw [Set.mem_ofPred,hk]
      exact ⟨by exact_mod_cast Nat.le_add_right n k, ENat.natCast_ne_top _⟩
    · intro hw
      have hl := ENat.toNat_le_toNat hw.1 hw.2
      have hN : n ≤ (clusterVolume ω).toNat := by simpa only [ENat.toNat_natCast] using hl
      refine Set.mem_iUnion.mpr ⟨(clusterVolume ω).toNat-n,?_⟩
      change clusterVolume ω = ((n+((clusterVolume ω).toNat-n) : ℕ):ℕ∞)
      rw [Nat.add_comm n,Nat.sub_add_cancel hN,ENat.natCast_toNat hw.2]
  let μ := siteLaw p
  have E : μ (⋃ k, A k) = ∑' k, μ (A k) := measure_iUnion hD hM
  have hFin : (∑' k, μ (A k)) ≠ ⊤ := E ▸ measure_ne_top μ _
  change HasSum (fun k => (μ (A k)).toReal) ((μ {ω | (n:ℕ∞) ≤ clusterVolume ω ∧ clusterVolume ω ≠ ⊤}).toReal)
  rw [← hU,E,ENNReal.tsum_toReal_eq (fun k => measure_ne_top μ (A k))]
  exact ENNReal.hasSum_toReal hFin

private def powerTail (ζ : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-ζ)
private def powerGap (ζ : ℝ) (n : ℕ) : ℝ := powerTail ζ n - powerTail ζ (n+1)

private theorem powerGap_pos {ζ : ℝ} (hζ : 0 < ζ) {n : ℕ} (hn : 0 < n) :
    0 < powerGap ζ n := by
  have h : (n:ℝ) < ((n+1 : ℕ):ℝ) := by exact_mod_cast Nat.lt_succ_self n
  exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg (Nat.cast_pos.mpr hn) h (neg_neg_of_pos hζ))

private theorem scaled_powerGap_tendsto {ζ : ℝ} (_hζ : 0 < ζ) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1+ζ)*powerGap ζ n) atTop (𝓝 ζ) := by
  have hD : HasDerivAt (fun x : ℝ => x^(-ζ)) (-ζ) 1 := by
    simpa only [Real.one_rpow,mul_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := -ζ) (.inl (by norm_num)))
  let u (n : ℕ) := 1+(n:ℝ)⁻¹
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto u atTop (𝓝 (1:ℝ)) := by simpa only [u,add_zero] using hi.const_add 1
  have hne : ∀ᶠ n in atTop, u n ∈ ({1}:Set ℝ)ᶜ := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h : (0:ℝ) < (n:ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    exact (by dsimp [u]; linarith : 1 < u n).ne'
  have hu' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu hne
  have L := (hD.tendsto_slope.comp hu').neg
  have L' : Tendsto (fun n => -slope (fun x : ℝ => x^(-ζ)) 1 (u n)) atTop (𝓝 ζ) := by
    simpa only [Function.comp_apply,neg_neg] using L
  refine L'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu0 : 0 ≤ u n := by dsimp [u]; positivity
  have hs : ((n+1 : ℕ):ℝ) = (n:ℝ)*u n := by
    rw [Nat.cast_add,Nat.cast_one]
    dsimp [u]
    rw [mul_add,mul_one,mul_inv_cancel₀ hn0.ne']
  change -slope (fun x : ℝ => x^(-ζ)) 1 (u n) = _
  rw [slope_fun_def_field,Real.one_rpow]
  change -(((u n)^(-ζ)-1)/(u n-1)) = _
  rw [show u n-1 = (n:ℝ)⁻¹ by dsimp [u]; ring,
    ← neg_div,neg_sub,div_inv_eq_mul]
  simp only [powerGap,powerTail]
  rw [hs,Real.mul_rpow hn0.le hu0]
  calc
    _ = (n:ℝ)^(1:ℝ)*(1-(u n)^(-ζ)) := by rw [Real.rpow_one,mul_comm]
    _ = (n:ℝ)^(1+ζ)*(n:ℝ)^(-ζ)*(1-(u n)^(-ζ)) := by
      rw [← Real.rpow_add hn0,show 1+ζ+-ζ = 1 by ring]
    _ = _ := by ring

private theorem hasSum_powerGap {ζ : ℝ} (hζ : 0 < ζ) {n : ℕ} (hn : 0 < n) :
    HasSum (fun i : ℕ => powerGap ζ (n+i)) (powerTail ζ n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => (powerGap_pos hζ (hn.trans_le (Nat.le_add_right n i))).le) _).mpr
  have H (N : ℕ) : (∑ i ∈ Finset.range N, powerGap ζ (n+i)) =
      powerTail ζ n-powerTail ζ (n+N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih,powerGap,show n + N.succ = (n+N)+1 by omega]
      ring
  have c : Tendsto (fun i : ℕ => ((n+i : ℕ):ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => by exact_mod_cast Nat.le_add_left i n) tendsto_natCast_atTop_atTop
  have Hlim : Tendsto (fun i : ℕ => powerTail ζ (n+i)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hζ).comp c
  simpa only [H,sub_zero] using tendsto_const_nhds.sub Hlim

/-- Abelian normalization: exact-size limits determine the cumulative
critical normalization, using the true finite-volume measure. -/
theorem finiteClusterVolumeTail_tendsto_of_scaled_mass
    (p : Set.Icc (0:ℝ) 1) {ζ L : ℝ} (hζ : 0 < ζ)
    (h : Tendsto (fun n : ℕ => (n:ℝ)^(1+ζ)*fullVolumeMass p n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n:ℝ)^ζ*finiteClusterVolumeTail p n) atTop (𝓝 (L/ζ)) := by
  let c := L/ζ
  have ratio : Tendsto (fun n : ℕ => fullVolumeMass p n/powerGap ζ n) atTop (𝓝 c) := by
    refine (h.div (scaled_powerGap_tendsto hζ) hζ.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (n:ℝ)^(1+ζ)*fullVolumeMass p n/((n:ℝ)^(1+ζ)*powerGap ζ n) =
      fullVolumeMass p n/powerGap ζ n
    exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _).ne'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ratio (ε/2) (half_pos hε))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn hn0
  have hx (k : ℕ) :
      (c-ε/2)*powerGap ζ (n+k) ≤ fullVolumeMass p (n+k) ∧
        fullVolumeMass p (n+k) ≤ (c+ε/2)*powerGap ζ (n+k) := by
    have H := hN (n+k) (hn.trans (Nat.le_add_right n k))
    rw [Real.dist_eq,abs_lt] at H
    have h := powerGap_pos hζ (hn0.trans_le (Nat.le_add_right n k))
    exact ⟨(le_div_iff₀ h).mp (by linarith only [H.1]),
      (div_le_iff₀ h).mp (by linarith only [H.2])⟩
  have hQ := hasSum_finiteClusterVolumeTail p n
  have hG := hasSum_powerGap hζ hn0
  have low := hasSum_le (fun k => (hx k).1) (hG.mul_left (c-ε/2)) hQ
  have high := hasSum_le (fun k => (hx k).2) hQ (hG.mul_left (c+ε/2))
  have hscale : (n:ℝ)^ζ*powerTail ζ n = 1 := by
    rw [powerTail,← Real.rpow_add (Nat.cast_pos.mpr hn0),add_neg_cancel,Real.rpow_zero]
  have low' := mul_le_mul_of_nonneg_left low (Real.rpow_nonneg (Nat.cast_nonneg n) ζ)
  have high' := mul_le_mul_of_nonneg_left high (Real.rpow_nonneg (Nat.cast_nonneg n) ζ)
  rw [mul_left_comm _ (c-ε/2),hscale,mul_one] at low'
  rw [mul_left_comm _ (c+ε/2),hscale,mul_one] at high'
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [low',hε],by linarith only [high',hε]⟩

/-- Uniform two-sided power bounds, but no density limit, are enough for
the corresponding two-sided finite volume tail. This is not a claim that
either normalized mass has a limit. -/
theorem finiteClusterVolumeTail_bounds_of_scaled_mass (p:Set.Icc (0:ℝ) 1) {ζ a B:ℝ}
    (ζp:0<ζ) (ap:0<a) (B0:0≤B)
    (h:∀ᶠ n:ℕ in atTop, a≤(n:ℝ)^(1+ζ)*fullVolumeMass p n ∧ (n:ℝ)^(1+ζ)*fullVolumeMass p n≤B):
    ∃ c C:ℝ,0<c ∧ 0<C ∧ ∀ᶠ n:ℕ in atTop,c*(n:ℝ)^(-ζ)≤finiteClusterVolumeTail p n ∧
      finiteClusterVolumeTail p n≤C*(n:ℝ)^(-ζ) := by
  let c:=a/(2*ζ)
  let C:=(B+1)/(ζ/2)
  have cp:0<c:=div_pos ap (by positivity)
  have Cp:0<C:=div_pos (by linarith only [B0]) (half_pos ζp)
  have g:=scaled_powerGap_tendsto ζp
  obtain ⟨N,H⟩:=eventually_atTop.mp (h.and
    ((g.eventually (eventually_gt_nhds (half_lt_self ζp))).and
      (g.eventually (eventually_lt_nhds (by linarith only [ζp]:ζ<2*ζ)))))
  refine ⟨c,C,cp,Cp,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with n hn np
  have cmp (k:ℕ):c*powerGap ζ (n+k)≤fullVolumeMass p (n+k) ∧ fullVolumeMass p (n+k)≤C*powerGap ζ (n+k):=by
    obtain ⟨⟨ql,qu⟩,gl,gu⟩:=H (n+k) (hn.trans (Nat.le_add_right n k))
    let t:ℝ:=((n+k:ℕ):ℝ)^(1+ζ)
    have tp:0<t:=Real.rpow_pos_of_pos (by exact_mod_cast (np.trans_le (Nat.le_add_right n k))) _
    have left:c*(t*powerGap ζ (n+k))≤t*fullVolumeMass p (n+k):=calc
      _ ≤ c*(2*ζ):=mul_le_mul_of_nonneg_left gu.le cp.le
      _ = a:=div_mul_cancel₀ _ (by positivity:(2*ζ)≠0)
      _ ≤ _:=ql
    have right:t*fullVolumeMass p (n+k)≤C*(t*powerGap ζ (n+k)):=calc
      _ ≤ B+1:=qu.trans (by linarith)
      _ = C*(ζ/2):=(div_mul_cancel₀ _ (half_pos ζp).ne').symm
      _ ≤ _:=mul_le_mul_of_nonneg_left gl.le Cp.le
    rw [mul_left_comm] at left
    rw [mul_left_comm C] at right
    exact ⟨(le_of_mul_le_mul_left left tp),(le_of_mul_le_mul_left right tp)⟩
  have hQ:=hasSum_finiteClusterVolumeTail p n
  have hG:=hasSum_powerGap ζp np
  exact ⟨hasSum_le (fun k=>(cmp k).1) (hG.mul_left c) hQ,
    hasSum_le (fun k=>(cmp k).2) hQ (hG.mul_left C)⟩

#print axioms hasSum_finiteClusterVolumeTail
#print axioms finiteClusterVolumeTail_bounds_of_scaled_mass
end KiwiLean.R404.Triangular
end
