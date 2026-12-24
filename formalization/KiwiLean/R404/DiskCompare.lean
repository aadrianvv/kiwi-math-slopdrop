import KiwiLean.R404.DiskPrice

/-! # Replacing all conditioned disks by ordinary annular arms

The comparison holds uniformly for arbitrary bounded indicators,
including observations intersecting the annuli. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def rings (R : ℝ) (s : ℕ) (A : Finset Site) :=
  {u : Config | ∀ i ∈ A, shiftConfig i u ∈ radial R s}

theorem gap {G H L : Set Config} {ε : ℝ} (pos : 0 < mass G) (inc : G ⊆ H)
    (sub : H ⊆ G ∪ L) (ep : 0 < ε) (cost : mass L ≤ ε * mass G) (E : Set Config) :
    |Bridge.probe G E - Bridge.probe H E| ≤ ε := by
  have gh : mass G ≤ mass H := measureReal_mono inc
  have up : mass H ≤ mass G + mass L := (measureReal_mono sub).trans (measureReal_union_le ..)
  have low : mass (G ∩ E) ≤ mass (H ∩ E) := measureReal_mono (inter_subset_inter inc Subset.rfl)
  have high : mass (H ∩ E) ≤ mass (G ∩ E) + mass L := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le ..)
    exact fun _ h => (sub h.1).imp_left fun l => ⟨l,h.2⟩
  have nonneg : 0 ≤ Bridge.probe G E := div_nonneg (mass_nn _) pos.le
  have small : Bridge.probe G E ≤ 1 := div_le_one_of_le₀ (measureReal_mono inter_subset_left) pos.le
  have p := pos.trans_le gh
  have test : Bridge.probe G E * mass G = mass (G ∩ E) := div_mul_cancel₀ _ pos.ne'
  have test' : Bridge.probe H E * mass H = mass (H ∩ E) := div_mul_cancel₀ _ p.ne'
  have m := mul_le_mul_of_nonneg_left gh nonneg
  have n := mul_le_mul_of_nonneg_left up nonneg
  have f := mul_le_mul_of_nonneg_right small (mass_nn L)
  have g := cost.trans (mul_le_mul_of_nonneg_left gh ep.le)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ p <;>
    linarith only [m,n,f,g,test,test',low,high]

theorem compare {d ρ ε : ℝ} (dp : 0 < d)
    (price : PowerOrder (fun R => Clock.weight (diskExit R)) d)
    (charts : DomainCharts) (pos : 0 < ρ) (k : ℕ) (ep : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ N : ℝ in atTop, ∀ {A : Finset Site}, A.card ≤ k →
      Spaced A (2*⌊3*ρ*N⌋₊+1) → ∀ E : Set Config,
      |Bridge.probe (holes (ρ*N) ⌊η*N⌋₊ A) E - Bridge.probe (rings (ρ*N) ⌊η*N⌋₊ A) E| ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show 0 < ρ/4 by positivity)).filter_mono nhdsWithin_le_nhds]
    with η hη tiny
  have en : 0 < η := hη
  obtain ⟨c,cp,c1,price⟩ := lower dp price pos en (by linarith)
  let q := ε * c^k / (k+1:ℝ)
  have qp : 0 < q := by unfold q;positivity
  obtain ⟨B,hB⟩ := corner_small qp
  have lim : Tendsto (fun N : ℝ => ρ*N) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos pos).mpr tendsto_id
  filter_upwards [price,lim.eventually (eventually_ge_atTop (4*B+10:ℝ)),
    eventually_gt_atTop (0:ℝ)] with N pr big np
  let s := ⌊η*N⌋₊
  have rp : 0 ≤ ρ*N := by positivity
  have room : 2*((s:ℝ)+2+B) < ρ*N := by
    have low : (s:ℝ) ≤ η*N := Nat.floor_le (by positivity)
    linarith only [mul_lt_mul_of_pos_right tiny np,low,big]
  obtain ⟨L,meas,cost,cover⟩ := hB room
  have near : 2*((s:ℝ)+2) < ρ*N := by linarith
  have size : 2*(ρ*N+2) ≤ (↑⌊3*ρ*N⌋₊:ℝ) := by
    linarith only [big,Nat.lt_floor_add_one (3*ρ*N),Nat.cast_nonneg (α:=ℝ) B]
  intro A count sep E
  let M := fun i : Site => shiftConfig i ⁻¹' L
  have low : c^k ≤ mass (holes (ρ*N) s A) := by
    rw [product rp size s A sep]
    exact (pow_le_pow_of_le_one cp.le c1 count).trans (pow_le_pow_left₀ cp.le pr _)
  refine gap ((pow_pos cp k).trans_le low) (fun u hit i hi => included charts near (hit i hi))
    (L:=⋃ i ∈ A, M i) ?_ ep ?_ E
  · intro u hit
    by_cases h : u ∈ holes (ρ*N) s A
    · exact Or.inl h
    change ¬∀ i ∈ A, u ∈ annulusAt (ρ*N) s i at h
    push Not at h
    obtain ⟨i,hi,no⟩ := h
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,(cover (hit i hi)).resolve_left no⟩)
  have move (i : Site) : mass (M i) ≤ q :=
    ((measurePreserving_shiftConfig half i).measureReal_preimage meas.nullMeasurableSet).le.trans cost
  apply ((measureReal_biUnion_finset_le A M).trans (Finset.sum_le_sum fun i _ => move i)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have cnt : (A.card:ℝ) ≤ k+1 := by exact_mod_cast (show A.card ≤ k+1 by omega)
  apply (mul_le_mul_of_nonneg_right cnt qp.le).trans
  unfold q
  rw [mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
  exact mul_le_mul_of_nonneg_left low ep.le

#print axioms compare
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
