import KiwiLean.S0004.OrderedSubset
import KiwiLean.S0004.ClusterAveraging
import Mathlib.MeasureTheory.Constructions.Pi

/-! S0004 §4: consume the individual-chain DCT on *every* complementary pair
of actual restricted knots of one physical cluster. Pure assignments vanish
after the common normalization, and the same normalization works for every
mixed assignment. No black-box limit for the summed assignment profile. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The ceiling seen in the common endpoint sample space. Weak inequalities
allow boundary endpoint draws as well as a zero limiting clearance. -/
structure ClusterCeiling (m : ℕ) (Ω : Type*) [MeasurableSpace Ω] (B : ℝ) where
  sample : ℝ → Ω → Fin m → ℝ
  limit : Ω → ℝ
  meas (e : ℝ) (i : Fin m) : Measurable (fun ω => sample e ω i)
  bounds : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ ω i, 0 ≤ sample e ω i ∧ sample e ω i ≤ B
  limit_nonneg (ω : Ω) : 0 ≤ limit ω
  conv (ω : Ω) (i : Fin m) : Tendsto (fun e => sample e ω i) (𝓝[>] (0:ℝ)) (𝓝 (limit ω))

variable {k m : ℕ}

/-- The full cluster has `k+2` points and the sorted offsets are precisely
`0,1,...,k+1`. One arbitrary strictly ordered offset sequence is enough to get
a strict open set, so no search over offsets is needed. -/
def uniformCluster (k : ℕ) (a s b e : ℝ) : ℕ → ℝ :=
  clusterSites (k+1) a s b e (fun j => (j:ℝ))

def selectedMass (x : ℕ → ℝ) (U : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  volume.real (selectedChain x U S)

lemma selectedMass_empty (x : ℕ → ℝ) (U : Fin m → ℝ) : selectedMass x U ∅ = 1 := by
  let : IsEmpty (Fin (∅ : Finset (Fin m)).card) := by
    change IsEmpty (Fin 0)
    infer_instance
  have H : selectedChain x U ∅ = Set.univ := by
    ext z
    simp [selectedChain,PolygonalPoly,ConcaveChain]
  rw [selectedMass,H,measureReal_def,Measure.volume_pi_eq_dirac (0 : Fin (∅ : Finset (Fin m)).card → ℝ)]
  rw [Measure.dirac_apply_of_mem (Set.mem_univ _),ENNReal.toReal_one]

/-- `offset S j` is the actual full-cluster index of the `j`th selected point. -/
def selectedOffset (S : Finset (Fin m)) (j : ℕ) : ℝ := (selectedIndex S (j+1) : ℝ)-1

lemma selectedOffset_strictMono (S : Finset (Fin m)) : StrictMono (selectedOffset S) := by
  intro i j hij
  have h := (selectedIndex_strictMono S) (Nat.succ_lt_succ hij)
  unfold selectedOffset
  exact sub_lt_sub_right (Nat.cast_lt.mpr h) _

/-- The extension beyond the right endpoint has been chosen consistently in
both definitions, so in fact the entire knot maps, not just used knots, agree. -/
lemma select_uniformCluster (S : Finset (Fin (k+2))) (r : ℕ) (hr : S.card=r+1) (a s b e : ℝ) :
    uniformCluster k a s b e ∘ selectedIndex S = clusterSites r a s b e (selectedOffset S) := by
  funext j
  cases j with
  | zero => simp [uniformCluster,selectedIndex,clusterSites_left]
  | succ j =>
    by_cases hj : j<S.card
    · have hJ : j≤r := by omega
      let i : Fin S.card := ⟨j,hj⟩
      let p := S.orderEmbOfFin rfl i
      have hp : p.val≤k+1 := by have H := p.isLt; omega
      change clusterSites (k+1) a s b e (fun n => (n:ℝ)) (selectedIndex S (j+1)) = _
      have H : selectedIndex S (j+1) = p.val+1 := by simp [p,i,selectedIndex,hj]
      rw [H,clusterSites_mid _ _ _ _ _ _ hp,clusterSites_mid _ _ _ _ _ _ hJ]
      simp [selectedOffset,H]
    · have hm : ¬ j+1≤r+1 := by omega
      have hn : ¬ k+2+1+(j-S.card)≤k+1+1 := by omega
      have hR : selectedIndex S (j+1) = k+2+1+(j-S.card) := by simp [selectedIndex,hj]
      change clusterSites (k+1) a s b e (fun n => (n:ℝ)) (selectedIndex S (j+1)) = _
      have hf : ¬k+2+1+(j-S.card)=0 := by omega
      simp only [hR,clusterSites,Nat.succ_ne_zero,hf,hm,hn,ite_false]
      rw [Nat.cast_add,Nat.cast_sub (by omega : S.card ≤ j),hr]
      push_cast
      ring

/-- The `Fin` cast comes only from spelling a nonempty cardinal as a successor.
The chain measure stays in precisely the original selected coordinates. -/
lemma selectedMass_cast (S : Finset (Fin m)) {p : ℕ} (h : S.card=p) (x : ℕ → ℝ) (U : Fin m → ℝ) :
    selectedMass x U S = volume.real (PolygonalPoly (x ∘ selectedIndex S)
      (fun i : Fin p => U (S.orderEmbOfFin rfl (Fin.cast h.symm i)))) := by
  subst p
  rfl

lemma selectedMass_cluster (S : Finset (Fin (k+2))) (r : ℕ) (hr : S.card=r+1)
    (a s b e : ℝ) (U : Fin (k+2) → ℝ) :
    selectedMass (uniformCluster k a s b e) U S =
      volume.real (PolygonalPoly (clusterSites r a s b e (selectedOffset S))
        (fun i : Fin (r+1) => U (S.orderEmbOfFin rfl (Fin.cast hr.symm i)))) := by
  exact (selectedMass_cast S hr _ _).trans (by rw [select_uniformCluster S r hr])

def selectedWeight (S : Finset (Fin m)) (a s b : ℝ) : ℝ :=
  clusterCoeff (S.card-1) a s b (selectedOffset S)

lemma selectedWeight_pos (S : Finset (Fin m)) {a s b : ℝ} (has : a<s) (hsb : s<b) :
    0 < selectedWeight S a s b := clusterCoeff_pos _ has hsb _ (selectedOffset_strictMono S)

/-- The full surviving polynomial contribution has degree exactly the total
number of points; the extra powers from a pure chain will vanish instead. -/
lemma integral_selected_pair_cluster (μ : Measure Ω) [IsFiniteMeasure μ]
    {a s b B : ℝ} (has : a<s) (hsb : s<b) (hB : 0≤B)
    (U V : ClusterCeiling (k+2) Ω B) (S : Finset (Fin (k+2)))
    (hS : S.Nonempty) (hT : Sᶜ.Nonempty) :
    Tendsto (fun e => ∫ ω, (selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
      selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ) / e^k ∂μ) (𝓝[>] (0:ℝ))
      (𝓝 (∫ ω, selectedWeight S a s b * U.limit ω^S.card *
        (selectedWeight Sᶜ a s b * V.limit ω^Sᶜ.card) ∂μ)) := by
  let r := S.card-1
  let t := Sᶜ.card-1
  have hr : S.card=r+1 := by dsimp [r]; have H := Finset.card_pos.mpr hS; omega
  have ht : Sᶜ.card=t+1 := by dsimp [t]; have H := Finset.card_pos.mpr hT; omega
  have hrt : k=r+t := by have H := Finset.card_add_card_compl S; simp only [Fintype.card_fin] at H; omega
  let u := fun e (ω : Ω) (i : Fin (r+1)) => U.sample e ω (S.orderEmbOfFin rfl (Fin.cast hr.symm i))
  let v := fun e (ω : Ω) (i : Fin (t+1)) => V.sample e ω (Sᶜ.orderEmbOfFin rfl (Fin.cast ht.symm i))
  have H := integral_product_cluster_limit μ r t has hsb hB (selectedOffset S) (selectedOffset Sᶜ)
    (selectedOffset_strictMono _) (selectedOffset_strictMono _) u v U.limit V.limit
    (fun e i => U.meas e _) (fun e i => V.meas e _)
    (U.bounds.mono fun e H ω i => H ω _) (V.bounds.mono fun e H ω i => H ω _)
    U.limit_nonneg V.limit_nonneg (fun ω i => U.conv ω _) (fun ω i => V.conv ω _)
  have Hf (e : ℝ) (ω : Ω) : (selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
      selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ)/e^k =
      volume.real (PolygonalPoly (clusterSites r a s b e (selectedOffset S)) (u e ω)) / e^r *
      (volume.real (PolygonalPoly (clusterSites t a s b e (selectedOffset Sᶜ)) (v e ω)) / e^t) := by
    rw [selectedMass_cluster S r hr,selectedMass_cluster Sᶜ t ht,div_mul_div_comm,← pow_add,← hrt]
  simp_rw [Hf]
  change Tendsto _ _ (𝓝 (∫ ω, clusterCoeff r a s b (selectedOffset S)*U.limit ω^S.card *
    (clusterCoeff t a s b (selectedOffset Sᶜ)*V.limit ω^Sᶜ.card) ∂μ))
  simpa only [← hr,← ht] using H

/-- The common `e^(m-2)` normalization sends a true full chain to zero.
No lower bound on the limiting ceiling is assumed. -/
lemma integral_selected_full_vanish (μ : Measure Ω) [IsFiniteMeasure μ]
    {a s b B : ℝ} (has : a<s) (hsb : s<b) (hB : 0≤B) (U : ClusterCeiling (k+2) Ω B) :
    Tendsto (fun e => ∫ ω, selectedMass (uniformCluster k a s b e) (U.sample e ω) Finset.univ / e^k ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let S : Finset (Fin (k+2)) := Finset.univ
  have hc : S.card=(k+1)+1 := by simp [S]
  let u := fun e (ω : Ω) (i : Fin ((k+1)+1)) => U.sample e ω (S.orderEmbOfFin rfl (Fin.cast hc.symm i))
  have H := integral_scaled_polygonalPoly_limit μ (k+1) has hsb hB (selectedOffset S) (selectedOffset_strictMono S)
    u U.limit (fun e i => U.meas e _) (U.bounds.mono fun e H ω i => H ω _) U.limit_nonneg (fun ω i => U.conv ω _)
  have he : Tendsto (fun e :ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have H0 := he.mul H
  rw [zero_mul] at H0
  apply H0.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ω
  change e*(volume.real (PolygonalPoly _ (u e ω))/e^(k+1)) = selectedMass _ _ S/e^k
  rw [selectedMass_cluster S (k+1) hc,pow_succ]
  have hne : e ≠ 0 := (Set.mem_Ioi.mp he).ne'
  dsimp only [u]
  field_simp [hne]

/-- Profile of the endpoint-averaged assignment sum, written as a finite sum of
integrals. This presentation is literally valid prior to grouping pure cases. -/
def averagedCluster (μ : Measure Ω) (k : ℕ) (a s b B : ℝ)
    (U V : ClusterCeiling (k+2) Ω B) (e : ℝ) : ℝ :=
  ∑ S : Finset (Fin (k+2)), ∫ ω, (selectedMass (uniformCluster k a s b e) (U.sample e ω) S *
    selectedMass (uniformCluster k a s b e) (V.sample e ω) Sᶜ) / e^k ∂μ

/-- Transparent all-subset/fixed-scale assembly, including both pure chains. -/
theorem tendsto_averagedCluster (μ : Measure Ω) [IsFiniteMeasure μ] {a s b B : ℝ}
    (has : a<s) (hsb : s<b) (hB : 0≤B) (U V : ClusterCeiling (k+2) Ω B) :
    Tendsto (averagedCluster μ k a s b B U V) (𝓝[>] (0:ℝ))
    (𝓝 (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (k+2)) => S.Nonempty ∧ Sᶜ.Nonempty),
      ∫ ω, selectedWeight S a s b * U.limit ω^S.card * (selectedWeight Sᶜ a s b * V.limit ω^Sᶜ.card) ∂μ)) := by
  classical
  rw [Finset.sum_filter]
  apply tendsto_finsetSum
  intro S _
  by_cases h : S.Nonempty ∧ Sᶜ.Nonempty
  · rw [ite_eq_left h]
    exact integral_selected_pair_cluster μ has hsb hB U V S h.1 h.2
  · rw [ite_eq_right h]
    by_cases he : S=∅
    · subst S
      simpa only [Finset.compl_empty,selectedMass_empty,one_mul] using integral_selected_full_vanish μ has hsb hB V
    · have hc : Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hT => h ⟨Finset.nonempty_iff_ne_empty.mpr he,hT⟩)
      have hu : S=Finset.univ := by simpa using congrArg (fun t : Finset (Fin (k+2)) => tᶜ) hc
      subst S
      simpa only [Finset.compl_univ,selectedMass_empty,mul_one] using integral_selected_full_vanish μ has hsb hB U

#print axioms tendsto_averagedCluster
end
end KiwiLean.S0004
