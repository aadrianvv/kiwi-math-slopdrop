import KiwiLean.R404.WindowAllDerivatives
import KiwiLean.R404.WindowEventualAtoms
import KiwiLean.R404.TriangularVagueAtoms

/-! R404 §5: the actual full-volume atoms of triangular site
percolation yield all locally uniform forward-difference profiles,
from the checked spatial vague limits and the compact-window Eq. (10)
bounds. No prior density or profile convergence is assumed. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace KiwiLean.R404

theorem tendstoUniformly_real_atTop_of_pos_sequences {X Y : Type*} [PseudoMetricSpace Y]
    {u : ℝ → X → Y} {f : X → Y}
    (seq : ∀ (r : ℕ → ℝ), (∀ i, 0 < r i) → Tendsto r atTop atTop →
      TendstoUniformly (fun i => u (r i)) f atTop) :
    TendstoUniformly u f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  by_contra hn
  have bad (t : ℝ) : ∃ R, t ≤ R ∧ ∃ x, ε ≤ dist (f x) (u R x) := by
    by_contra! h
    exact hn (eventually_atTop.mpr ⟨t,h⟩)
  choose r hr x hx using (fun i : ℕ => bad ((i:ℝ)+1))
  have hr' : ∀ i, 0 < r i := fun i => (by positivity : 0 < (i:ℝ)+1).trans_le (hr i)
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun i => (le_add_of_nonneg_right zero_le_one).trans (hr i))
      tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformly_iff.mp (seq r hr' ht) ε hε).exists
  exact (not_lt_of_ge (hx i)) (hi (x i))

namespace Triangular

def windowMassValue (p : Set.Icc (0:ℝ) 1) (R : ℝ) (j : ℕ) (k : ℕ) : ℝ :=
  R^(armExponent+volumeExponent*(1+(j:ℝ))) * diff j (fullVolumeMass p) k

/-- This is exactly (10), with the lattice indices needed to interpolate a
fixed closed window. The actual dyadic bound can supply this hypothesis. -/
def HasWindowEq10 {lam : ℝ} (P : NearCriticalSpatialPath lam) (a b : ℝ) : Prop :=
  ∀ j, ∃ A ≥ 0, ∀ᶠ R : ℝ in atTop,
    ∀ k, ⌊R^volumeExponent*a⌋₊ ≤ k → k ≤ ⌊R^volumeExponent*b⌋₊+1 →
      |windowMassValue (P.p R) R j k| ≤ A

theorem windowMassValue_eq_scaled (p : Set.Icc (0:ℝ) 1) {R : ℝ} (hR : 0 < R)
    (j k : ℕ) :
    windowMassValue p R j k =
      scaled (R^volumeExponent) (R^armExponent) j (fullVolumeMass p) k := by
  unfold windowMassValue scaled
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  rw [Nat.cast_add,Nat.cast_one,add_comm (j:ℝ) 1]

def windowTentBCF {a b : ℝ} (z : WindowTent a b) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨_,(tent_lipschitz z.1.1 z.1.2).continuous⟩ z.1.2 (by
    intro x y
    have H (v : ℝ) : 0 ≤ tent z.1.1 z.1.2 v ∧ tent z.1.1 z.1.2 v ≤ z.1.2 :=
      ⟨le_max_left ..,max_le z.2.1.le (sub_le_self _ dist_nonneg)⟩
    change dist (tent z.1.1 z.1.2 x) (tent z.1.1 z.1.2 y) ≤ z.1.2
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [(H x).1,(H y).2],by linarith [(H x).2,(H y).1]⟩)

@[simp] theorem windowTentBCF_apply {a b : ℝ} (z : WindowTent a b) (x : ℝ) :
    windowTentBCF z x = tent z.1.1 z.1.2 x := rfl

theorem windowTentBCF_zero_le {a b : ℝ} (z : WindowTent a b) {x : ℝ} (hx : x ≤ a) :
    windowTentBCF z x = 0 := by
  have hh : ¬ dist x z.1.1 ≤ z.1.2 := fun h =>
    (not_lt_of_ge hx) (z.2.2 (Metric.mem_closedBall.mpr h)).1
  simp [tent,max_eq_left (sub_nonpos.mpr (le_of_not_ge hh))]

private theorem windowTentBCF_zero_outside_mesh {a b M : ℝ} (hM : 0 < M) (z : WindowTent a b)
    (cover : Metric.closedBall z.1.1 z.1.2 ⊆ Icc ((⌈M*a⌉₊ : ℕ)/M) ((⌊M*b⌋₊ : ℕ)/M))
    {k : ℕ} (hk : k ∉ windowIndices a b M) : windowTentBCF z ((k:ℝ)/M) = 0 := by
  let c := z.1.1
  let r := z.1.2
  have hr : 0 ≤ r := z.2.1.le
  have hend : c+r ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hr]
  by_contra hn
  have close : dist ((k:ℝ)/M) c < r := by
    by_contra! h
    exact hn (by simp [c,r,tent,max_eq_left (sub_nonpos.mpr h)])
  have h₁ : (k:ℝ)/M ∈ Metric.closedBall c r := Metric.mem_closedBall.mpr close.le
  have hL : ((⌈M*a⌉₊ : ℕ):ℝ)/M ≤ (k:ℝ)/M := (cover h₁).1
  have hR : (k:ℝ)/M < ((⌊M*b⌋₊ : ℕ):ℝ)/M := by
    rw [Real.dist_eq,abs_lt] at close
    exact (by linarith [close.2] : (k:ℝ)/M < c+r).trans_le (cover hend).2
  apply hk
  unfold windowIndices
  exact Finset.mem_Ico.mpr
    ⟨by exact_mod_cast (div_le_div_iff_of_pos_right hM).mp hL,
     by exact_mod_cast (div_lt_div_iff_of_pos_right hM).mp hR⟩

private theorem window_sequence_of_targets {lam a b : ℝ} (ha : 0 < a) (hab : a < b)
    (P : NearCriticalSpatialPath lam) (eq10 : HasWindowEq10 P a b)
    (target : WindowTent a b → ℝ)
    (tests : ∀ z, Tendsto (fun R : ℝ => finiteClusterAtomTest (P.p R) R (windowTentBCF z))
      atTop (𝓝 (target z)))
    (R : ℕ → ℝ) (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop) :
    ∃ F : ℕ → Icc a b →ᵇ ℝ, WindowDerivativeChain hab.le F ∧
      (∀ z, windowTentIntegral hab.le z (F 0) = target z) ∧
      ∀ j, TendstoUniformly (fun i (x : Icc a b) =>
        windowMassValue (P.p (R i)) (R i) j ⌊(R i)^volumeExponent*(x:ℝ)⌋₊) (F j) atTop := by
  let M (i : ℕ) := (R i)^volumeExponent
  let C (i : ℕ) := (R i)^armExponent
  let q (i : ℕ) := fullVolumeMass (P.p (R i))
  have hM (i : ℕ) : 0 < M i := Real.rpow_pos_of_pos (hR i) _
  have div : Tendsto M atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [volumeExponent])).comp hRinf
  have vals : WindowNodalBounds a b M C q := by
    apply windowNodalBounds_of_eventually
    intro j
    obtain ⟨A,hA,hEv⟩ := eq10 j
    refine ⟨A,hA,?_⟩
    filter_upwards [hRinf.eventually hEv] with i hi k hlo hhi
    simpa only [M,C,q,← windowMassValue_eq_scaled _ (hR i)] using hi k hlo hhi
  have nonneg (i k : ℕ) : 0 ≤ C i * q i k :=
    mul_nonneg (Real.rpow_nonneg (hR i).le _) ENNReal.toReal_nonneg
  have atom (z : WindowTent a b) :
      Tendsto (fun i => atomTest (M i) (windowIndices a b (M i))
        (fun k => C i*q i k) (tent z.1.1 z.1.2)) atTop (𝓝 (target z)) := by
    refine ((tests z).comp hRinf).congr' ?_
    filter_upwards [interior_tent_mesh_cover ha.le z M hM div] with i hi
    have h := finiteClusterAtomTest_eq_finite (P.p (R i)) (windowTentBCF z)
      (windowIndices a b (M i)) (fun k hk => windowTentBCF_zero_outside_mesh (hM i) z hi.2.2.2.1 hk)
    simpa only [Function.comp_apply,M,C,q,atomTest,windowTentBCF_apply] using h
  obtain ⟨A,hA,hVals⟩ := vals 0
  obtain ⟨S,hS,hSlopes⟩ := vals 1
  obtain ⟨G,hG,hGt⟩ := window_tendsto_of_eventual_atom_limits hab ha.le M C q hM div
    (S := ⟨S,hS⟩) hA hVals (fun i k hlo hhi => hSlopes i k hlo (hhi.trans (Nat.le_succ _)))
    nonneg target atom
  obtain ⟨F,hF,hDer,hLim⟩ := window_all_orders_of_zeroth hab ha.le M C q hM div vals G hG
  refine ⟨F,hDer,fun z => hF ▸ hGt z,fun j => ?_⟩
  simpa only [M,C,q,← windowMassValue_eq_scaled _ (hR _)] using hLim j

/-- Literal Eq. (11) on any positive closed volume window, simultaneously
for every path in the family with the same limiting scaling parameter.
Zeroth identification uses the actual lattice atoms; successive limits
are the derivatives of the preceding limit on the interior. -/
theorem nearCritical_window_profile_eq11 {σ : Type*} [Nonempty σ] {lam a b : ℝ}
    (ha : 0 < a) (hab : a < b) (P : σ → NearCriticalSpatialPath lam)
    {B : ℝ} (htail : SpatialFiniteTailBound P B)
    (hgood : ∀ L : ℝ, ∃ K ≥ L, GoodSpatialCutoff P K)
    (eq10 : ∀ s, HasWindowEq10 (P s) a b) :
    ∃ F : ℕ → Icc a b →ᵇ ℝ, WindowDerivativeChain hab.le F ∧
      (∀ s z, Tendsto (fun R : ℝ =>
        finiteClusterAtomTest ((P s).p R) R (windowTentBCF z)) atTop
        (𝓝 (windowTentIntegral hab.le z (F 0)))) ∧
      ∀ s j, TendstoUniformly (fun R : ℝ => fun x : Icc a b =>
        windowMassValue ((P s).p R) R j ⌊R^volumeExponent*(x:ℝ)⌋₊) (F j) atTop := by
  classical
  have test (z : WindowTent a b) := finiteClusterAtomTest_common_limit P htail hgood
    (windowTentBCF z) ha (fun _ hx => windowTentBCF_zero_le z hx)
  choose target htarget using test
  let s₀ : σ := Classical.choice inferInstance
  have h0 : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨F,hDer,hBase,_⟩ := window_sequence_of_targets ha hab (P s₀) (eq10 s₀)
    target (fun z => htarget z s₀) (fun n => (n:ℝ)+1) (fun _ => by positivity) h0
  refine ⟨F,hDer,fun s z => (hBase z).symm ▸ htarget z s,?_⟩
  intro s j
  apply tendstoUniformly_real_atTop_of_pos_sequences
  intro R hR hRinf
  obtain ⟨G,hG,hGt,hlim⟩ := window_sequence_of_targets ha hab (P s) (eq10 s)
    target (fun z => htarget z s) R hR hRinf
  have he := windowDerivativeChain_unique hab hG hDer (windowTentIntegral_separates hab
    (fun z => (hGt z).trans (hBase z).symm)) j
  exact he ▸ hlim j

#print axioms nearCritical_window_profile_eq11

end Triangular
end KiwiLean.R404

