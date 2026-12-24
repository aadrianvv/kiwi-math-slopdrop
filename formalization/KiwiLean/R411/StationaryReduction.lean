import KiwiLean.R411.NodalComparison

/-! # Global reduction to a stationary point near the endpoint

Maximize the derivative magnitude of a single competitor. Reflection
allows us to work in the left half, and every interior maximum beyond
the cutoff is beaten by one common half-line witness.
-/
noncomputable section
namespace KiwiLean.R411
open Set NearLarge

def reflect (L : ℝ) (F : ℝ → ℝ) (x : ℝ) := F (L-x)

variable {n k : ℕ} {L d : ℝ} {F : ℝ → ℝ}

theorem reflected_jet (L : ℝ) (F : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (reflect L F) x = (-1:ℝ)^k * iteratedDeriv k F (L-x) := by
  change iteratedDeriv k (fun y => (fun t => F (L+t)) (-y)) x = _
  rw [iteratedDeriv_comp_neg k (fun t => F (L+t)),iteratedDeriv_comp_const_add,smul_eq_mul,
    sub_eq_add_neg]

theorem reflected_abs (L : ℝ) (F : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    |iteratedDeriv k (reflect L F) x| = |iteratedDeriv k F (L-x)| := by
  rw [reflected_jet,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]

theorem reflect_mem (hd : d ∈ Icc 0 L) : L-d ∈ Icc 0 L :=
  ⟨sub_nonneg.mpr hd.2,sub_le_self _ hd.1⟩

theorem IntervalAdmissible.reflect (hf : IntervalAdmissible n 0 L F) :
    IntervalAdmissible n 0 L (reflect L F) := by
  refine ⟨hf.1.comp (contDiff_const.sub contDiff_id),fun x hx => hf.2.1 _ (reflect_mem hx),?_⟩
  intro x hx y hy
  have he := hf.2.2 _ (reflect_mem hx) _ (reflect_mem hy)
  rw [show L-x-(L-y) = y-x by ring,abs_sub_comm y] at he
  rw [reflected_jet,reflected_jet,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact he

theorem Admissible.restrict (hf : Admissible n F) (L : ℝ) : IntervalAdmissible n 0 L F :=
  ⟨hf.1,fun x hx => hf.2.1 x hx.1,fun x hx y hy => hf.2.2 x y hx.1 hy.1⟩

theorem peak_stationary (hk : k+1 < n) (hf : IntervalAdmissible n 0 L F)
    (hd : d ∈ Ioo 0 L) (hp : IsMaxOn (fun t => |iteratedDeriv k F t|) (Icc 0 L) d) :
    iteratedDeriv (k+1) F d = 0 := by
  have hd' := (contDiff_nat_iff_iteratedDeriv.mp hf.1).2 k (by omega)
  have he := (hd' d).hasDerivAt
  rw [←iteratedDeriv_succ] at he
  rcases le_total 0 (iteratedDeriv k F d) with h|h
  · have hh : IsMaxOn (iteratedDeriv k F) (Icc 0 L) d := by
      intro t ht
      exact (le_abs_self _).trans ((hp ht).trans_eq (abs_of_nonneg h))
    exact (hh.isLocalMax (Icc_mem_nhds hd.1 hd.2)).hasDerivAt_eq_zero he
  · have hh : IsMinOn (iteratedDeriv k F) (Icc 0 L) d := by
      intro t ht
      have hh : -iteratedDeriv k F t ≤ -iteratedDeriv k F d :=
        (neg_le_abs _).trans ((hp ht).trans_eq (abs_of_nonpos h))
      exact neg_le_neg_iff.mp hh
    exact (hh.isLocalMin (Icc_mem_nhds hd.1 hd.2)).hasDerivAt_eq_zero he

theorem left_peak (hk : k < n) (hL : 0 ≤ L) (hf : IntervalAdmissible n 0 L F) :
    ∃ (G : ℝ → ℝ) (d : ℝ), IntervalAdmissible n 0 L G ∧ d ∈ Icc 0 (L/2) ∧
    IsMaxOn (fun t => |iteratedDeriv k G t|) (Icc 0 L) d ∧
    ∀ x ∈ Icc 0 L, |iteratedDeriv k F x| ≤ |iteratedDeriv k G d| := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp hf.1).1 k (by omega)
  obtain ⟨x,hx,hp⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL) hc.abs.continuousOn
  rcases le_total x (L/2) with h|h
  · exact ⟨F,x,hf,⟨hx.1,h⟩,hp,fun _ ht => hp ht⟩
  refine ⟨reflect L F,L-x,hf.reflect,⟨sub_nonneg.mpr hx.2,by linarith⟩,?_,?_⟩
  · intro t ht
    change |iteratedDeriv k (reflect L F) t| ≤ |iteratedDeriv k (reflect L F) (L-x)|
    rw [reflected_abs,reflected_abs,sub_sub_cancel]
    exact hp (reflect_mem ht)
  · intro t ht
    rw [reflected_abs,sub_sub_cancel]
    exact hp ht

theorem stationary_interval (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) :
    ∃ f : ℝ → ℝ, Admissible n f ∧
    ∀ (L d : ℝ) (F : ℝ → ℝ), 2 ≤ L → 0 < d → d ≤ L/2 →
      cutoffTime n k ≤ scale n k*d → IntervalAdmissible n 0 L F →
      iteratedDeriv (k+1) F d = 0 → |iteratedDeriv k F d| < |iteratedDeriv k f 0| :=
  stationary_interval_of_nodal hk hr range (nodal_comparison (by omega))

def EndpointDominates (n k : ℕ) (L : ℝ) :=
  ∀ F : ℝ → ℝ, IntervalAdmissible n 0 L F →
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧
      ∀ x ∈ Icc 0 L, |iteratedDeriv k F x| ≤ |iteratedDeriv k G 0|

def SmallNeighborhood (n k : ℕ) (L : ℝ) :=
  ∀ (F : ℝ → ℝ) (d : ℝ), IntervalAdmissible n 0 L F → 0 < d → d ≤ L/2 →
    scale n k*d < cutoffTime n k → iteratedDeriv (k+1) F d = 0 →
    IsMaxOn (fun t => |iteratedDeriv k F t|) (Icc 0 L) d →
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧ |iteratedDeriv k F d| ≤ |iteratedDeriv k G 0|

theorem endpoint_of_small (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hL : 2 ≤ L) (hs : SmallNeighborhood n k L) :
    EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [← h] at hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  rcases lt_or_ge (scale n k*d) (cutoffTime n k) with hc|hc
  · obtain ⟨g,hg',he⟩ := hs G d hg h hd.2 hc hz hp
    exact ⟨g,hg',fun x hx => (hbound x hx).trans he⟩
  obtain ⟨g,hg',he⟩ := stationary_interval hk hr range
  exact ⟨g,hg'.restrict L,fun x hx => (hbound x hx).trans (he L d G hL h hd.2 hc hg hz).le⟩

#print axioms stationary_interval
#print axioms endpoint_of_small
end KiwiLean.R411
