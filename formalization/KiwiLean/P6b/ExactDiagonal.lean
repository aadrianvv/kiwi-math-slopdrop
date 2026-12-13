import KiwiLean.P6b.ExactClean
import KiwiLean.P6b.ExactDefects

/-! A diagonal subsequence controls both maximum degree errors. Now
the finite internal-edge probe applies to the whole vertex set. -/
namespace KiwiLean.P6b.Exact
open KiwiLean.P6a KiwiLean.P6b.Spread KiwiLean.P6b.Extremes KiwiLean.P6b.Deletion
  KiwiLean.P6b.TwoPart KiwiLean.P6b.Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {I : Type} [Fintype I] [LinearOrder I] {t : ℕ} {p ρ σ : ℝ} {H : ℝ → ℝ} {i₀ : I}
  {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → I}

def UniformGood (G : ∀ j, SimpleGraph (V j)) (c : ∀ j, V j → I) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x, ProbeGood (G j) (c j) ε x

omit [∀ j, Nonempty (V j)] [∀ j, DecidableEq (V j)] [Fintype I] [LinearOrder I] [∀ j, DecidableRel (G j).Adj] in
theorem UniformGood.comp (h : UniformGood G c) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    UniformGood (V := fun j ↦ V (φ j)) (fun j ↦ G (φ j)) (fun j ↦ c (φ j)) :=
  fun ε hε ↦ hφ.eventually (h ε hε)

theorem clean_diagonal (h : Near t H p i₀ ρ σ G c) (prof : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hI : Fintype.card I = t+1)
    (hopt : Saturates t p (fun j ↦ Fintype.card (V j)) (fun j ↦ rel t H p (G j))) :
    ∃ (φ : ℕ → ℕ) (d : ∀ j, V (φ j) → I), Tendsto φ atTop atTop ∧
      Near (V := fun j ↦ V (φ j)) t H p i₀ ρ σ (fun j ↦ G (φ j)) d ∧
      UniformGood (V := fun j ↦ V (φ j)) (fun j ↦ G (φ j)) d := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have ha' : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh (n : ℕ) : ∃ (m : ℕ) (d : V m → I), n ≤ m ∧
      (∀ i, dist (partMass d i) (branchMass t p i₀ i) < a n) ∧
      dist (editRate (G m) d) 0 < a n ∧ ∀ x, ProbeGood (G m) d (a n) x := by
    obtain ⟨ψ,d,hψ,h',hg⟩ := clean_subseq h prof ht hl hu hI hopt (ha n)
    have hm := eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (h'.hm i) (a n) (ha n)
    obtain ⟨j,hj,h₁,h₂,h₃⟩ := ((hψ.eventually (eventually_ge_atTop n)).and (hm.and
      ((Metric.tendsto_nhds.mp h'.he (a n) (ha n)).and hg))).exists
    exact ⟨ψ j,d j,hj,h₁,h₂,h₃⟩
  choose φ d hφ using hh
  have htop : Tendsto φ atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop b] with j hj
    exact hj.trans (hφ j).1
  refine ⟨φ,d,htop,⟨h.hn.comp htop,h.hx.comp htop,?_,?_,htop.eventually h.hcap,
    h.hρ,htop.eventually h.hscore,h.hσ,htop.eventually h.hratio⟩,?_⟩
  · intro i
    exact Metric.tendsto_nhds.mpr fun ε hε ↦
      (ha'.eventually_lt_const hε).mono fun j hj ↦ ((hφ j).2.1 i).trans hj
  · exact Metric.tendsto_nhds.mpr fun ε hε ↦
      (ha'.eventually_lt_const hε).mono fun j hj ↦ (hφ j).2.2.1.trans hj
  · intro ε hε
    filter_upwards [ha'.eventually_lt_const hε] with j hj
    intro x
    obtain ⟨hc,hn⟩ := (hφ j).2.2.2 x
    exact ⟨hc.trans (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _)),hn.trans hj.le⟩

theorem internal_bound (h : Near t H p i₀ ρ σ G c) (prof : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hI : Fintype.card I = t+1)
    (hg : UniformGood G c) :
    ∃ K : ℕ, ∀ᶠ j in atTop, internalCount (G j) (c j) < K := by
  obtain ⟨hb,hba,_⟩ := mass_equations ht hl hu
  obtain ⟨k,d,hd,hcharge⟩ := edge_loss_scale hb hba h.hρ
  let τ := min d (smallMass t p/8)
  have hτ : 0 < τ := lt_min hd (by positivity)
  have ha : ∀ᶠ j in atTop, 2*k ≤ (univ : Finset (V j)).card := by
    simpa only [card_univ] using h.order_top.eventually (eventually_ge_atTop (2*k))
  have hh := probe_edge_bounded prof ht hl hu i₀ hI G c h.hn h.hx h.hm h.he h.hρ h.hscore
    (fun _ ↦ univ) ha ((hg τ hτ).mono fun _ hj x _ ↦ hj x) (min_le_right _ _)
    (hcharge _ (min_le_left _ _))
  refine ⟨k,?_⟩
  filter_upwards [hh] with j hj
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset (G := insideGraph (G j) (c j)),
    filter_true_of_mem (fun _ _ ↦ subset_univ _)] at hj
  exact hj

#print axioms clean_diagonal
#print axioms internal_bound
end
end KiwiLean.P6b.Exact
