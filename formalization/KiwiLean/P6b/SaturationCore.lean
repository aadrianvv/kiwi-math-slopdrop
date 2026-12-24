import KiwiLean.P6b.SaturationDeletion
import KiwiLean.P6b.SmallOrder

/-! P6b §4: records with scores tending to zero can approach from
either sign. A positive lower bound on the ratio, rather than its
logarithm, suffices to obtain the independent structural partition. -/
namespace KiwiLean.P6b
open KiwiLean.P6a Deletion Filter
open scoped Topology
noncomputable section

variable {H : ℝ → ℝ} {t : ℕ} {p : ℝ}

/-- The partition holds on a full tail of the original sequence.
No additional subsequence or phase choice appears here. -/
theorem saturation_record_core
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    {I : Type} [Fintype I] [DecidableEq I] (i₀ : I) (hI : Fintype.card I = t+1)
    (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hratio : Tendsto (fun j ↦ (g j).vol/(g j).C t H) atTop (𝓝 1)) :
    ∃ (N : ℕ) (d : ∀ j, (g (j+N)).V → I) (Δ : ℕ → ℕ),
      PartLimits (v := branchMass t p i₀) (fun j ↦ g (j+N)) d ∧
      Tendsto (fun j ↦ (Δ j : ℝ)/(g (j+N)).n) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop, ∀ u, (crossMiss (g (j+N)).graph (d j) u).card ≤ Δ j) ∧
      (∀ᶠ j in atTop, ∀ u w, (g (j+N)).graph.Adj u w → d j u ≠ d j w) := by
  obtain ⟨N,ε,he,large,hr⟩ := saturation_record_tail h ht hl hu g hn hp hratio
  let G (j : ℕ) := g (j+N)
  let : Nonempty I := ⟨i₀⟩
  let v := branchMass t p i₀
  have hn' : Tendsto (fun j ↦ (G j).n) atTop atTop := hn.comp (tendsto_add_atTop_nat N)
  have hp' : Tendsto (fun j ↦ (G j).p) atTop (𝓝 p) := hp.comp (tendsto_add_atTop_nat N)
  have hnR : Tendsto (fun j ↦ ((G j).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn'
  have hlow : ∀ᶠ j in atTop, (1/2 : ℝ) ≤ (G j).vol/(G j).C t H :=
    ((hratio.comp (tendsto_add_atTop_nat N)).eventually_const_lt
      (show (1/2 : ℝ) < 1 by norm_num)).mono (fun _ hj ↦ hj.le)
  obtain ⟨hv,hs,_,hentropy⟩ := branch_minimizer h ht hl hu i₀ hI
  obtain ⟨hb,hab,_⟩ := mass_equations ht hl hu
  have hexp := exponential_of_score (α := (t : ℝ)/2) (U := fun j ↦ (G j).vol)
    (profile_strict h ht hl hu).hasDerivAt.continuousAt
    (prefactor_continuous t).continuousAt (prefactor_pos ht hl hu) (by positivity)
    hnR hp' (show (0 : ℝ) < 1/2 by norm_num) hlow
  have hvol : ∀ e > 0, ∀ᶠ j in atTop, Real.exp (((G j).n : ℝ)*
      ((∑ i, v i*Real.log (v i))-e)) ≤ (G j).vol := by
    intro e he'
    dsimp only [v]
    rw [neg_eq_iff_eq_neg.mp hentropy]
    exact hexp e he'
  obtain ⟨c,hc,hm⟩ := branch_partitions_of_score h ht hl hu i₀ hI
    (V := fun j ↦ (G j).V) (fun j ↦ (G j).graph) hnR hp'
    (show (0 : ℝ) < 1/2 by norm_num) hlow
  have h₁ := oneDeletion_of_records (v := v) G c ⟨hc,hm⟩ hv hs h ht hl hu
    (fun j ↦ lt_trans (by decide : 1 < 2) (large j)) ε he hr hn' hp' hvol
  have hsp := oneDeletion_sparse (V := fun j ↦ (G j).V) (fun j ↦ (G j).graph)
    c i₀ hb hab hc h₁
  have hfix (i : I) :
      deletionMultiplier (largeMass t p) (smallMass t p) (v i) = v i := by
    dsimp only [v,branchMass]
    split
    · exact deletionMultiplier_bottom hb hab
    · exact deletionMultiplier_top (hb.trans hab)
  obtain ⟨d,Δ,hd,hde,hΔ,hcross,hind⟩ := reassign_independent
    (V := fun j ↦ (G j).V) (fun j ↦ (G j).graph) c v hv hc hm hsp
    (fun d hd he' ↦ twoDeletion_of_records (v := v) G d ⟨hd,he'⟩ hv hs
      h ht hl hu large ε he hr hn' hp' hvol hfix)
  exact ⟨N,d,Δ,⟨hd,hde⟩,hΔ,hcross,hind⟩

private theorem integer_of_tail {x : ℕ → ℝ} (N : ℕ) (m : ℕ → ℕ)
    (hlow : ∀ᶠ j in atTop, x (j+N) ≤ (m j : ℝ))
    (hlim : Tendsto (fun j ↦ (m j : ℝ)-x (j+N)) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, (∀ᶠ j in atTop, x j ≤ (k j : ℝ)) ∧
      Tendsto (fun j ↦ (k j : ℝ)-x j) atTop (𝓝 0) := by
  have hφ : Tendsto (fun j : ℕ ↦ j-N) atTop atTop := by
    refine tendsto_atTop.2 fun M ↦ ?_
    filter_upwards [eventually_ge_atTop (M+N)] with j hj
    exact Nat.le_sub_of_add_le hj
  refine ⟨fun j ↦ m (j-N),?_,(hlim.comp hφ).congr' ?_⟩
  · filter_upwards [hφ.eventually hlow,eventually_ge_atTop N] with j hj hk
    simpa only [Nat.sub_add_cancel hk] using hj
  · filter_upwards [eventually_ge_atTop N] with j hj
    simp only [Function.comp_apply,Nat.sub_add_cancel hj]

/-- At a moving density cap, saturation at both the cap and the actual
density forces an integer within o(1) from above. -/
theorem integer_of_saturated_graph
    (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (g : ℕ → GraphPoint)
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 p))
    (hratio : Tendsto (fun j ↦ (g j).vol/(g j).C t H) atTop (𝓝 1))
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 p))
    (hd : ∀ᶠ j in atTop, (g j).p ≤ q j)
    (hsat : Tendsto (fun j ↦ (g j).vol/
      normalizer (prefactor t) H ((t : ℝ)/2) (g j).n (q j)) atTop (𝓝 1)) :
    ∃ m : ℕ → ℕ, (∀ᶠ j in atTop, ((g j).n : ℝ)*smallMass t (q j) ≤ (m j : ℝ)) ∧
      Tendsto (fun j ↦ (m j : ℝ)-((g j).n : ℝ)*smallMass t (q j)) atTop (𝓝 0) := by
  let i₀ : Fin (t+1) := ⟨0,Nat.succ_pos t⟩
  have hI : Fintype.card (Fin (t+1)) = t+1 := Fintype.card_fin _
  obtain ⟨N,d,Δ,L,hΔ,hc,hind⟩ := saturation_record_core h ht hl hu i₀ hI g hn hp hratio
  have hN := tendsto_add_atTop_nat N
  have hnR : Tendsto (fun j ↦ ((g (j+N)).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hn.comp hN)
  obtain ⟨hlow,hlim⟩ := small_order_of_saturation h ht hl hu i₀ hI
    (fun j ↦ (g (j+N)).graph) d Δ hnR (hq.comp hN) L.1 hΔ hc hind
    (hN.eventually hd) (hsat.comp hN)
  exact integer_of_tail (x := fun j ↦ ((g j).n : ℝ)*smallMass t (q j)) N
    (fun j ↦ (colorPart (d j) i₀).card) hlow hlim

#print axioms saturation_record_core
#print axioms integer_of_saturated_graph
end
end KiwiLean.P6b
