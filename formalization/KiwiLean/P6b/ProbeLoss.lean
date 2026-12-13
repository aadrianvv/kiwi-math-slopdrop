import KiwiLean.P6b.ProbeLimit
import KiwiLean.P6b.SimultaneousSequence
import KiwiLean.P6b.SharpGraph

/-! Near saturation forbids an arbitrary fixed matching or bad set
when its simultaneous loss is strictly smaller than its score cost. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Deletion Finset Filter
open scoped Topology Classical
noncomputable section

variable {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)] {t : ℕ} {p ρ η : ℝ} {H : ℝ → ℝ}

theorem eventual_sharp (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, gridVolume (G j) ≤ (1+ε) * graphB t H (G j) := by
  by_contra! hbad
  have hp := hn.eventually (eventually_gt_atTop 0)
  obtain ⟨φ,hφ,hpφ⟩ := exists_seq_forall_of_frequently (hbad.and_eventually hp)
  let _ : ∀ j, Nonempty (V (φ j)) := fun j ↦
    Fintype.card_pos_iff.mp (Nat.cast_pos.mp (hpφ j).2)
  have he := sharp_graph_volume h ht hl hu (fun j ↦ V (φ j)) (fun j ↦ G (φ j))
    (hn.comp hφ) (hx.comp hφ) ε hε
  obtain ⟨j,hj⟩ := he.exists
  exact (not_le_of_gt (hpφ j).1) hj

variable {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] {z : U → ℝ}

theorem probe_loss (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (i₀ : I) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj] (e : ∀ j, W j ⊕ U ≃ V j)
    (F : SimpleGraph U) [DecidableRel F.Adj] (J : U → Finset I) (c : ∀ j, V j → I)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 p))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (branchMass t p i₀ i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hρ : 0 < ρ)
    (hscore : ∀ᶠ j in atTop, ρ ≤ gridVolume (G j) / graphB t H (G j))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u)) atTop (𝓝 (z u)))
    (hη : 0 < η)
    (hedge : ∀ᶠ j in atTop, ∀ u w, F.Adj u w →
      J u = J w ∧ (G j).Adj (returned (e j) u) (returned (e j) w))
    (hsize : ∀ᶠ j in atTop, ∀ w ∈ tests F, ∀ i ∉ J w.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) w.1) (returned (e j) w.2) i).card:ℝ))
    {k : ℕ} (hk : k ≤ F.edgeFinset.card) :
    ρ * (∏ u, deletionMultiplier (largeMass t p) (smallMass t p) (z u)) ≤
      (∏ u, ∑ i ∈ J u, branchMass t p i₀ i) / ((k:ℝ)+1) := by
  let _ : Nonempty I := ⟨i₀⟩
  let v := branchMass t p i₀
  let B j := (G j).comap (baseMap (e j))
  obtain ⟨hv,hs,_,hH⟩ := branch_minimizer h ht hl hu i₀ hI
  have hvol := branch_exponential h ht hl hu G hn hx hρ hscore
  rw [← hH,neg_neg] at hvol
  obtain ⟨hn',hx',hr⟩ := split_limit h ht hl hu G e hn hx hz
  have hG := graphB_pos G H ht hl hu hn hx
  have hB := graphB_pos B H ht hl hu hn' hx'
  refine le_trans ?_ (factor_le F J hv hk)
  let f (ξ : ℝ) := (1+ξ) * (factor F J v + ξ)
  have hc : Continuous f := by unfold f; fun_prop
  have hf := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
  rw [show f 0 = factor F J v by simp [f]] at hf
  apply ge_of_tendsto hf
  have hpos : ∀ᶠ ξ in 𝓝[>] (0:ℝ), 0 < ξ := self_mem_nhdsWithin
  filter_upwards [hpos] with ξ hξ
  have hu' := eventual_sharp h ht hl hu B hn' hx' hξ
  have hsim := simultaneous_sequence G e F J c hv hs hn hm he hvol hη hedge hsize hξ
  have ha : 0 ≤ factor F J v + ξ :=
    add_nonneg (mul_nonneg (pairVolume_nonneg _)
      (prod_nonneg fun _ _ ↦ sum_nonneg fun i _ ↦ (hv i).le)) hξ.le
  apply le_of_tendsto (hr.const_mul ρ)
  filter_upwards [hscore,hG,hB,hu',hsim] with j hj hgj hbj hb ha'
  rw [← mul_div_assoc,div_le_iff₀ hbj]
  calc
    _ ≤ gridVolume (G j) := (le_div_iff₀ hgj).mp hj
    _ ≤ gridVolume (B j) * (factor F J v + ξ) := ha'
    _ ≤ (1+ξ)*graphB t H (B j) * (factor F J v + ξ) := mul_le_mul_of_nonneg_right hb ha
    _ = _ := by unfold f; ring

#print axioms probe_loss
end
end KiwiLean.P6b.Fibers

