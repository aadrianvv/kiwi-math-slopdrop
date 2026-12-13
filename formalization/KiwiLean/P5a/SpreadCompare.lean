import KiwiLean.P5a.SpreadContour

/-! Any integrable upper bound on the pair of per-level capped
skeleton witnesses must pay for the forest, up to cutoff losses. -/
namespace KiwiLean.P5a.Forest.Spread
open MeasureTheory Finset Classical
noncomputable section

theorem signed_pairs {m n : ℕ} (a B : ℕ) (s : Finset (List Tree))
    (hf : ∀ f ∈ s, f.length = m) (hn : ∀ f ∈ s, (contour f).length ≤ n)
    (x : ℕ → ℝ) {y : ℝ}
    (hy : ∀ u v, Witness B a n x u → Witness B a n (-x) v → (u.length:ℝ) + v.length ≤ y) :
    (∑ p ∈ s ×ˢ (univ : Finset (Fin m → Bool)),
      if (List.range (signedContour p.1 (List.ofFn p.2)).length).map x =
          signedContour p.1 (List.ofFn p.2) then (best B a p.1 : ℝ) else 0) ≤
      y := by
  let T := s ×ˢ (univ : Finset (Fin m → Bool))
  let C := fun p : List Tree × (Fin m → Bool) => signedContour p.1 (List.ofFn p.2)
  by_cases h : ∃ p ∈ T, (List.range (C p).length).map x = C p
  · obtain ⟨p,hp,he⟩ := h
    have hp' := (mem_product.mp hp).1
    have hs : (List.ofFn p.2).length = p.1.length := by simp [hf p.1 hp']
    rw [sum_eq_single_of_mem p hp, ite_eq_left he]
    · obtain ⟨u,v,hu,hv,hh⟩ := signed_witness hs (hn _ hp') he B a
      rw [hh,Nat.cast_add]
      exact hy u v hu hv
    intro q hq hne
    refine ite_eq_right fun heq => hne ?_
    have hq' := (mem_product.mp hq).1
    have ht : (List.ofFn q.2).length = q.1.length := by simp [hf q.1 hq']
    obtain ⟨e, e'⟩ := signedContour_same_path (x := x)
      ((hf q.1 hq').trans (hf p.1 hp').symm) ht hs heq he
    exact Prod.ext e (List.ofFn_injective e')
  · push Not at h
    rw [sum_eq_zero (fun p hp => ite_eq_right (h p hp))]
    simpa using hy [] [] (by simp [Witness]) (by simp [Witness])

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The probabilities of all signed encodings of a completed forest sum to
its Galton–Watson probability. The cylinders are disjoint at fixed m. -/
theorem signed_pairs_mean (h : SimpleWalk X μ) {m n b : ℕ} (a B : ℕ)
    (s : Finset (List Tree)) (hf : ∀ f ∈ s, f.length = m)
    (he : ∀ f ∈ s, generation b f = []) (hn : ∀ f ∈ s, (contour f).length ≤ n)
    {Y : Ω → ℝ} (hiY : Integrable Y μ)
    (hy : ∀ ω u v, Witness B a n (sample X ω) u → Witness B a n (-sample X ω) v →
      (u.length:ℝ) + v.length ≤ Y ω) :
    (∑ f ∈ s, (forestLaw (treeLaw b) m f).toReal * (best B a f : ℝ)) ≤ ∫ ω, Y ω ∂μ := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let T := s ×ˢ (univ : Finset (Fin m → Bool))
  let C := fun p : List Tree × (Fin m → Bool) => signedContour p.1 (List.ofFn p.2)
  let F := fun p => (cylinder (C p) X).indicator (fun _ => (best B a p.1 : ℝ))
  have hi (p) (_ : p ∈ T) : Integrable (F p) μ :=
    (integrable_const _).indicator (h.cylinder_meas _)
  have hdom (ω : Ω) : (∑ p ∈ T, F p ω) ≤ Y ω := by
    simpa only [F, C, T, Set.indicator, cylinder, Set.mem_ofPred] using
      signed_pairs a B s hf hn (sample X ω) (hy ω)
  have hle := integral_mono (integrable_finsetSum _ hi) hiY hdom
  rw [integral_finsetSum _ hi, sum_product] at hle
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
  intro f hfs
  rw [← sign_average m ((forestLaw (treeLaw b) m f).toReal * (best B a f : ℝ))]
  refine sum_congr rfl fun v _ => ?_
  have hlen : (List.ofFn v).length = f.length := by simp [hf f hfs]
  unfold F
  rw [integral_indicator_const _ (h.cylinder_meas _), smul_eq_mul,
    h.cylinder_mass _ (fun _ hz => signedContour_step hz)]
  dsimp only
  rw [signedContour_length hlen, ← forestLaw_contour_mass b m f (hf f hfs) (he f hfs)]
  ring


theorem graft_eq (B a : ℕ) (f g : List Tree) :
    best B a (graft a f g) = best B a f := by
  refine le_antisymm ?_ (graft_le B a f g)
  obtain ⟨s,hs,he⟩ := attained B a (graft a f g)
  have hx : s.filter (· < a) = s :=
    List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (hs.sel.height i hi)
  have ho := hs.sel.order.filter (· < a)
  rw [hx,preorder_graft] at ho
  exact he.ge.trans (Packed.le_best ⟨⟨ho.trans List.filter_sublist,hs.sel.sorted,hs.sel.height⟩,
    hs.slots,hs.cap⟩)

theorem packed_deeper (B a b m : ℕ) :
    (∫ f, (best B a f : ℝ) ∂(forestLaw (treeLaw (a+b)) m).toMeasure) = packedMean B a m := by
  let F (f : List Tree) := (best B a f : ℝ)
  have hm := measurable_of_countable F
  have hi (d : ℕ) :
      (∫ x, x ∂((forestLaw (treeLaw d) m).map F).toMeasure) =
        ∫ f, F f ∂(forestLaw (treeLaw d) m).toMeasure := by
    rw [← PMF.toMeasure_map _ _ hm]
    exact integral_map hm.aemeasurable measurable_id.aestronglyMeasurable
  have hh : (forestLaw (treeLaw (a+b)) m).map F = (forestLaw (treeLaw a) m).map F := by
    rw [← forestLaw_graft,PMF.map_bind]
    have he (f : List Tree) : F ∘ graft a f = Function.const (List Tree) (F f) := by
      funext g
      simp only [Function.comp_apply,Function.const_apply,F,graft_eq]
    simp only [PMF.map_comp,he,PMF.map_const]
    rfl
  exact (hi (a+b)).symm.trans ((congrArg (fun p : PMF ℝ ↦ ∫ x, x ∂p.toMeasure) hh).trans (hi a))

/-- Charge at most the deterministic score cap on the union of the two
failure events. The score itself is measured only through depth `a-1`. -/
theorem packed_cutoff {a b m n B : ℕ} :
    packedMean B a m ≤
      (∫ f, (Set.indicator {f | generation (a+b) f = [] ∧ (contour f).length ≤ n}
        (fun f ↦ (best B a f : ℝ))) f ∂(forestLaw (treeLaw (a+b)) m).toMeasure) +
      ((B:ℝ) * a) * ((forestLaw (treeLaw (a+b)) m).toMeasure.real
        {f | generation (a+b) f ≠ [] ∨ n < (contour f).length}) := by
  let p := forestLaw (treeLaw (a+b)) m
  let G := {f | generation (a+b) f = [] ∧ (contour f).length ≤ n}
  have hG : MeasurableSet G := (Set.to_countable G).measurableSet
  have hc : Gᶜ = {f | generation (a+b) f ≠ [] ∨ n < (contour f).length} := by
    ext f
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
  have hi := pmf_integrable_bounded p (fun f ↦ (best B a f : ℝ)) (C := (B:ℝ) * a)
    (fun f => ⟨by positivity,by exact_mod_cast upper B a f⟩)
  rw [← packed_deeper B a b m, ← hc, integral_indicator hG, ← integral_add_compl hG hi]
  apply add_le_add_right
  have he := integral_mono (hi.restrict (s := Gᶜ)) (integrable_const ((B:ℝ) * a))
    (fun f => show (best B a f : ℝ) ≤ (B:ℝ) * a by exact_mod_cast upper B a f)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at he
  exact he


theorem comparison_pair (h : SimpleWalk X μ) (a b m B : ℕ) {n : ℕ} (hn : 0 < n)
    {Y : Ω → ℝ} (hiY : Integrable Y μ)
    (hy : ∀ ω u v, Witness B a n (sample X ω) u → Witness B a n (-sample X ω) v →
      (u.length:ℝ) + v.length ≤ Y ω) :
    packedMean B a m ≤ (∫ ω, Y ω ∂μ) + (B:ℝ)*a *
      ((m:ℝ)/(1+(↑(a+b:ℕ):ℝ)) + 2*m*((↑(a+b:ℕ):ℝ)+1)/n) := by
  refine (packed_cutoff (b := b) (n := n)).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left (forest_cutoff _ _ hn) (by positivity)))
  let G := {f | generation (a+b) f = [] ∧ (contour f).length ≤ n}
  refine pmf_integral_le_of_finset _ (G.indicator (fun f ↦ (best B a f:ℝ))) (C := (B:ℝ)*a) ?_ ?_
  · intro f
    by_cases hf : f ∈ G
    · rw [Set.indicator_of_mem hf]
      exact ⟨by positivity,by exact_mod_cast upper B a f⟩
    rw [Set.indicator_of_notMem hf]
    exact ⟨le_rfl,by positivity⟩
  intro s hs
  have ht := signed_pairs_mean (m := m) (n := n) (b := a+b) h a B (s.filter (· ∈ G))
    (fun f hf ↦ forestLaw_length (hs f (mem_filter.mp hf).1))
    (fun _ hf ↦ (mem_filter.mp hf).2.1) (fun _ hf ↦ (mem_filter.mp hf).2.2) hiY hy
  rw [sum_filter] at ht
  simpa only [Set.indicator,mul_ite,mul_zero] using ht

#print axioms comparison_pair
end
end KiwiLean.P5a.Forest.Spread