module

public import KiwiLean.P5a.SimpleWalk
public import KiwiLean.P5a.SignedPrefix
public import KiwiLean.P5a.ContourMass
public import KiwiLean.P5a.Mean

/-! Pair each realization of the walk with its reflection. Every selected
vertex is in a positive excursion of one of these two paths. -/
@[expose] public section
namespace KiwiLean.P5a.Forest
open MeasureTheory Finset Classical

theorem signed_path_lower {f : List Tree} {s : List Bool} {n : ℕ} {x : ℕ → ℝ}
    (hs : s.length = f.length) (hn : (contour f).length ≤ n)
    (hx : (List.range (signedContour f s).length).map x = signedContour f s)
    (a : ℕ) (B : ℝ) :
    capped B a f ≤ (lis n x : ℝ) + lis n (-x) := by
  rw [signedContour_length hs] at hx
  have hy : (List.range (contour f).length).map (-x) = signedContour f (s.map Bool.not) := by
    rw [signedContour_not, ← hx, List.map_map]
    rfl
  refine (min_le_right _ _).trans ?_
  exact_mod_cast score_le_lis_signedContour hs hn hx hy a

theorem sign_average (m : ℕ) (r : ℝ) :
    (∑ _ : Fin m → Bool, (r * (1/2:ℝ)^m)) = r := by
  simp
  field_simp

theorem signed_sum {m n : ℕ} (a : ℕ) (B : ℝ) (s : Finset (List Tree))
    (hf : ∀ f ∈ s, f.length = m) (hn : ∀ f ∈ s, (contour f).length ≤ n)
    (x : ℕ → ℝ) :
    (∑ p ∈ s ×ˢ (univ : Finset (Fin m → Bool)),
      if (List.range (signedContour p.1 (List.ofFn p.2)).length).map x =
          signedContour p.1 (List.ofFn p.2) then capped B a p.1 else 0) ≤
      (lis n x : ℝ) + lis n (-x) := by
  let T := s ×ˢ (univ : Finset (Fin m → Bool))
  let C := fun p : List Tree × (Fin m → Bool) => signedContour p.1 (List.ofFn p.2)
  by_cases h : ∃ p ∈ T, (List.range (C p).length).map x = C p
  · obtain ⟨p,hp,he⟩ := h
    have hp' := (mem_product.mp hp).1
    have hs : (List.ofFn p.2).length = p.1.length := by simp [hf p.1 hp']
    rw [sum_eq_single_of_mem p hp, ite_eq_left he]
    · exact signed_path_lower hs (hn _ hp') he a B
    intro q hq hne
    refine ite_eq_right fun heq => hne ?_
    have hq' := (mem_product.mp hq).1
    have ht : (List.ofFn q.2).length = q.1.length := by simp [hf q.1 hq']
    obtain ⟨e, e'⟩ := signedContour_same_path (x := x)
      ((hf q.1 hq').trans (hf p.1 hp').symm) ht hs heq he
    exact Prod.ext e (List.ofFn_injective e')
  · push Not at h
    rw [sum_eq_zero (fun p hp => ite_eq_right (h p hp))]
    positivity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The probabilities of all signed encodings of a completed forest sum to
its Galton–Watson probability. The cylinders are disjoint at fixed m. -/
theorem signed_sum_mean (h : SimpleWalk X μ) {m n b : ℕ} (a : ℕ) (B : ℝ)
    (s : Finset (List Tree)) (hf : ∀ f ∈ s, f.length = m)
    (he : ∀ f ∈ s, generation b f = []) (hn : ∀ f ∈ s, (contour f).length ≤ n) :
    (∑ f ∈ s, (forestLaw (treeLaw b) m f).toReal * capped B a f) ≤ 2 * meanLis X μ n := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  let T := s ×ˢ (univ : Finset (Fin m → Bool))
  let C := fun p : List Tree × (Fin m → Bool) => signedContour p.1 (List.ofFn p.2)
  let F := fun p => (cylinder (C p) X).indicator (fun _ => capped B a p.1)
  have hi (p) (_ : p ∈ T) : Integrable (F p) μ :=
    (integrable_const _).indicator (h.cylinder_meas _)
  have hdom (ω : Ω) : (∑ p ∈ T, F p ω) ≤ (lis n (sample X ω) : ℝ) + lis n (-sample X ω) := by
    simpa only [F, C, T, Set.indicator, cylinder, Set.mem_ofPred] using
      signed_sum a B s hf hn (sample X ω)
  obtain ⟨hp, hpair⟩ := h.integral_pair n
  have hle := (integral_mono (integrable_finsetSum _ hi) hp hdom).trans_eq hpair
  rw [integral_finsetSum _ hi, sum_product] at hle
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
  intro f hfs
  rw [← sign_average m ((forestLaw (treeLaw b) m f).toReal * capped B a f)]
  refine sum_congr rfl fun v _ => ?_
  have hlen : (List.ofFn v).length = f.length := by simp [hf f hfs]
  unfold F
  rw [integral_indicator_const _ (h.cylinder_meas _), smul_eq_mul,
    h.cylinder_mass _ (fun _ hz => signedContour_step hz)]
  dsimp only
  rw [signedContour_length hlen, ← forestLaw_contour_mass b m f (hf f hfs) (he f hfs)]
  ring

end KiwiLean.P5a.Forest
