import KiwiLean.P5a.RecordFair
import KiwiLean.P5a.SimpleParameters

/-! Galton–Watson forest lower bound directly for finite fair words. -/
namespace KiwiLean.P5a.Replay
open Finset Forest Forest.Spread Filter Real MeasureTheory
open scoped Classical
noncomputable section

def packed (a B n : ℕ) := av n (fun w ↦ (pack B a w:ℝ))

theorem finite_signed {m n b : ℕ} (a B : ℕ) (s : Finset (List Tree))
    (hf : ∀ f ∈ s, f.length = m) (he : ∀ f ∈ s, generation b f = [])
    (hn : ∀ f ∈ s, (contour f).length ≤ n) :
    (∑ f ∈ s, (forestLaw (treeLaw b) m f).toReal * (best B a f : ℝ)) ≤
      2 * packed a B n := by
  let T := s ×ˢ (univ : Finset (Fin m → Bool))
  let C := fun p : List Tree × (Fin m → Bool) => signedContour p.1 (List.ofFn p.2)
  let F (p : List Tree × (Fin m → Bool)) (w : Word) :=
    (best B a p.1 : ℝ) * bit ((List.range (C p).length).map (signAt w) = C p)
  have hdom (w : Word) (hw : w.length = n) :
      (∑ p ∈ T, F p w) ≤ (pack B a w:ℝ) + pack B a (mirror w) := by
    have hh := signed_pairs a B s hf hn (signAt w)
      (y := (pack B a w:ℝ) + pack B a (mirror w))
      (fun _ _ hu hv ↦ add_le_add (Nat.cast_le.mpr (le_pack hw (fun _ _ ↦ rfl) hu))
        (Nat.cast_le.mpr (le_pack (w := mirror w) (by simp [mirror,hw])
          (fun i hi ↦ mirror_flip (by omega)) hv)))
    simpa only [T,F,C,bit,mul_ite,mul_one,mul_zero] using hh
  have hh := av_le (n := n) (f := fun w ↦ ∑ p ∈ T, F p w)
    (g := fun w ↦ (pack B a w:ℝ) + pack B a (mirror w)) hdom
  rw [av_sum n T F,av_add,av_mirror n (fun w ↦ (pack B a w:ℝ)),← two_mul] at hh
  unfold T at hh
  rw [sum_product] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro f hfs
  rw [← sign_average m ((forestLaw (treeLaw b) m f).toReal * (best B a f : ℝ))]
  refine sum_congr rfl fun v _ ↦ ?_
  have hlen : (List.ofFn v).length = f.length := by simp [hf f hfs]
  have hl : (C (f,v)).length ≤ n := by
    unfold C
    rw [signedContour_length hlen]
    exact hn _ hfs
  have hc := cylinder_price (C (f,v)) hl (fun _ hz ↦ signedContour_step hz)
  unfold prob at hc
  unfold F
  rw [av_mul,hc]
  unfold C
  rw [signedContour_length hlen,← forestLaw_contour_mass b m f (hf f hfs) (he f hfs)]
  ring

theorem finite_compare (a b m B : ℕ) {n : ℕ} (hn : 0 < n) :
    packedMean B a m ≤ 2*packed a B n + (B:ℝ)*a *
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
  have ht := finite_signed (m := m) (n := n) (b := a+b) a B (s.filter (· ∈ G))
    (fun f hf ↦ forestLaw_length (hs f (mem_filter.mp hf).1))
    (fun _ hf ↦ (mem_filter.mp hf).2.1) (fun _ hf ↦ (mem_filter.mp hf).2.2)
  rw [sum_filter] at ht
  simpa only [Set.indicator,mul_ite,mul_zero] using ht

theorem finite_growth :
    ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∀ᶠ h : ℕ in atTop,
      ∀ B : ℕ, 2 ≤ B → 2 * (log ((2:ℝ)^h)) ^ (3/2:ℝ) ≤ B →
        (B:ℝ) ≤ 4 * (log ((2:ℝ)^h)) ^ (3/2:ℝ) →
        c * (2:ℝ)^h * B ≤ packed (2^h) B (L*(2^h)^2) := by
  obtain ⟨b,_,c,hc,hg⟩ := packed_growth
  obtain ⟨J,L,hL,hp⟩ := simple_parameters b (show 0 < c/2 by positivity)
  refine ⟨L,c/16,hL,by positivity,?_⟩
  filter_upwards [hg] with h hh
  intro B hB hm hu
  have hcmp := finite_compare (2^h) (J*2^h) (b*2^h) B (n := L*(2^h)^2) (by positivity)
  have herr := mul_le_mul_of_nonneg_left (hp (2^h) (by positivity))
    (show 0 ≤ (B:ℝ)*((2^h:ℕ):ℝ) by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hcmp herr
  linarith only [hcmp,herr,hh B hB hm,mul_le_mul_of_nonneg_right hu
    (show 0 ≤ (2:ℝ)^h*c by positivity)]

#print axioms finite_growth
end
end KiwiLean.P5a.Replay
