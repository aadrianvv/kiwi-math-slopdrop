module

public import KiwiLean.P16a.CrossLiftOrdinary
public import KiwiLean.P16a.CrossLiftTerminal

/-! Finite crossover construction for the original prime supports. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle Real
open scoped Nat.Prime

/-- Two thinning hypotheses suffice. The second applies only to the
small supports of at most two terminal edges of a packed object. -/
theorem cross_lift {A : Finset ℕ} {n t X M₀ M₁ : ℕ} {D : ℝ}
    (hA : A ⊆ Icc 1 n) (ha : A.card = π n+t) (hn : n ≤ X^3)
    (hm₀ : 0 < M₀) (hm₁ : 0 < M₁) (hd : 10^8 ≤ D)
    (hm : 10^10*(M₀+M₁) ≤ t) (hx : π (n/X^2) ≤ M₁/4)
    (ht : 10^7 ≤ t) (hl : log (2+(t:ℝ)/M₁) ≤ 10*D)
    (h₀ : CrossThin t X M₀ D (fun P => (∏ p ∈ P, p) ≤ n))
    (h₁ : CrossThin t X M₁ D (fun P => ∃ U V : Finset ℕ, P = U ∪ V ∧
      (∏ p ∈ U, p) ≤ n/(X+1) ∧ (∏ p ∈ V, p) ≤ n/(X+1))) :
    ∃ F ⊆ A, (F.biUnion Nat.primeFactors).card + min M₀ M₁/2 ≤ F.card ∧
      (F.card:ℝ) ≤ 10^18*((M₀:ℝ)+(1+(π n.sqrt:ℝ)/t)*M₁)*D := by
  have hd₀ : 0 ≤ D := by linarith
  let W := 10^18*((M₀:ℝ)+(1+(π n.sqrt:ℝ)/t)*M₁)*D
  have hp : 0 ≤ (1+(π n.sqrt:ℝ)/t)*M₁*D := by positivity
  have hp' : 0 ≤ (M₀:ℝ)*D := mul_nonneg (Nat.cast_pos.mpr hm₀).le hd₀
  have hw₀ : 2*(10^9*(M₀:ℝ)*D) ≤ W := by unfold W; linarith only [hp,hp']
  have hw₁ : 10^12*(1+(π n.sqrt:ℝ)/t)*M₁*D ≤ W := by unfold W; linarith only [hp,hp']
  rcases le_total n.sqrt X with hu|hu
  · obtain ⟨F,hF,hg,hs⟩ := CrossLift.small hA ha h₀ hu
    exact ⟨F,hF,by omega,hs.trans hw₀⟩
  rcases cross_split hA ha (s := t/4) (by omega) hu hn (by omega) with
    ⟨E,he,hc,hp⟩ | ⟨E,he,a,b,H,hv,hg,hc,ho⟩
  · have hq (i) (hi : i ∈ E) : (∏ p ∈ i.primeFactors, p) ≤ n :=
      (Nat.le_of_dvd (mem_Icc.mp (hA (he hi))).1 i.prod_primeFactors_dvd).trans
        (mem_Icc.mp (hA (he hi))).2
    obtain ⟨F,hF,hg,hs⟩ := h₀.apply E Nat.primeFactors (by omega) hp hq
    exact ⟨F,hF.trans he,by omega,hs.trans (by linarith only [hp',hw₀])⟩
  · have hcase : ∃ F ⊆ E, (F.biUnion Nat.primeFactors).card + M₁/2 ≤ F.card ∧
        (F.card:ℝ) ≤ 10^12*(1+(π n.sqrt:ℝ)/t)*M₁*D := by
      rcases ho with ho|ho
      · exact CrossLift.ordinary H hv hg ho ht hx hm₁ (by omega) hd₀ hl
      · exact CrossLift.terminal H hg hc ho ht hx h₁
    obtain ⟨F,hF,hg,hs⟩ := hcase
    exact ⟨F,hF.trans he,by omega,hs.trans hw₁⟩

end KiwiLean.P16a
