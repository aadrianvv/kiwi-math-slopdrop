import KiwiLean.P7a.Core
import KiwiLean.P7a.Deficit
import KiwiLean.P7a.Saturation
import KiwiLean.P7a.Product
import KiwiLean.P7a.Sharp
import KiwiLean.P7a.Tolerances

/-! The fixed-deficit lower bound by a finite threshold argument. -/
namespace KiwiLean.P7a
open Filter Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {X Y S R : Finset V} {c q K ε D C b n : ℝ} {k : ℕ}

private lemma force (s : Scale c q k K ε D C (size V) b)
    (H : Core G X Y S c) (cov : Covered G) (book : BookBound G b)
    (hm : size V^2/4 - c*size V ≤ edges G)
    (ret : Retained G X Y S R b ε D)
    (gap : C ≤ size V/2 - k*b - ((X.card:ℝ)-Y.card)/2) :
    (R.card:ℝ)*q = k+1 ∧ ∀ v ∈ R, ε * size V < degOn G v X := by
  obtain ⟨hM,hx⟩ := s.coarse H hm
  have hs := s.count H
  have hr := (Nat.cast_le.mpr (card_le_card ret.sub)).trans hs
  exact saturated H cov book ret hM s.Dgood s.eps s.npos hs s.one s.small
    s.bpos s.upper hx (s.gap H.total hs gap)
    (s.opt.cap s.next (s.refine_budget H hm book ret).1) s.tiny (s.sep R.card hr)

/-- First apply the membership count with rows in the smaller part. The
resulting identity r q = k+1 fixes the edge budget. If the opposite gap is
large too, every retained rectangle has two large sides and we can count
missing pairs with only a constant loss in each factor. -/
private theorem reduce_core (s : Scale c q k K ε D C (size V) b)
    (H : Core G X Y S c) (cov : Covered G) (book : BookBound G b)
    (hm : size V^2/4 - c*size V ≤ edges G) (hxy : (Y.card:ℝ) ≤ X.card) :
    ∃ r Δ M : ℝ, 0 ≤ Δ ∧ 0 ≤ M ∧ 0 ≤ r ∧ r*q = k+1 ∧
      M + Δ^2 ≤ (c-r*(1/2-q))*size V ∧
      (C ≤ size V/2 - k*b - Δ →
       (size V/2 + Δ - r*b/(k+1) - C) * (size V/2 - Δ - k*b - C) ≤ M) := by
  have hM := (s.coarse H hm).1
  obtain ⟨R,ret⟩ := retain S book hM s.Dgood
  obtain ⟨heq,hy⟩ := force s H.swap cov book hm ret.swap
    (by linarith only [s.first_gap,hxy])
  have hr : R.card ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero, zero_mul] at heq
    linarith only [heq,Nat.cast_nonneg (α:=ℝ) k]
  refine ⟨R.card, ((X.card:ℝ)-Y.card)/2, misses G X Y, by linarith only [hxy],
    misses_nonneg G X Y, Nat.cast_nonneg _, heq, (s.refine_budget H hm book ret).2 hr, ?_⟩
  intro gap
  have hx := (force s H cov book hm ret gap).2
  exact product_bound H cov book ret hM s.Dgood s.bpos (s.count H) s.Cbig hx hy gap

lemma correction_nonneg (c q : ℝ) (k : ℕ) : 0 ≤ correction c q k := by
  unfold correction
  split <;> positivity

/-- The lower estimate holds even at the edge threshold. -/
def WeakAttains (n : ℕ) (m b : ℝ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (H : SimpleGraph W) (_ : DecidableRel H.Adj),
    Fintype.card W = n ∧ Covered H ∧ m ≤ edges H ∧ BookBound H b

theorem fixed_lower (hc : 0 < c) (o : Optimal c q) (hk : 3 ≤ k)
    (hkq : (k:ℝ)*q ≤ 1) (hnq : 1 < ((k:ℝ)+1)*q) :
    ∃ H : ℝ, ∀ᶠ n : ℕ in atTop, ∀ b : ℝ,
      WeakAttains n ((n:ℝ)^2/4 - c*n) b →
      q*n/2 - correction c q k * Real.sqrt n - H ≤ b := by
  let K := 100*c+1
  have hK : 1 ≤ K := by unfold K; linarith
  obtain ⟨ε,D,he,hq,hD,hcut,htiny,hsep⟩ := tolerances k o.pos hK
  let C := K^2 + K + 2*K*D + k*D + D + 1 + 10^12*c
  have hC : 1 + 10^12*c ≤ C := by
    unfold C
    have := zero_le_one.trans hK
    have := zero_le_one.trans hD
    linarith only [sq_nonneg K, hK, hD, mul_pos (show 0 < K by linarith)
      (show 0 < D by linarith),mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) this]
  obtain ⟨H,hH,hs⟩ := sharp hc o.pos o.third hk hkq C (by linarith)
  refine ⟨H, ?_⟩
  filter_upwards [hs, large_enough K D (correction c q k) H o.pos he] with n hn hlarge
  intro b att
  obtain ⟨V,instF,instE,G,instG,hcard,cov,hm,hbook⟩ := att
  have heq : size V = (n:ℝ) := by simp [size,hcard]
  rw [← heq] at hlarge hm hn ⊢
  obtain ⟨hnpos,hl,hkd,hsq,hlo⟩ := hlarge
  by_contra! h
  let B := q*size V/2 - (correction c q k * Real.sqrt (size V) + H)
  have book : BookBound G B := fun x y hxy =>
    (hbook x y hxy).trans (show b ≤ B by unfold B; linarith only [h])
  have s : Scale c q k K ε D C (size V) B := by
    refine ⟨hc,o,hk,hkq,hnq,le_rfl,he,hD,hcut,htiny,hsep,?_,hnpos,hl,hkd,hsq,?_,?_⟩
    · unfold C; linarith only [hc]
    · unfold B; linarith only [hlo,mul_le_mul_of_nonneg_right hq hnpos.le]
    · unfold B; linarith only [hH, mul_nonneg (correction_nonneg c q k) (Real.sqrt_nonneg (size V))]
  have hgap : 10^12*c < size V - 6*B := by
    linarith only [s.hi, hC, hc, mul_le_mul_of_nonneg_right o.third hnpos.le]
  obtain ⟨A,A',S,hcore⟩ := exists_core G hnpos hc.le (by linarith only [hgap,s.bpos])
    hgap book cov hm
  have bad {X Y : Finset V} (core : Core G X Y S c) (hle : (Y.card:ℝ) ≤ X.card) : False := by
    obtain ⟨r,δ,M,hd,hM,hr,he',hub,hrow⟩ := reduce_core s core cov book hm hle
    exact hn r δ M B hd hM hr he' rfl hub hrow
  rcases le_total (A.card:ℝ) (A'.card:ℝ) with hle | hle
  · exact bad hcore.swap hle
  · exact bad hcore hle

#print axioms fixed_lower
end KiwiLean.P7a
