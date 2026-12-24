module

public import KiwiLean.P6a.GraphRates

/-! Uniform statements about graphs close to the upper volume rate. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Real

def NearVolume (h : ℝ → ℝ) (p : ℝ)
    (P : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], Prop) : Prop :=
  ∃ δ > 0, ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], N ≤ Fintype.card V → density G ≤ p+δ →
    exp ((Fintype.card V:ℝ)*(-h p-δ)) ≤ gridVolume G → P G

variable {h : ℝ → ℝ} {p ε : ℝ}
  {P Q : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj], Prop}

lemma NearVolume.and (hP : NearVolume h p P) (hQ : NearVolume h p Q) :
    NearVolume h p (fun G => P G ∧ Q G) := by
  obtain ⟨d,hd,N,hN⟩ := hP
  obtain ⟨e,he,M,hM⟩ := hQ
  refine ⟨min d e, lt_min hd he, max N M, ?_⟩
  intro V _ _ _ G _ hn hg hv
  obtain ⟨hn,hm⟩ := max_le_iff.mp hn
  have sm {x : ℝ} (hx : min d e ≤ x) :
      exp ((Fintype.card V:ℝ)*(-h p-x)) ≤ gridVolume G :=
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hx _)
      (Nat.cast_nonneg _))).trans hv
  exact ⟨hN V G hn (hg.trans (add_le_add_right (min_le_left _ _) _)) (sm (min_le_left _ _)),
    hM V G hm (hg.trans (add_le_add_right (min_le_right _ _) _)) (sm (min_le_right _ _))⟩

lemma NearVolume.imp (hP : NearVolume h p P)
    (f : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj], P G → Q G) :
    NearVolume h p Q := by
  obtain ⟨d,hd,N,hN⟩ := hP
  exact ⟨d,hd,N,fun V _ _ _ G _ hn hg hv => f V G (hN V G hn hg hv)⟩

theorem density_stability (H : Scalar.Profile h) (hp : 0 < p) (hp' : p < 1)
    (he : 0 < ε) : NearVolume h p (fun G => |density G - p| ≤ ε) := by
  obtain ⟨q,hq,hq'⟩ := exists_between (max_lt hp (sub_lt_self p he))
  obtain ⟨hq₀,hqe⟩ := max_lt_iff.mp hq
  have hh := H.strictAnti ⟨hq₀,(hq'.trans hp').le⟩ ⟨hp,hp'.le⟩ hq'
  let a := (h q-h p)/3
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨d,hd,N,hN⟩ := graph_rates H hq₀ (hq'.trans hp') ha
  refine ⟨min ε a,lt_min he ha,N,?_⟩
  intro V _ _ _ G _ hn hg hv
  refine abs_le.mpr ⟨?_,by linarith [min_le_left ε a]⟩
  by_contra! hbad
  have hu := (hN V G hn (by linarith)).1
  have := (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card V by positivity)).mp
    (exp_le_exp.mp (hv.trans hu))
  have hm := min_le_right ε a
  unfold a at *
  linarith

end KiwiLean.P6a
