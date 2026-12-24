import KiwiLean.R411.NearRemainder
import KiwiLean.R411.NodeProducts
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The near region of the interpolation formula

On an open neighborhood before the first node, (7) uses the same
coefficients and one differentiable remainder. It suffices that both
weighted interval masses decrease as the left endpoint moves right.
-/

noncomputable section
namespace KiwiLean.R411.Nodes
open Filter Set Real
open scoped Topology

variable {m : ℕ} {u : Fin m → ℝ} {a r t K B L t₀ : ℝ} {Y w : ℝ → ℝ}

theorem derivative_bound {w' : ℝ} {U : Set ℝ} (mem : U ∈ 𝓝 t)
    (ht : t < B) (hB : B ≤ L) (hw : |w t| ≤ 1) (hd : HasDerivAt w w' t)
    (plus : AntitoneOn (fun x => (L-x)*(1+w x)) U)
    (minus : AntitoneOn (fun x => (L-x)*(1-w x)) U) :
    |w'| ≤ 2/(B-t) := by
  have hp := plus.derivWithin_nonpos (x := t)
  have hm := minus.derivWithin_nonpos (x := t)
  have h := (hasDerivAt_id' t).const_sub L
  erw [derivWithin_of_mem_nhds mem, (h.mul (hd.const_add 1)).deriv] at hp
  erw [derivWithin_of_mem_nhds mem, (h.mul (hd.const_sub 1)).deriv] at hm
  obtain ⟨hl,hu⟩ := abs_le.mp hw
  refine le_trans (b := 2/(L-t)) ?_
    (div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr ht) (by linarith))
  rw [le_div_iff₀ (by linarith)]
  rw [← abs_of_pos (show 0 < L-t by linarith), ← abs_mul, abs_le]
  constructor <;> linarith

/-- Fixed data for (7) in a neighborhood of a stationary point. -/
structure Interpolation (u : Fin m → ℝ) (K B r t : ℝ) (Y : ℝ → ℝ) where
  a : ℝ
  v : Fin m → ℝ
  w : ℝ → ℝ
  w' : ℝ
  L : ℝ
  U : Set ℝ
  mem : U ∈ 𝓝 t
  last : B ≤ L
  nodes : ∀ i, |v i| ≤ 1
  rem : |w t| ≤ 1
  diff : HasDerivAt w w' t
  plus : AntitoneOn (fun x => (L-x)*(1+w x)) U
  minus : AntitoneOn (fun x => (L-x)*(1-w x)) U
  formula : ∀ᶠ x in 𝓝 t, Y x = a*Q u x -
    x*(∑ i, Central.nodeWeight u K B i * v i * Central.deleted u i x) - x/r*Q u x*w x

theorem Interpolation.divided (H : Interpolation u K B r t Y) (hp : 0 < t)
    (hu : ∀ i, t < u i) :
    (fun x => Y x / Q u x) =ᶠ[𝓝 t]
      ratio u (fun i => Central.nodeWeight u K B i * H.v i) H.a r H.w := by
  have ev : ∀ᶠ x in 𝓝 t, ∀ i, x < u i :=
    eventually_all.mpr fun i => eventually_lt_nhds (hu i)
  filter_upwards [H.formula,ev,eventually_gt_nhds hp] with x h small xpos
  have qp := positive xpos.le small
  have split (i : Fin m) : Central.deleted u i x = Q u x * (u i/(u i-x)) := by
    have d := sub_pos.mpr (small i)
    have up := xpos.trans (small i)
    change _ = Central.Q u x * _
    rw [Central.node_split u i]
    field_simp
  rw [h, ratio,div_eq_iff qp.ne']
  simp_rw [split]
  rw [sub_mul,sub_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · ring


theorem Interpolation.near_bound (H : Interpolation u K B r t Y) (j : Fin m)
    (least : ∀ i, u j ≤ u i) (mean : ∑ i, u i = (m:ℝ)*B)
    (count : 2 ≤ m) (kp : 0 ≤ K) (rp : 0 < r)
    (hs : 0 ≤ t₀) (st : t₀ ≤ t) (ht : 0 < t) (small : t < B)
    (hu : ∀ i, t < u i) (up : ∀ i, u i ≤ 2*B) (hy : HasDerivAt Y 0 t) :
    |Y t| ≤ 2/(2*K+1) * exp (-(psi u 0 - 1/u j)*t₀) +
      min ((B+t₀)/(B-t₀)*exp (-psi u 0*t₀)/(r*psi u 0))
        ((B+t₀)*(1-t₀/B)^m/(r*m)) := by
  have Bp := ht.trans small
  have mean' : ∑ i, u i = Fintype.card (Fin m) * B := by simpa
  have count' : 2 ≤ Fintype.card (Fin m) := by simpa
  have coeff (i : Fin m) : |Central.nodeWeight u K B i * H.v i| ≤ 2/(2*K+1)/u i := by
    have ui := ht.trans (hu i)
    have ud := (div_le_iff₀ Bp).mpr (up i)
    have node : 0 ≤ Central.nodeWeight u K B i :=
      div_nonneg (sub_nonneg.mpr ud) (by positivity)
    rw [abs_mul,abs_of_nonneg node]
    apply (mul_le_of_le_one_right node (H.nodes i)).trans
    unfold Central.nodeWeight
    calc
      _ ≤ 2 / ((2*K+1)*u i) := div_le_div_of_nonneg_right
        (sub_le_self _ (by positivity)) (by positivity)
      _ = _ := by field_simp
  have wd := derivative_bound H.mem small H.last H.rem H.diff H.plus H.minus
  apply stationary_bound j least hs st hu (by positivity) coeff hy H.diff (H.divided ht hu)
  have pp : 0 ≤ psi u t :=
    Finset.sum_nonneg fun i _ => one_div_nonneg.mpr (sub_nonneg.mpr (hu i).le)
  rw [min_mul_of_nonneg _ _ pp]
  exact le_min (residual_exp mean' count' hs st hu small rp H.rem wd)
    (by simpa using residual_power mean' count' hs st hu small rp H.rem wd)

#print axioms derivative_bound
#print axioms Interpolation.near_bound
end KiwiLean.R411.Nodes
