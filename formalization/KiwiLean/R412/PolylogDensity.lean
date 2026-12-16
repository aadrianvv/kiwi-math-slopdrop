import KiwiLean.R412.PolylogClock

/-!
# R412: the cost of the observed bands

The wrap count includes *all* scales and both orientations. The largest
degree comes from the bump cost times the number of clock scales.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R412.Routing
open Bump Perturbation
variable {X J I E : Type*} {B L : Type} [Fintype X]
  (R : Scheme X J I B L E) {h : ℕ}

namespace Polylog

def center (h : ℕ) : ℝ := 1000000 * (h:ℝ)
def score (h : ℕ) : ℝ := 10 * center h * part h
def sep (h : ℕ) : ℝ := 100 * (h:ℝ)^2 * (1+score h)
def profile (h : ℕ) : ℝ := ((h:ℝ)*2)*(18000000 * center h * h * invE h)
def wrap (h : ℕ) : ℝ := (part h * ((h:ℝ)*2))*(200*invE h)
def density (h : ℕ) : ℝ := wrap h + (2 * center h * h + 200 * (h:ℝ)) *
  max (20 * scale h) (part h * (profile h + bump h))

lemma center_bound (hΔ : R.Δ ≤ h) :
    Bound (Fintype.card X) ((1000000:ℝ)*R.Δ) (center h) 0 :=
  (Bound.fixed _ (by norm_num : (0:ℝ) ≤ 1000000)).mul (Bound.nat _ hΔ)

lemma score_bound (hb : R.b ≤ h) (hΔ : R.Δ ≤ h) :
    Bound (Fintype.card X) R.T₀ (score h) 1 :=
  ((Bound.fixed _ (by norm_num : (0:ℝ) ≤ 10)).mul (center_bound R hΔ)).mul (width_bound hb)

lemma sep_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) (hΔ : R.Δ ≤ h) :
    Bound (Fintype.card X) (separationFactor R.b R.T₀) (sep h) 1 :=
  ((Bound.fixed _ (by norm_num : (0:ℝ) ≤ 100)).mul ((Bound.nat _ hb).pow 2)).mul
    (((Bound.fixed _ zero_le_one).raise hn (show 0 ≤ 1 by decide)).add (score_bound R hb hΔ))

lemma count_bound (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h) :
    Bound (Fintype.card X) ((R.N:ℝ)+1) (part h) 1 := by
  refine (width_bound hb).mono (by positivity) ?_
  exact_mod_cast (show R.N+1 ≤ partitionCount R.b (Fintype.card X) from
    Adaptive.ScaleTable.count R.b (by omega))

lemma group_bound [Fintype E] (n : ℕ) (he : Fintype.card E ≤ h) :
    Bound n (Fintype.card (Charts.Group E)) ((h:ℝ)*2) 0 := by
  refine ((Bound.nat n he).mul (Bound.fixed _ (by norm_num : (0:ℝ) ≤ 2))).change ?_
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]

lemma density_bound [Fintype E] (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) :
    Bound (Fintype.card X) R.densityFactor (density h) 20 := by
  let n := Fintype.card X
  have hm : Bound n R.M (part h) 1 := width_bound hb
  have hd := Bound.nat n hb
  have hi := invE_bound hm hd
  have hg := group_bound n he
  have hc := center_bound R hΔ
  have hl := count_bound R hn hb
  have hp := hg.mul ((((Bound.fixed n (by norm_num : (0:ℝ) ≤ 18000000)).mul hc).mul hd).div hi)
  have hk : Bound n (Fintype.card (Fin (R.N+1) × Charts.Group E)) (part h * ((h:ℝ)*2)) 1 := by
    refine (hl.mul hg).change ?_
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hw := hk.mul ((Bound.fixed n (by norm_num : (0:ℝ) ≤ 200)).div hi)
  have hf := (((Bound.fixed n (by norm_num : (0:ℝ) ≤ 2)).mul hc).mul hd).add
    ((Bound.fixed n (by norm_num : (0:ℝ) ≤ 200)).mul (Bound.nat n hΔ))
  have hs := (Bound.fixed n (by norm_num : (0:ℝ) ≤ 20)).mul (scale_bound hm hd)
  have hu := hl.mul ((hp.raise hn (show 1 ≤ 19 by decide)).add (bump_bound hm hd hn))
  exact (hw.raise hn (show 2 ≤ 20 by decide)).add
    (hf.mul ((hs.raise hn (show 15 ≤ 20 by decide)).sup hu))

end Polylog

namespace Scheme
open Polylog

theorem T₀_polylog (hb : R.b ≤ h) (hΔ : R.Δ ≤ h) :
    R.T₀ ≤ score h * (levels (Fintype.card X):ℝ) := by
  simpa only [pow_one] using (score_bound R hb hΔ).le

theorem densityFactor_polylog [Fintype E] (hn : 2 ≤ Fintype.card X) (hb : R.b ≤ h)
    (hΔ : R.Δ ≤ h) (he : Fintype.card E ≤ h) :
    R.densityFactor ≤ density h * (levels (Fintype.card X):ℝ)^20 :=
  (density_bound R hn hb hΔ he).le

#print axioms T₀_polylog
#print axioms densityFactor_polylog
end Scheme
end KiwiLean.R412.Routing
