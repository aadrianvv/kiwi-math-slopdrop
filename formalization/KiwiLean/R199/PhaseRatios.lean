import KiwiLean.R199.PhasePopulation
import KiwiLean.R199.SynchronizedWindows

/-!
# Comparing phase ratios across independent scales

A representation of y has two dense populations at scales X/a and
X/b, where a and b are respectively near yR and R. A second pair
may use a completely different scale R'. We restrict the first
pair to multiples of one prime near R'S and the second to multiples
of one prime near RS. This places like populations on comparable
scales; both prime phases then disappear on taking ratios.
-/

namespace KiwiLean.R199.PhaseRatios

open Finset PrimeWindows
noncomputable section

structure Valid (f : Phase) (X t a : ℝ) (u : ℂ) : Prop where
  positive : 0 < a
  unit : ‖u‖ = 1
  dense : DenseAt f (X/a) u t (37/200)

def Represents (f : Phase) (X t H y : ℝ) (z : ℂ) : Prop :=
  ∃ (R a b : ℝ) (u v : ℂ), 1 ≤ R ∧ R ≤ H ∧
    y*R ≤ a ∧ a ≤ 101/50*(y*R) ∧ R ≤ b ∧ b ≤ 101/50*R ∧
    Valid f X t a u ∧ Valid f X t b v ∧ z = u/v

private theorem close_fraction {u v u' v' : ℂ} {t : ℝ}
    (hu' : ‖u'‖ = 1) (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1)
    (num : ‖u-u'‖ ≤ 2*t) (den : ‖v-v'‖ ≤ 2*t) : ‖u/v-u'/v'‖ ≤ 4*t := by
  have vn := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv]; exact one_ne_zero)
  have vn' := norm_ne_zero_iff.mp (show ‖v'‖ ≠ 0 by rw [hv']; exact one_ne_zero)
  have eq : u*v' - v*u' = (u-u')*v' - (v-v')*u' := by ring
  rw [div_sub_div _ _ vn vn', norm_div, norm_mul, hv, hv', one_mul, div_one, eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hv', hu']
  linarith

private theorem two_windows {a b p q u v S T U : ℝ}
    (blo : 0 < b) (plo : 0 < p)
    (ahi : a ≤ 101/50 * (u*S))
    (bl : v*T ≤ b)
    (ph : p ≤ 101/50 * (T*U))
    (ql : S*U ≤ q)
    (sp : 0 < S) (tp : 0 < T) (up : 0 < U)
    (u0 : 0 < u) (v0 : 0 < v) (near : u ≤ 101/100*v) :
    a*p ≤ 21/5*(b*q) := by
  calc
    _ ≤ 101/50*(u*S) * (101/50*(T*U)) := mul_le_mul ahi ph plo.le (by positivity)
    _ = (101/50)^2 * u * (S*T*U) := by ring
    _ ≤ 21/5 * v * (S*T*U) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 21/5*((v*T)*(S*U)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul bl ql (by positivity) blo.le) (by norm_num)

private theorem paired_scale {a p y R T S H W X : ℝ}
    (pp : 0 < p)
    (ahi : a ≤ 101/50*(y*R)) (ph : p ≤ 101/50*(T*S))
    (yh : y ≤ H) (rp : 0 < R) (rh : R ≤ H)
    (th : T ≤ H) (sp : 0 < S) (sh : S ≤ W)
    (scale : 500*H^3*W ≤ X) : 100*(a*p) ≤ X := by
  have hp := rp.trans_le rh
  have wp := sp.trans_le sh
  refine le_trans ?_ scale
  calc
    _ ≤ 100 * (101/50*(H*H) * (101/50*(H*W))) := by
      have l := ahi.trans (mul_le_mul_of_nonneg_left (mul_le_mul yh rh rp.le hp.le) (by norm_num))
      have r := ph.trans (mul_le_mul_of_nonneg_left (mul_le_mul th sh sp.le hp.le) (by norm_num))
      exact mul_le_mul_of_nonneg_left (mul_le_mul l r pp.le (by positivity)) (by norm_num)
    _ = (100*(101/50)^2) * (H^3*W) := by ring
    _ ≤ _ := by rw [mul_assoc 500]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private theorem probe {f : Phase} {X t a : ℝ} {u : ℂ}
    (data : Valid f X t a u) (xp : 0 < X) :
    ∃ B : Finset ℕ, mass B ≤ 120000 ∧
      ∀ p : ℕ, p.Prime → p ∉ B → 100*(a*p) ≤ X →
        DenseAt f (X/(a*p)) (u*f.value p) t (19/100) := by
  obtain ⟨B, bound, ok⟩ := data.dense.restrict (div_pos xp data.positive)
  refine ⟨B, bound, ?_⟩
  intro p prime out low
  have le : (p:ℝ) ≤ X/a := (le_div_iff₀ data.positive).mpr (by nlinarith [data.positive])
  have d := ok p prime le out
  rw [div_div, show (37:ℝ)/200 + 1/200 = 19/100 by norm_num] at d
  exact d

private theorem close_scales {f : Phase} {X t a b : ℝ} {u v : ℂ}
    (xp : 0 < X) (ap : 0 < a) (bp : 0 < b)
    (ha : DenseAt f (X/a) u t (19/100)) (hb : DenseAt f (X/b) v t (19/100))
    (bigA : 100*a ≤ X) (bigB : 100*b ≤ X)
    (near : a ≤ 21/5*b) (near' : b ≤ 21/5*a) : ‖u-v‖ ≤ 2*t := by
  apply DenseAt.close ha hb ((le_div_iff₀ ap).mpr bigA) ((le_div_iff₀ bp).mpr bigB)
  · rw [← mul_div_assoc, div_le_div_iff₀ ap bp]
    linarith [mul_le_mul_of_nonneg_left near' xp.le]
  · rw [← mul_div_assoc, div_le_div_iff₀ bp ap]
    linarith [mul_le_mul_of_nonneg_left near xp.le]

theorem mass_union_le (P Q : Finset ℕ) : mass (P ∪ Q) ≤ mass P + mass Q := by
  have eq : mass (P ∪ Q) + mass (P ∩ Q) = mass P + mass Q := sum_union_inter
  have ge := mass_nonneg (P ∩ Q)
  unfold mass at *
  linarith

theorem adjacent {f : Phase} {X t y z : ℝ} {K J : ℕ} {u v : ℂ}
    (xp : 0 < X) (first : Represents f X t (3^J) y u)
    (second : Represents f X t (3^J) z v)
    (ylo : 1 ≤ y) (yhi : y ≤ 3^J) (zlo : 1 ≤ z) (zhi : z ≤ 3^J)
    (near : y ≤ 101/100*z) (near' : z ≤ 101/100*y)
    (windows : Synchronized K J)
    (scale : 500*((3:ℝ)^J)^3*3^(K*J) ≤ X) :
    ‖u-v‖ ≤ 4*t := by
  obtain ⟨R,a,b,l,m,rlo,rhi,al,ah,bl,bh,da,db,rfl⟩ := first
  obtain ⟨S,c,d,k,n,slo,shi,cl,ch,dl,dh,dc,dd,rfl⟩ := second
  obtain ⟨A,ma,ga⟩ := probe da xp
  obtain ⟨B,mb,gb⟩ := probe db xp
  obtain ⟨C,mc,gc⟩ := probe dc xp
  obtain ⟨D,md,gd⟩ := probe dd xp
  have ab : mass (A ∪ B) ≤ 240000 := (mass_union_le _ _).trans (by linarith)
  have cd : mass (C ∪ D) ≤ 240000 := (mass_union_le _ _).trans (by linarith)
  obtain ⟨U,p,q,ulo,uhi,hp,hq,op,oq,pl,ph,ql,qh⟩ :=
    windows S R slo shi rlo rhi _ _ ab cd
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have y0 := zero_lt_one.trans_le ylo
  have z0 := zero_lt_one.trans_le zlo
  have rp := zero_lt_one.trans_le rlo
  have sp := zero_lt_one.trans_le slo
  have up := zero_lt_one.trans_le ulo
  have sh : (1:ℝ) ≤ 3^J := one_le_pow₀ (by norm_num)
  have ah' : a ≤ 101/50*(y*R) := ah
  have ch' : c ≤ 101/50*(z*S) := ch
  have bh' : b ≤ 101/50*(1*R) := by rwa [one_mul]
  have dh' : d ≤ 101/50*(1*S) := by rwa [one_mul]
  have bl' : 1*R ≤ b := by rwa [one_mul]
  have dl' : 1*S ≤ d := by rwa [one_mul]
  have sa := paired_scale pp ah' ph yhi rp rhi shi up uhi scale
  have sb := paired_scale pp bh' ph sh rp rhi shi up uhi scale
  have sc := paired_scale qp ch' qh zhi sp shi rhi up uhi scale
  have sd := paired_scale qp dh' qh sh sp shi rhi up uhi scale
  have ac := close_scales xp (mul_pos da.positive pp) (mul_pos dc.positive qp)
    (ga p hp (fun h => op (mem_union_left _ h)) sa)
    (gc q hq (fun h => oq (mem_union_left _ h)) sc) sa sc
    (two_windows dc.positive pp ah' cl ph ql rp sp up y0 z0 near)
    (two_windows da.positive qp ch' al qh pl sp rp up z0 y0 near')
  have bd := close_scales xp (mul_pos db.positive pp) (mul_pos dd.positive qp)
    (gb p hp (fun h => op (mem_union_right _ h)) sb)
    (gd q hq (fun h => oq (mem_union_right _ h)) sd) sb sd
    (two_windows dd.positive pp bh' dl' ph ql rp sp up zero_lt_one zero_lt_one (by norm_num))
    (two_windows db.positive qp dh' bl' qh pl sp rp up zero_lt_one zero_lt_one (by norm_num))
  have lift := close_fraction (by rw [norm_mul, dc.unit, f.unit, one_mul])
    (by rw [norm_mul, db.unit, f.unit, one_mul])
    (by rw [norm_mul, dd.unit, f.unit, one_mul]) ac bd
  have fn (x : ℕ) : f.value x ≠ 0 := norm_ne_zero_iff.mp (by rw [f.unit]; exact one_ne_zero)
  rwa [mul_div_mul_right _ _ (fn p), mul_div_mul_right _ _ (fn q)] at lift

end
end KiwiLean.R199.PhaseRatios
