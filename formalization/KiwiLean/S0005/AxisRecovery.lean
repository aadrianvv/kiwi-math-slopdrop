import KiwiLean.S0005.AxisL2

/-! S0005. One radial step in any dimension for a single observed
direction coordinate. Opposing high frequencies give the leading
occupation with weight 1−x² and a vanishing radial correction. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory Mode Filter Topology
set_option autoImplicit false

namespace Moments
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {g : Ω → Y} {o : Data Ω} {d : ℕ}

theorem see_D (d : ℕ) (i : Mode) (u : Recoverable μ g (o.U i))
    (v : Recoverable μ g (o.V i)) (w : Recoverable μ g (o.W i)) :
    Recoverable μ g (o.D d i) := by
  let a := ((order i * (2*(i.p:ℝ)+d):ℝ):ℂ) / 2
  let b := -((((d:ℝ)-1)*i.k:ℝ):ℂ) * Complex.I / 2
  let c := -(((i.k:ℝ)^2:ℝ):ℂ) / 2
  apply ((((Recoverable.const a).mul u).add ((Recoverable.const b).mul v)).add
    ((Recoverable.const c).mul w)).congr
  filter_upwards with ω
  unfold a b c Data.D lap
  ring

variable [IsProbabilityMeasure μ] (h : Moments μ o d)

theorem driftU_ae (i j : Mode) : ⇑(h.driftU i j) =ᵐ[μ]
    fun ω => ((order i*order j:ℝ):ℂ) * o.U (i.join j) ω := by
  filter_upwards [Lp.coeFn_smul ((order i*order j:ℝ):ℂ) (h.U2 (i.join j)),
    h.U2_ae (i.join j)] with ω a b
  rw [driftU,a,Pi.smul_apply,smul_eq_mul,b]

private theorem bracket_eq (i j : Mode) (hi : i.scale = (i.k:ℝ)) (hj : j.scale = -(j.k:ℝ))
    (u w : ℂ) : link i j u w =
      ((i.scale*j.scale:ℝ):ℂ)⁻¹ * (((order i * order j:ℝ):ℂ)*u) + w := by
  have e : (i.k:ℝ) * j.k = -(i.scale * j.scale) := by rw [hi,hj]; ring
  rw [link,grad,e,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_mul]
  have ni : (i.scale : ℂ) ≠ 0 := by exact_mod_cast i.scale_pos.ne'
  have nj : (j.scale : ℂ) ≠ 0 := by exact_mod_cast j.scale_pos.ne'
  field_simp
  ring

theorem see_pair (i j : Mode) (hi : i.scale = (i.k:ℝ)) (hj : j.scale = -(j.k:ℝ))
    (si : Recoverable μ g (o.D d i)) (sj : Recoverable μ g (o.D d j)) :
    Recoverable μ g (fun ω => o.W (i.join j) ω + h.R i j ω + h.E i j ω) := by
  let c : ℂ := ((i.scale*j.scale:ℝ):ℂ)⁻¹
  let u := (i.scale:ℂ)⁻¹
  let v := (j.scale:ℂ)⁻¹
  let e := (c • h.AA i.up j.up - u • h.AM i.up j - v • h.AM j.up i)
  apply ((Recoverable.const c).mul (si.mul sj)).congr
  filter_upwards [h.R_ae i j,h.AA_ae i.up j.up,h.AM_ae i.up j,h.AM_ae j.up i,
    h.driftU_ae i j,Lp.coeFn_add e (c • h.driftU i j),Lp.coeFn_smul c (h.driftU i j),
    Lp.coeFn_sub (c • h.AA i.up j.up - u • h.AM i.up j) (v • h.AM j.up i),
    Lp.coeFn_sub (c • h.AA i.up j.up) (u • h.AM i.up j),
    Lp.coeFn_smul c (h.AA i.up j.up),Lp.coeFn_smul u (h.AM i.up j),
    Lp.coeFn_smul v (h.AM j.up i)] with ω r aa a b m g1 g2 e1 e2 x y z
  change _ = _ + _ + (e + c • h.driftU i j) ω
  rw [g1,Pi.add_apply,g2]
  unfold e
  rw [e1,Pi.sub_apply,e2,Pi.sub_apply,x,y,z,r,Data.residual,Data.bracket,bracket_eq i j hi hj]
  simp only [Pi.smul_apply,smul_eq_mul,aa,a,b,m,c,u,v,Complex.ofReal_mul,Data.M]
  have ni : (i.scale : ℂ) ≠ 0 := by exact_mod_cast i.scale_pos.ne'
  have nj : (j.scale : ℂ) ≠ 0 := by exact_mod_cast j.scale_pos.ne'
  field_simp
  ring

include h in
theorem step (p : ℕ) (u : ∀ k, Recoverable μ g (o.U ⟨0,k⟩))
    (v : ∀ k, Recoverable μ g (o.V ⟨0,k⟩)) (w : ∀ k, Recoverable μ g (o.W ⟨0,k⟩))
    (s : ∀ k, Recoverable μ g (o.U ⟨p,k⟩)) (t : ∀ k, Recoverable μ g (o.V ⟨p,k⟩))
    (l : ∀ k, Recoverable μ g (o.W ⟨p,k⟩)) (k : ℤ) :
    Recoverable μ g (o.W ⟨p+1,k⟩) := by
  have a : ∀ n, (high k n).p = 0 := fun _ => rfl
  have b : ∀ n, (low p k n).p = p := fun _ => rfl
  refine Recoverable.average (fun n => h.R (high k n) (low p k n))
    (fun n => h.E (high k n) (low p k n)) (o.pairCost μ d 0 p 0 p)
    (fun n => h.R_bound _ _)
    (fun _ => h.R_decay _ _ a b (high_grows k) (low_grows p k))
    (h.E_decay a b (high_low p k) (high_grows k) (low_grows p k)) ?_
  intro n
  have g1 := see_D (o := o) d (high k n) (u _) (v _) (w _)
  have g2 := see_D (o := o) d (low p k n) (s _) (t _) (l _)
  have e := h.see_pair _ _ (high_scale k n).1 (low_scale p k n).1 g1 g2
  rw [high_low] at e
  exact e

end Moments
#print axioms Moments.step
end KiwiLean.S0005.Axis
