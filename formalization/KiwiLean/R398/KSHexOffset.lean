import KiwiLean.R398.KSHexRoads

/-!
# An auxiliary offset that avoids a short chart neighborhood

Join two distant marks through zero by two radial legs. On each
leg the distance from the prescribed boundary point is at least
half its endpoint distance. Thus the closed tile shadow is still
disjoint from the smaller patch even for non-smooth boundaries.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

variable {V S : Set Site} {p q : Site} {m n : Mid}
variable {D : Pointed V} {t h : ℝ}

def along (D : Pointed V) (a s : ℝ) := (s:ℂ)*(D.d * direction a)

def leg (D : Pointed V) (a : ℝ) := (D.map ∘ along D a) '' Icc (0:ℝ) 1

theorem along_in (D : Pointed V) (a : ℝ) : MapsTo (along D a) (Icc 0 1) (closedBall 0 1) := by
  intro s hs
  rw [mem_closedBall,dist_zero_right,along,norm_mul,norm_mul,D.unit,unit,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1,one_mul,mul_one]
  exact hs.2

theorem leg_closed (D : Pointed V) (a : ℝ) : leg D a ⊆ closure (tileRegion V) :=
  image_subset_iff.mpr fun _ h => D.toDiskMap.map_closure (along_in D a h)

theorem leg_conn (D : Pointed V) (a : ℝ) : IsPreconnected (leg D a) := by
  have cont : ContinuousOn D.map (closedBall 0 1) := by
    rw [← closure_ball _ one_ne_zero];exact D.regular.2
  exact isPreconnected_Icc.image _
    (cont.comp (by unfold along;fun_prop) (along_in D a))

theorem leg_junction (D : Pointed V) (a : ℝ) : (0:ℂ) ∈ leg D a :=
  ⟨0,left_mem_Icc.mpr zero_le_one,by simp [along,D.zero]⟩

theorem leg_end (D : Pointed V) (a : ℝ) : D.edge a ∈ leg D a :=
  ⟨1,right_mem_Icc.mpr zero_le_one,by simp [along,Pointed.edge]⟩

theorem leg_distant {a : ℝ} (far : 1/8 ≤ dist (direction a) (direction t))
    {z : ℂ} (hz : z ∈ leg D a) : 1/16 ≤ dist (D.relative z) (direction t) := by
  obtain ⟨s,hs,rfl⟩ := hz
  have eq : D.relative ((D.map ∘ along D a) s) = (s:ℂ)*direction a := by
    rw [Pointed.relative,Function.comp_apply,D.left (along_in D a hs),along,
      mul_left_comm (s:ℂ),inv_mul_cancel_left₀ D.nz]
  have low := SC.radial_le ((s:ℂ)*direction a) t
  rw [norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1] at low
  have span : dist (direction a) ((s:ℂ)*direction a) = 1-s := by
    rw [dist_eq_norm,← one_sub_mul,norm_mul,unit,mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  rw [eq]
  linarith only [low,span,far,dist_triangle (direction a) ((s:ℂ)*direction a) (direction t)]

theorem remote_probe (D : Pointed V) (hm : Active V m) (hn : Active V n)
    {a b : ℝ} (first : point m = D.edge a) (second : point n = D.edge b)
    (fa : 1/8 ≤ dist (direction a) (direction t)) (fb : 1/8 ≤ dist (direction b) (direction t))
    (small : localError tileConstant holder V ≤ 1/1000) :
    ∃ Q : Probe (graph V) (middleVertex hm) (middleVertex hn),
      ∀ v ∈ Q.sites, ∀ x ∈ V, Touches v x → 1/20 < SC.chartCoord D t x := by
  have sub := union_subset (leg_closed D a) (leg_closed D b)
  have conn := IsPreconnected.union 0 (leg_junction D a) (leg_junction D b)
    (leg_conn D a) (leg_conn D b)
  obtain ⟨Q,hq⟩ := shadow_probe hm hn sub conn
    (Or.inl (first.symm ▸ leg_end D a)) (Or.inr (second.symm ▸ leg_end D b))
  refine ⟨Q,?_⟩
  intro v hv x hx touch
  obtain ⟨z,hz,cmp⟩ := touch.projected hx (hq hv) D t
  have far := hz.elim (leg_distant fa) (leg_distant fb)
  linarith only [far,(abs_le.mp cmp).1,small]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
