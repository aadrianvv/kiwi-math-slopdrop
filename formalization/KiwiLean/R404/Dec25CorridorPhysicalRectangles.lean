import KiwiLean.R404.Dec25CorridorPairPortBudget
import KiwiLean.R404.Dec25CorridorWallScales

/-! Joint same-configuration boundary regularity for any two bounded,
macroscopically separated moving rectangular ports inside a moving
rectangular leaf. No positive interior, generic position, monotonicity
of the rounding, or distance to the domain wall is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory Shore KiwiLean.R398.Arm
open KiwiLean.R404.GPSRoom
open scoped Classical Topology

def Rect.smallAt (P:Rect)(R C:ℝ):Prop:=
 ((P.xhi:ℝ)-P.xlo)/R<C ∧ ((P.yhi:ℝ)-P.ylo)/R<C

private theorem span_price (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (A m:ℕ)(hm:0<m):
    ∀ᶠ n in atTop,∀B:Rect,B.xlo≤B.xhi → B.ylo≤B.yhi → B.smallAt (R n) ((A:ℝ)-1) →
      B.fits (A*m) (cellsAt (R n) (1/(m:ℝ))):=by
  have mp:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  have l:= (cellsAt_scaled R rp inf (p:=1/(m:ℝ)) (by positivity)).const_mul ((A*m:ℕ):ℝ)
  have eq:((A*m:ℕ):ℝ)*(1/(m:ℝ))=A:=by push_cast;field_simp
  rw [eq] at l
  filter_upwards [l.eventually_const_lt (show (A:ℝ)-1<A by linarith)] with n broad B bx by' bounds
  dsimp only [Rect.smallAt] at bounds
  have w:=bounds.1.trans broad
  have h:=bounds.2.trans broad
  rw [←mul_div_assoc] at w h
  have x:B.xhi-B.xlo<((A*m*cellsAt (R n) (1/(m:ℝ)):ℕ):ℤ):=by
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp w
  have y:B.yhi-B.ylo<((A*m*cellsAt (R n) (1/(m:ℝ)):ℕ):ℤ):=by
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp h
  exact ⟨bx,by',by omega,by omega⟩

theorem physical_rectangle_ports (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (A:ℕ){b ε:ℝ}(bp:0 < b)(ep:0 < ε):
    ∀ᶠ m:ℕ in atTop,∀ᶠ n:ℕ in atTop,
      let r:=cellsAt (R n) (1/(m:ℝ))
      ∀D P Q:Rect,P.inside D→Q.inside D→P.xlo≤P.xhi→P.ylo≤P.yhi→Q.xlo≤Q.xhi→Q.ylo≤Q.yhi→
      P.smallAt (R n) ((A:ℝ)-1)→Q.smallAt (R n) ((A:ℝ)-1)→
      (∀a∈P.sites,∀z∈Q.sites,2*b<(latticeDist a z:ℝ)/R n) →
      (siteLaw critical).real {u | ∃c:Bool,
        ¬(across (D.sites∩{z|u z=c}) (P.grow r).sites (Q.grow r).sites ↔
          across (D.sites∩{z|u z=c}) P.sites Q.sites)} < ε:=by
  have ep':0<ε/8:=by linarith
  obtain ⟨M,_,z⟩:=rectangle_pair_budget (β:=ε/8/8) (by linarith)
  obtain ⟨τ,α,tp,_,ap,geom⟩:=choose_wall_scales A ep' bp M
  obtain ⟨K,N,_,_,side⟩:=z ap
  have inv:Tendsto (fun m:ℕ=>(m:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have tend:Tendsto (fun m:ℕ=>1/(m:ℝ)) atTop (𝓝 0):=by simpa only [one_div] using inv
  filter_upwards [geom K,eventually_gt_atTop (0:ℕ),tend.eventually_lt_const bp] with m h hm db
  have d:0<1/(m:ℝ):=by positivity
  filter_upwards [side_integer_budget R rp inf d tp bp K N M (A*m) h.1 h.2.1 h.2.2,
    span_price R rp inf A m hm] with n good fit
  dsimp only
  intro D P Q pin qin px py qx qy ps qs far
  let r:=cellsAt (R n) (1/(m:ℝ))
  let H:=cellsAt (R n) b
  have sep:∀a∈P.sites,∀z∈Q.sites,H+r<latticeDist a z:=by
    intro a ma x mx
    have low:2*b*R n<(latticeDist a x:ℝ):=(lt_div_iff₀ (rp n)).mp (far a ma x mx)
    have sm:(H:ℝ)≤b*(R n):=by rw [mul_comm b];exact Nat.floor_le (mul_nonneg (rp n).le bp.le)
    have sm':(r:ℝ)≤(1/(m:ℝ))*R n:=by rw [mul_comm (1/(m:ℝ))];exact Nat.floor_le (mul_nonneg (rp n).le d.le)
    have t:=mul_lt_mul_of_pos_right db (rp n)
    exact_mod_cast (show (H:ℝ)+r<(latticeDist a x:ℝ) by linarith only [low,sm,sm',t])
  have pay:=side D P Q pin qin (fit P px py ps) (fit Q qx qy qs) good.1 good.2.1
    good.2.2.1 good.2.2.2.1 sep
  exact pay.trans_lt (by linarith only [good.2.2.2.2])

#print axioms physical_rectangle_ports
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

