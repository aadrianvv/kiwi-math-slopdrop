import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic

/-! A same-scale room can use a nearby continuity width *after* the
lower and upper rational local dilations have been chosen. Positivity
of the slack comes from increasing the aperture faster than any bank
coordinate is transported, not from continuity of a crossing or of a
cutoff diameter. Both the translated brackets and the original read
may suffer convergent deterministic rounding errors. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set
open scoped Topology

def scalarPort (center lx hx r q:ℝ):Set ℝ:=Ioo (center+r*lx-q) (center+r*hx+q)

private theorem inside_by_ends {cL cR lo hi l r p q:ℝ}
    (a:cR+r*lo-q ≤ cL+l*lo-p)(b:cL+l*hi+p ≤ cR+r*hi+q):
    scalarPort cL lo hi l p ⊆ scalarPort cR lo hi r q:=by
  intro x hx;exact ⟨a.trans_lt hx.1,hx.2.trans_le b⟩

theorem sloping_apertures_bracket (lo hi M a s b t c:ℝ)
    (as':a<s)(sb:s<b)(left:lo<M)(right:-M<hi):
    ∃margin:ℝ,0<margin ∧ ∀q:ℝ, |q-(M*s+t)|<margin →
      ∀(cBand cRaw rateRaw widthRaw:ℕ→ℝ),
        Tendsto cBand atTop (𝓝 c) → Tendsto cRaw atTop (𝓝 c) →
        Tendsto rateRaw atTop (𝓝 s) → Tendsto widthRaw atTop (𝓝 (M*s+t)) →
        ∀ᶠ n in atTop,
          let L:=scalarPort (cBand n) lo hi a (M*a+t)
          let U:=scalarPort (cBand n) lo hi b (M*b+t)
          let A:=scalarPort (cRaw n) lo hi (rateRaw n) (widthRaw n)
          let B:=scalarPort c lo hi s q
          L⊆A ∧ A⊆U ∧ L⊆B ∧ B⊆U:=by
  let L:=c+a*lo-(M*a+t);let R:=c+a*hi+(M*a+t)
  let l:=c+s*lo-(M*s+t);let r:=c+s*hi+(M*s+t)
  let U:=c+b*lo-(M*b+t);let V:=c+b*hi+(M*b+t)
  have f₁:l<L:=by dsimp only [l,L];nlinarith only [mul_pos (sub_pos.mpr as') (sub_pos.mpr left)]
  have f₂:R<r:=by dsimp only [r,R];nlinarith only [mul_pos (sub_pos.mpr as') (by linarith only [right] : 0<hi+M)]
  have f₃:U<l:=by dsimp only [U,l];nlinarith only [mul_pos (sub_pos.mpr sb) (sub_pos.mpr left)]
  have f₄:r<V:=by dsimp only [r,V];nlinarith only [mul_pos (sub_pos.mpr sb) (by linarith only [right] : 0<hi+M)]
  let d:=min (min (L-l) (r-R)) (min (l-U) (V-r))
  have dp:0<d:=lt_min (lt_min (sub_pos.mpr f₁) (sub_pos.mpr f₂))
    (lt_min (sub_pos.mpr f₃) (sub_pos.mpr f₄))
  refine ⟨d,dp,?_⟩
  intro q hq cB cA rates widths hb ha hs hw
  obtain ⟨qn,qp⟩:=abs_lt.mp hq
  have d₁:d≤L-l:=(min_le_left ..).trans (min_le_left ..)
  have d₂:d≤r-R:=(min_le_left ..).trans (min_le_right ..)
  have d₃:d≤l-U:=(min_le_right ..).trans (min_le_left ..)
  have d₄:d≤V-r:=(min_le_right ..).trans (min_le_right ..)
  have hL:Tendsto (fun n=>cB n+a*lo-(M*a+t)) atTop (𝓝 L):=(hb.add_const _).sub_const _
  have hR:Tendsto (fun n=>cB n+a*hi+(M*a+t)) atTop (𝓝 R):=(hb.add_const _).add_const _
  have hU:Tendsto (fun n=>cB n+b*lo-(M*b+t)) atTop (𝓝 U):=(hb.add_const _).sub_const _
  have hV:Tendsto (fun n=>cB n+b*hi+(M*b+t)) atTop (𝓝 V):=(hb.add_const _).add_const _
  have justL:Tendsto (fun n=>cA n+rates n*lo-widths n) atTop (𝓝 l):=(ha.add (hs.mul_const lo)).sub hw
  have justR:Tendsto (fun n=>cA n+rates n*hi+widths n) atTop (𝓝 r):=(ha.add (hs.mul_const hi)).add hw
  have alt₁:c+s*lo-q<L:=by dsimp only [l] at d₁;linarith only [qn,d₁]
  have alt₂:R<c+s*hi+q:=by dsimp only [r] at d₂;linarith only [qn,d₂]
  have alt₃:U<c+s*lo-q:=by dsimp only [l] at d₃;linarith only [qp,d₃]
  have alt₄:c+s*hi+q<V:=by dsimp only [r] at d₄;linarith only [qp,d₄]
  filter_upwards [justL.eventually_lt hL f₁,hR.eventually_lt justR f₂,
    hU.eventually_lt justL f₃,justR.eventually_lt hV f₄,
    hL.eventually_const_lt alt₁,hR.eventually_lt_const alt₂,
    hU.eventually_lt_const alt₃,hV.eventually_const_lt alt₄] with n a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  exact ⟨inside_by_ends a₁.le a₂.le,inside_by_ends a₃.le a₄.le,
         inside_by_ends b₁.le b₂.le,inside_by_ends b₃.le b₄.le⟩

#print axioms sloping_apertures_bracket
end KiwiLean.R404.GPSRoom
end
