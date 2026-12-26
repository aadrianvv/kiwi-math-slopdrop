import KiwiLean.R404.Dec26BufferedIntegerRooms
import KiwiLean.R404.Dec25CorridorCanonicalDomain

/-! Any genuine CCK enclosing circuit that approaches the prescribed
boundary from either side supplies the relaxed room interface. No
metric minimizer, side parametrization, boundary labels or field event
is inferred from Hausdorff convergence. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter
open scoped Topology

theorem buffered_from_boundary {R:ℕ→ℝ}(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (V:ℕ→Set Site)(fv:∀n,(V n).Finite)(a b c:ℝ×ℝ)(ker:aboutKernel c a b)
    (inside:∀ᶠ n in atTop,axialAt (R n) ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2)⊆V n)
    (near:∀ε:ℝ,0<ε→∀ᶠ n in atTop,∀w∈domainDual (V n) (R n),
      ∃u∈frontier (nativeAxes ⁻¹' (Ioo a.1 b.1 ×ˢ Ioo a.2 b.2)),dist w u<ε):
    BufferedRoom R V a b:=by
  let L:=max (max (c.1-a.1) (b.1-c.1)) (max (c.2-a.2) (b.2-c.2))
  have Lp:0<L:=(sub_pos.mpr ker.1).trans_le ((le_max_left ..).trans (le_max_left ..))
  have x:c.1-a.1≤L:=(le_max_left ..).trans (le_max_left ..)
  have xr:b.1-c.1≤L:=(le_max_right ..).trans (le_max_left ..)
  have y:c.2-a.2≤L:=(le_max_left ..).trans (le_max_right ..)
  have yr:b.2-c.2≤L:=(le_max_right ..).trans (le_max_right ..)
  have dom:rectUnion (fun _:Unit=>a) (fun _=>b)=Ioo a.1 b.1 ×ˢ Ioo a.2 b.2:=by
    simp only [rectUnion,iUnion_const]
  intro e ep
  let δ:=e/L
  have dp:0<δ:=div_pos ep Lp
  have ml:(δ*L)=e:=div_mul_cancel₀ _ Lp.ne'
  have bound:=canonical_domain_sandwich (fun _:Unit=>a) (fun _=>b) c (fun _=>ker) R rp inf V fv
    (by simpa only [dom] using inside) (by simpa only [dom] using near) dp
  filter_upwards [bound] with n H
  rw [dom] at H
  constructor
  · apply Subset.trans _ H.1
    rintro z ⟨⟨zl,zr⟩,yl,yr'⟩
    exact ⟨⟨by linarith only [zl,ep],by linarith only [zr,ep]⟩,
      by linarith only [yl,ep],by linarith only [yr',ep]⟩
  apply H.2.trans
  intro z hz
  obtain ⟨_,⟨xl,xh⟩,yl,yh⟩:=mem_iUnion.mp hz
  change c.1+(1+δ)*(a.1-c.1)<(axialAt (R n) z).1 at xl
  change (axialAt (R n) z).1<c.1+(1+δ)*(b.1-c.1) at xh
  change c.2+(1+δ)*(a.2-c.2)<(axialAt (R n) z).2 at yl
  change (axialAt (R n) z).2<c.2+(1+δ)*(b.2-c.2) at yh
  change (_<(axialAt (R n) z).1 ∧ (axialAt (R n) z).1<_) ∧
    (_<(axialAt (R n) z).2 ∧ (axialAt (R n) z).2<_)
  exact ⟨⟨by nlinarith only [xl,mul_le_mul_of_nonneg_left x dp.le,ml],
        by nlinarith only [xh,mul_le_mul_of_nonneg_left xr dp.le,ml]⟩,
      by nlinarith only [yl,mul_le_mul_of_nonneg_left y dp.le,ml],
      by nlinarith only [yh,mul_le_mul_of_nonneg_left yr dp.le,ml]⟩

#print axioms buffered_from_boundary
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
