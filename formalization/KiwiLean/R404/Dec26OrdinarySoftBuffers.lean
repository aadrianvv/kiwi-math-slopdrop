import KiwiLean.R404.Dec26BufferedPortTriples
import KiwiLean.R404.Dec26OrdinaryRectangleSource

/-! Enter the four inequalities for an open aperture as an ordinary
buffered rectangle. These are inequalities on inverse AXIAL physical
coordinates; no rotation or Euclidean rectangle approximation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter
open scoped Topology

theorem soft_port_eq (R:ℝ)(a b:ℝ×ℝ){q:ℝ}(qp:0<q):
    softPort R a b q=axialAt R ⁻¹' (Ioo (a.1-q) (b.1+q) ×ˢ Ioo (a.2-q) (b.2+q)):=by
  ext i
  simp only [softPort,mem_preimage,mem_ofPred_eq,cart_axes_center,rectGauge_lt qp,mem_prod,mem_Ioo]
  tauto

theorem soft_buffered (R:ℕ→ℝ)(a b:ℝ×ℝ){q:ℝ}(qp:0<q):
    BufferedRoom R (fun n=>softPort (R n) a b q) (a-(q,q)) (b+(q,q)):=by
  simp_rw [soft_port_eq _ _ _ qp]
  exact open_buffered R (fun _=>a-(q,q)) (fun _=>b+(q,q)) _ _ tendsto_const_nhds tendsto_const_nhds

theorem local_soft_nested (Q:Query){o p:ℝ×ℝ}{r s w v:ℝ}(wp:0<w)(vp:0<v)(i:Bool)
    (nest:strictBox (centeredLow Q o r i-(w,w)) (centeredHigh Q o r i+(w,w))
      (centeredLow Q p s i-(v,v)) (centeredHigh Q p s i+(v,v))):
    ∀ᶠ n in atTop,softPort (mesh n) (centeredLow Q o r i) (centeredHigh Q o r i) w⊆
      softPort (mesh n) (centeredLow Q p s i) (centeredHigh Q p s i) v:=
  nested_buffered (soft_buffered mesh _ _ wp) (soft_buffered mesh _ _ vp) nest.1 nest.2.1 nest.2.2.1 nest.2.2.2

#print axioms soft_buffered
#print axioms local_soft_nested
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
