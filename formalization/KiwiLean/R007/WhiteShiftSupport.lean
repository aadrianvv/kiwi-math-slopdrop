import KiwiLean.R007.RawWhiteTranslation
import KiwiLean.R007.WhiteCutSupport
/-! Exact translation of raw white support; in particular each of two compact
endpoint records is an interior observable when the ends are separated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal
theorem white_shift_supported {a b:ℝ} {u:Driving} (hu:sheetSupported (Ioc a b) u) (c:ℝ):
    sheetSupported (Ioc (c+a) (c+b)) (whiteShift c u):=by
  let f:=fun x:ℝ=>x+(-c)
  have pres:MeasurePreserving f volume volume:=measurePreserving_add_right volume (-c)
  have ev: ⇑(whiteShift c u)=ᵐ[volume] (u ∘ f):=Lp.coeFn_compMeasurePreserving _ pres
  have hv:∀ᵐ x ∂volume,f x∉Ioc a b→u (f x)=0:=
    pres.quasiMeasurePreserving.ae hu
  filter_upwards [ev,hv] with x eq cut hx
  rw [eq];apply cut
  intro h;apply hx;rcases h with ⟨l,r⟩
  change a<x+(-c) at l;change x+(-c)≤b at r
  constructor <;> linarith

theorem white_shifted_two_ends_supported {R T:ℝ} (rt:R≤T) {κ α:Type}
    (u:κ→Driving) (v:α→Driving) (hu:∀i,sheetSupported (Ioc 0 R) (u i))
    (hv:∀j,sheetSupported (Ioc 0 R) (v j)):
    ∀i:κ⊕α,sheetSupported (Ioc 0 T)
       (Sum.elim (fun i=>whiteShift 0 (u i)) (fun j=>whiteShift (T-R) (v j)) i):=by
  rintro (i|j)
  · filter_upwards [white_shift_supported (hu i) 0] with x h nx
    apply h;intro q;apply nx;rcases q with ⟨l,r⟩
    constructor <;> linarith
  · filter_upwards [white_shift_supported (hv j) (T-R)] with x h nx
    apply h;intro q;apply nx;rcases q with ⟨l,r⟩
    constructor <;> linarith
#print axioms white_shifted_two_ends_supported
end KiwiLean.R007.Gaussian
