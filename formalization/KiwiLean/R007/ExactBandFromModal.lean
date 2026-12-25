import KiwiLean.R007.DurfeeShapeHalves
import Mathlib.Analysis.SpecificLimits.Basic
/-! Genuine sequential convergence at the single modal ratio forces
boundedness on some fixed macroscopic neighborhood. Thus the original-size
deconditioning does not require an ordinary Gibbs asymptotic or even a
power upper bound at any noncentral ratio. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open Filter Real
open scoped Topology

theorem bounded_in_modal_band (x F:ℕ→ℕ→ℝ) (b c:ℝ)
    (across:∀s j:ℕ→ℕ,Tendsto s atTop atTop→
       Tendsto (fun n=>x (s n) (j n)) atTop (𝓝 b)→
       Tendsto (fun n=>F (s n) (j n)) atTop (𝓝 c)):
    ∃δ:ℝ,0<δ ∧ ∀ᶠ n:ℕ in atTop, ∀d:ℕ,|x n d-b|<δ→F n d≤c+1:=by
  classical
  by_contra nope
  have bad (k:ℕ):∃n:ℕ,k≤n ∧ ∃d:ℕ,|x n d-b|<1/((k:ℝ)+1) ∧ c+1<F n d:=by
    by_contra hn
    apply nope
    refine ⟨1/((k:ℝ)+1),by positivity,eventually_atTop.2 ⟨k,?_⟩⟩
    intro n nk d hd
    exact le_of_not_gt (fun too=>hn ⟨n,nk,d,hd,too⟩)
  choose s hs j near high using bad
  have xs:Tendsto s atTop atTop:=tendsto_atTop_mono hs tendsto_id
  have xj:Tendsto (fun n=>x (s n) (j n)) atTop (𝓝 b):=tends_of_error
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)) (Eventually.of_forall fun n=>(near n).le)
  have f:=across s j xs xj
  obtain ⟨n,ln⟩:=eventually_atTop.mp (f.eventually_lt_const (show c<c+1 by linarith))
  exact (not_lt_of_ge (high n).le) (ln n le_rfl)

#print axioms bounded_in_modal_band
end KiwiLean.R007.SideCLT
