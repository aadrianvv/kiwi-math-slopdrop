import KiwiLean.R404.Dec23NolinUpperLength
import KiwiLean.R404.Dec23NolinCrossingCore
/-! Nolin (3.1) is the smallest positive integer at which a literal
minority-color square crossing has small probability. No bound on L
outside a small neighborhood is postulated. The finite code at exactly
p=1/2 is never used; the extended version has the paper's value ∞. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm RectPivotal

private theorem witness_if_large {ε:ℝ}{p:Icc (0:ℝ) 1} (h:1<crossingLength ε p):∃n,below ε p n:=by
  by_contra no
  simp only [crossingLength,dite_eq_right no,lt_self_iff_false] at h

/-- Even global existence and all bounds away from 1/2 are now
deduced, not part of the near-critical product or decay input. -/
theorem crossingLength_far {ε v a G:ℝ} (raw:NearLength (crossingLength ε) v a G)
    {u:ℝ}(up:0<u):∃N:ℕ,∀p:Icc (0:ℝ) 1,
      u < |(p:ℝ)-(critical:ℝ)| → ∃n≤N, below ε p n := by
  let h:=min (min u v) (1/4:ℝ)
  have hp:0<h:=lt_min (lt_min up raw.neighborhood) (by norm_num)
  have hu:h≤u := (min_le_left _ _).trans (min_le_left _ _)
  have hv:h≤v := (min_le_left _ _).trans (min_le_right _ _)
  have h4:h≤1/4:=min_le_right _ _
  let q:Icc (0:ℝ) 1:=⟨1/2-h,by constructor <;> linarith⟩
  have eq:|(q:ℝ)-(critical:ℝ)|=h := by
    change |1/2-h-1/2|=h
    rw [show (1:ℝ)/2-h-1/2= -h by ring,abs_neg,abs_of_pos hp]
  have pc:q≠critical:=by intro he;rw [he,sub_self,abs_zero] at eq;linarith
  have Nlarge:3≤crossingLength ε q:=(raw.characteristic q pc (eq.trans_le hv)).1
  obtain ⟨N,test⟩:=witness_if_large (by omega : 1<crossingLength ε q)
  refine ⟨N,?_⟩
  intro p gap
  have cmp:minority p≤minority q:=by
    change (minority p:ℝ) ≤ (minority q:ℝ)
    rw [minority_formula,minority_formula]
    change |(q:ℝ)-(critical:ℝ)|=h at eq
    change u < |(p:ℝ)-(1/2:ℝ)| at gap
    change |(q:ℝ)-(1/2:ℝ)|=h at eq
    rw [eq]
    linarith only [hu,gap]
  exact ⟨N,le_rfl,monotone_test cmp test⟩

theorem crossingLength_exists {ε v a G:ℝ} (raw:NearLength (crossingLength ε) v a G)
    (p:Icc (0:ℝ) 1)(pc:p≠critical):below ε p (crossingLength ε p) := by
  have gap:0 < |(p:ℝ)-(critical:ℝ)|:=abs_pos.mpr (sub_ne_zero.mpr (fun he=>pc (Subtype.ext he)))
  obtain ⟨_,bound⟩:=crossingLength_far raw (half_pos gap)
  obtain ⟨n,_,test⟩:=bound p (half_lt_self gap)
  have has:∃m,below ε p m:=⟨n,test⟩
  simpa only [crossingLength,dite_eq_left has] using Nat.find_spec has

theorem product_upper_from_near_only {ε v a G u A:ℝ} (raw:NearLength (crossingLength ε) v a G)
    (up:0<u) (Ap:0<A) (near:∀p:Icc (0:ℝ) 1,p≠critical → |(p:ℝ)-(critical:ℝ)|≤u →
      |(p:ℝ)-(critical:ℝ)| *(crossingLength ε p:ℝ)^2*weight critical alternatingFour 0 (crossingLength ε p)≤A):
    ProductUpper (crossingLength ε) u A:=by
  refine ⟨up,Ap,near,?_⟩
  obtain ⟨N,hn⟩:=crossingLength_far raw up
  refine ⟨N,?_⟩
  intro p gap
  obtain ⟨n,nN,test⟩:=hn p gap
  exact (crossingLength_min test).trans nN

#print axioms crossingLength_far
#print axioms crossingLength_exists
#print axioms product_upper_from_near_only
end KiwiLean.R404.Triangular.Nolin