import KiwiLean.R033.SignedOrderingProfiles
import KiwiLean.R033.PrefixCutGeometry
/-! Genuine physical block read with a polynomial's cutoff, not an
assumption that a dyadic window terminates at the midpoint. The Gaussian
integral stops at the smaller of the exact cutoff and the end of the
coupled complete block; (strict) atoms exactly at the cutoff are dropped. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

theorem physicalAtomRead_cut (F:FBM (1/2)){n:ℕ}(z:SignBlock F n)(sg flip:Bool)(q R J t:ℝ):
    physicalAtomRead F n z sg flip q R J t=
    physicalAtomRead F n z sg flip q (min R (q+2*(n:ℝ))) J t:=by
  unfold physicalAtomRead
  apply Finset.sum_congr rfl
  intro j _
  have lt':signPosition n q j<q+2*(n:ℝ):=by
    rcases j with j|j
    · change q+2*(j.val:ℝ)<_;have h:((j.val+1:ℕ):ℝ)≤n:=by exact_mod_cast j.isLt
      push_cast at h;linarith
    · change q+2*(j.val:ℝ)+1<_;have h:((j.val+1:ℕ):ℝ)≤n:=by exact_mod_cast j.isLt
      push_cast at h;linarith
  simp only [lt_min_iff,lt',and_true]

theorem own_opposite_original_block (F:FBM (1/2)){i H:ℕ}(hi:i<prefixCover H)(z:SignBlock F (2^i))
    (ok:fullPrimitiveMatch F (2^i) z)(b:Bool){J:ℝ}(rev:2*((H:ℝ)+2)≤J)(t:ℝ):
    let q:=actualStart i
    let R:ℝ:=(H:ℝ)+2
    let r:=min R (q+2*((2^i:ℕ):ℝ))
    let w:=if b then z.1.2 else z.1.1
    let e:=physicalErrorMark F (2^i) R z
    let hqr:q<r:=lt_min (actualStart_cover_lt hi) (lt_add_of_pos_right _ (by positivity))
    |physicalAtomRead F (2^i) z b false q R J t-brownianPulse F hqr.le t w|≤
        sqrt 2*e*blockProfile (log q) t ∧
    |physicalAtomRead F (2^i) z b true q R J t|≤2*sqrt 2*e*blockProfile (log R) t:=by
  dsimp only
  let q:=actualStart i
  let R:ℝ:=(H:ℝ)+2
  let r:=min R (q+2*((2^i:ℕ):ℝ))
  have p:q<R:=actualStart_cover_lt hi
  have qr:q<r:=lt_min p (lt_add_of_pos_right _ (by positivity))
  have rr:r≤R:=min_le_left _ _
  have last:r≤q+2*((2^i:ℕ):ℝ):=min_le_right _ _
  have hq:q=2*((2^i:ℕ):ℝ):=by simp [q,actualStart]
  rw [physicalAtomRead_cut F z b false q R,physicalAtomRead_cut F z b true q R]
  have C:=physical_two_order_profiles F (n:=2^i) (by positivity) z ok b (r:=r) (R:=R) (J:=J)
    (hq ▸ qr) (hq ▸ last) (lt_trans (actualStart_pos i) p) (hq ▸ p.le) (by dsimp only [R] at rr ⊢;linarith only [rr,rev]) t
  simpa only [r,←hq] using C
#print axioms physicalAtomRead_cut
#print axioms own_opposite_original_block
end KiwiLean.R033
