import KiwiLean.R007.ExactUnequalAllMeanCuts
import KiwiLean.R007.ExactCommonSlopeTolerance
/-! Express both finite original comparison predicates in their exact
normalizations before taking any limit. The orientation of the second
test is reversed; the two early records may be arbitrarily correlated
with the two area marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology

theorem packed_low_tolerance {L:ℕ}(lp:0<L)(x y:Fin L→ℕ)(v:ℤ):
    lowTest x y v ↔ 0≤cutTolerance lp (contrastRow (x,y))+(v:ℝ):=by
  rw [show (0≤cutTolerance lp (contrastRow (x,y))+(v:ℝ)) ↔ -(v:ℝ)≤cutTolerance lp (contrastRow (x,y)) by constructor <;>intro h <;>linarith,tolerance_ge_iff]
  constructor
  · intro H k hk
    have V:0≤((cappedMass k x:ℝ)-cappedMass k y)+(k:ℝ)*(v:ℝ):=by exact_mod_cast H k hk
    rw [contrast_cut];push_cast;linarith
  · intro H k hk
    have V:=H k hk;rw [contrast_cut] at V;push_cast at V
    have R:0≤((cappedMass k x:ℝ)-cappedMass k y)+(k:ℝ)*(v:ℝ):=by linarith
    exact_mod_cast R

def centeredSlope {w v:ℕ}(q:Tilt)(L:ℕ)(A:Fin w→ℕ)(B:Fin v→ℕ):ℝ:=
  (∑i,genuineWing q L A i)-(∑i,genuineWing q L B i)
def centerLateRead {w v:ℕ}(q:Tilt)(L k:ℕ)(A:Fin w→ℕ)(B:Fin v→ℕ):ℝ:=
  cutRead L k (genuineWing q L A)-cutRead L k (genuineWing q L B)

def orientedScaled {L w v:ℕ}(M:ℝ)(q:Tilt)(lp:0<L)(x y:Fin L→ℕ)(A:Fin w→ℕ)(B:Fin v→ℕ):Prop:=
  let δ:=sideOffset q L w v/sqrt M
  (0≤cutTolerance lp (contrastRow (x,y))/sqrt M+centeredSlope q L A B/sqrt M+δ) ∧
   ∀k:ℕ,L<k→k≤min (L+w) (L+v)→
     0≤(earlyEnd x y:ℝ)/(M*sqrt M)+centerLateRead q L k A B/(M*sqrt M)+(k/M)*δ

theorem orientedScaled_iff {L w v:ℕ}{M:ℝ}(mp:0<M)(q:Tilt)(lp:0<L)(x y:Fin L→ℕ)(A:Fin w→ℕ)(B:Fin v→ℕ):
    orientedScaled M q lp x y A B ↔
      lowTest x y (shift A B ((w:ℤ)-v)) ∧ lateTest L A B (earlyEnd x y) ((w:ℤ)-v):=by
  unfold orientedScaled
  rw [packed_low_tolerance lp]
  have sp:=sqrt_pos.mpr mp;have pp:=mul_pos mp sp
  have E: (shift A B ((w:ℤ)-v):ℝ)=centeredSlope q L A B+sideOffset q L w v:=
    (exact_raw_centered_pair q L 0 (Nat.zero_le _) (Nat.zero_le _) A B).2
  rw [E]
  constructor
  · rintro ⟨hl,hh⟩;constructor
    · have h:0≤(cutTolerance lp (contrastRow (x,y))+(centeredSlope q L A B+sideOffset q L w v))/sqrt M:=by convert hl using 1;ring
      exact (by simpa only [zero_mul] using (le_div_iff₀ sp).mp h)
    · intro k hk he
      have U:=hh k hk he
      have K: (tailCap L k A:ℝ)-tailCap L k B+(k:ℝ)*((w:ℝ)-v)=centerLateRead q L k A B+(k:ℝ)*sideOffset q L w v:=
         (exact_raw_centered_pair q L k (he.trans (min_le_left _ _)) (he.trans (min_le_right _ _)) A B).1
      have I:0≤((earlyEnd x y:ℝ)+((tailCap L k A:ℝ)-tailCap L k B+(k:ℝ)*((w:ℝ)-v)))/(M*sqrt M):=by
        rw[K];convert U using 1;ring
      exact_mod_cast (show 0≤(earlyEnd x y:ℝ)+(tailCap L k A:ℝ)-tailCap L k B+(k:ℝ)*((w:ℝ)-v) by linarith only[(le_div_iff₀ pp).mp I])
  · rintro ⟨hl,hh⟩;constructor
    · convert div_nonneg hl sp.le using 1;ring
    · intro k hk he
      have K: (tailCap L k A:ℝ)-tailCap L k B+(k:ℝ)*((w:ℝ)-v)=centerLateRead q L k A B+(k:ℝ)*sideOffset q L w v:=
         (exact_raw_centered_pair q L k (he.trans (min_le_left _ _)) (he.trans (min_le_right _ _)) A B).1
      have H:0≤(earlyEnd x y:ℝ)+(tailCap L k A:ℝ)-tailCap L k B+(k:ℝ)*((w:ℝ)-v):=by exact_mod_cast hh k hk he
      have V:0≤(earlyEnd x y:ℝ)+(centerLateRead q L k A B+(k:ℝ)*sideOffset q L w v):=by linarith only[K,H]
      convert div_nonneg V pp.le using 1;ring

theorem actual_two_normalized_cuts {L w v:ℕ}{M:ℝ}(mp:0<M)(q:Tilt)(lp:0<L)(x y:ArrayPair L)(A:ArrayPair w)(B:ArrayPair v):
    rawAccept x y A B ↔ orientedScaled M q lp x.1 y.1 A.1 B.1 ∧ orientedScaled M q lp y.2 x.2 B.2 A.2:=by
  rw[orientedScaled_iff mp,orientedScaled_iff mp];rfl

#print axioms actual_two_normalized_cuts
end KiwiLean.R007.BlockFourier.MacroBridge
