import KiwiLean.R007.ExactFourWingErrorPrice
import KiwiLean.R007.ExactPinnedWingChernoff
import KiwiLean.R007.ExactFiveEarlySuffice
/-! Genuine negative-tolerance escape under BOTH exact size targets.
An accepted early comparison with very negative tolerance forces one
of four genuine late wing counts far from its OWN mean. Both local
lattice prices survive this exponential cutoff uniformly in the four
low arrays; no conditioned concentration theorem is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix Temperature
open scoped ENNReal
def centeredWingCount {w:ℕ}(q:Tilt)(L:ℕ)(v:Fin w→ℕ):ℝ:=∑i,genuineWing q L v i

theorem true_centered_count {w:ℕ}(M:ℝ)(mp:0<M)(L:ℕ)(v:Fin w→ℕ):
    centeredWingCount (boltzTilt M mp) L v=lateObservable M L (fun _=>1) v:=by
  apply sum_congr rfl;intro i _
  have E:(geomSuccess (boltzTilt M mp) (L+i.val):ℝ)=1-exp (lateLogRate M L i):=by
    change 1-(exp (-1/M))^(L+i.val+1)=1-exp (-(((L:ℝ)+(i.val:ℝ)+1)/M))
    rw [←exp_nat_mul];push_cast;congr 2;ring
  simp only [one_mul,genuineWing,centeredGeo,geoMean,E,ell₁]
  rw [show 1-(1-exp (lateLogRate M L i))=exp (lateLogRate M L i) by ring]

theorem low_forces_count {r t δ s u:ℝ} (low:t≤-(2*r+|δ|))(accept:0≤t+(s-u+δ)):
    r≤|s| ∨ r≤|u|:=by
  by_contra! h
  have E:=abs_lt.mp h.1;have D:=abs_lt.mp h.2
  linarith only [low,accept,E.2,D.1,le_abs_self δ]

theorem genuine_negative_tolerance {L w v:ℕ}(q:Tilt)(lp:0<L)(x y:ArrayPair L)(A:ArrayPair w)(B:ArrayPair v)
    (r:ℝ)(low:min (earlyFive lp x y).1.1 (earlyFive lp x y).1.2≤-(2*r+|sideOffset q L w v|))
    (ok:rawAccept x y A B):
    (r≤|centeredWingCount q L A.1| ∨ r≤|centeredWingCount q L A.2|) ∨
    (r≤|centeredWingCount q L B.1| ∨ r≤|centeredWingCount q L B.2|):=by
  rcases min_le_iff.mp low with h|h
  · have Z:=(packed_low_tolerance lp x.1 y.1 _).mp ok.1.1
    rw [(exact_raw_centered_pair q L 0 (Nat.zero_le _) (Nat.zero_le _) A.1 B.1).2] at Z
    have H:=low_forces_count (s:=centeredWingCount q L A.1) (u:=centeredWingCount q L B.1) h Z
    rcases H with H|H;exact Or.inl (Or.inl H);exact Or.inr (Or.inl H)
  · have Z:=(packed_low_tolerance lp y.2 x.2 _).mp ok.2.1
    rw [(exact_raw_centered_pair q L 0 (Nat.zero_le _) (Nat.zero_le _) B.2 A.2).2] at Z
    have D:sideOffset q L v w= -sideOffset q L w v:=by unfold sideOffset;ring
    have h':(earlyFive lp x y).1.2≤-(2*r+|sideOffset q L v w|):=by simpa only[D,abs_neg] using h
    have H:=low_forces_count (s:=centeredWingCount q L B.2) (u:=centeredWingCount q L A.2) h' Z
    rcases H with H|H;exact Or.inr (Or.inr H);exact Or.inl (Or.inr H)

theorem exact_pinned_tolerance_tail {M a B R:ℝ}(big:1≤M)(ap:0<a)(C D:ℝ)
    (L N K w v n:ℕ)(lp:0<L)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (w1:((2*N+w:ℕ):ℝ)≤B*M)(w2:((2*K+v:ℕ):ℝ)≤B*M)(x y:ArrayPair L)
    (low:min (earlyFive lp x y).1.1 (earlyFive lp x y).1.2 ≤
        -(2*(R*sqrt M)+|sideOffset (boltzTilt M (zero_lt_one.trans_le big)) L (2*N+w) (2*K+v)|)):
    let q:=boltzTilt M (zero_lt_one.trans_le big)
    ((tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v))) (late5Event n L (earlyFive lp x y))
      ≤(atomFee C N*atomFee D K)*ENNReal.ofReal (8*exp (B*macroVarianceCap a*a^2/8-a*R/2)):=by
  intro q
  let err(d:ℕ):Set (Fin d→ℕ):={z|R*sqrt M≤|centeredWingCount q L z|}
  let h:=exp (B*macroVarianceCap a*a^2/8-a*R/2)
  have bound(d:ℕ)(wd:(d:ℝ)≤B*M):tailWingLaw q L d (err d)≤ENNReal.ofReal (2*h):=by
    have P:=scaled_terminal_count_tail (R:=R) big ap cut wd (fun _:Fin d=>1) (fun _=>by simp)
    have E:err d={z|R*sqrt M≤|lateObservable M L (fun _=>1) z|}:=by
      ext z;change (R*sqrt M≤|centeredWingCount (boltzTilt M _) L z|) ↔ R*sqrt M≤|lateObservable M L (fun _=>1) z|
      rw[true_centered_count]
    rw[E]
    exact (ofReal_measureReal (μ:=tailWingLaw q L d) (s:=_) (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal P)
  have b1:=bound _ w1;have b2:=bound _ w2
  have P:=true_four_bad_wings M (zero_lt_one.trans_le big) C D L N K w v n Np Kp eN eK x y (err _) (err _) (err _) (err _) Set.univ
  rw[actual_five_marks]
  apply (le_trans (measure_mono ?_) P).trans
  · apply mul_le_mul' le_rfl
    have a1:0≤2*h:=by positivity
    have aq:0≤2*h+2*h:=add_nonneg a1 a1
    calc _≤(ENNReal.ofReal (2*h)+ENNReal.ofReal (2*h))+(ENNReal.ofReal (2*h)+ENNReal.ofReal (2*h)):=
            add_le_add (add_le_add b1 b1) (add_le_add b2 b2)
         _=ENNReal.ofReal (8*h):=by rw[←ENNReal.ofReal_add a1 a1,←ENNReal.ofReal_add aq aq];congr 1;ring
  · rintro z ⟨⟨zl,zr⟩,ok⟩
    exact ⟨genuine_negative_tolerance q lp x y z.1 z.2 _ low ok,zl,zr,Set.mem_univ _⟩
#print axioms exact_pinned_tolerance_tail
end KiwiLean.R007.BlockFourier.MacroBridge
