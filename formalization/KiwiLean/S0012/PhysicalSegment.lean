import KiwiLean.S0012.RealSplitKernels
import KiwiLean.S0012.TerminalShape

/-! A preferred stage is realized by the actual positive, noisy flow.
The lower bound pays one noise factor per edge; its upper bound already
charges the full reciprocal star multiplicity at the first edge alone. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

def keep (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1-noise n)
theorem keep_le_one (n : ℕ) : keep n≤1 := (ENNReal.ofReal_le_one).mpr (by linarith [(noise_pos n).le])
def stageKeep (n : ℕ) := keep (n+1)^(entropyDepth (n+1)+1)

namespace Schedule
variable (s : Schedule)

theorem flow_single (T : Tree) {i : ℕ} (hi : i<T []) :
    s.actualFlow T (addressCone [i])=ENNReal.ofReal (s.transition T i) := by
  simpa only [List.nil_append,s.actualFlow_empty,one_mul,below_nil,s.childLaw_apply T ((Nat.zero_le i).trans_lt hi)] using s.actualFlow_append T [] i

theorem terminal_realized (n : ℕ) (w : Address) {T : Tree}
    (h : s.terminalWeight n w T≠0)
    (hcl : ∀ u,Legal T u→u.length≤w.length→s.cleanThrough (below T u) n (s.depth n)) :
    keep n^w.length*s.terminalWeight n w T≤s.actualFlow T (addressCone w) := by
  induction w generalizing T with
  | nil=>simp only [List.length_nil,pow_zero,one_mul,s.actualFlow_empty,terminalWeight];split <;> simp
  | cons i w ih=>
    have hroot : T []≠s.marker n := by intro hh;exact h (by simp [terminalWeight,hh])
    rw [terminalWeight,ite_eq_right hroot] at h ⊢
    obtain ⟨hu,hw⟩:=mul_ne_zero_iff.mp h
    let A:=s.shortSet n T
    have hi : i∈A := by by_contra hn;exact hu (by simp [unifSplit,show i∉s.shortSet n T from hn])
    have hij := ((s.mem_shortSet n T i).mp hi).1
    have hr := s.ordinary_transition_sandwich n (by simpa only [below_nil] using hcl [] trivial (Nat.zero_le _)) hroot hi
    have hc := ih hw (fun u hlu hu => by simpa only [below_below,List.singleton_append] using hcl (i::u) ⟨hij,hlu⟩ (Nat.succ_le_succ hu))
    have hb : keep n*ENNReal.ofReal (unifSplit A i)≤s.actualFlow T (addressCone [i]) := by
      rw [s.flow_single T hij,keep,←ENNReal.ofReal_mul (sub_nonneg.mpr (noise_lt_one n).le)]
      exact ENNReal.ofReal_le_ofReal hr
    rw [show i::w=[i]++w from rfl,s.actualFlow_append_cone]
    calc
      _ = (keep n*ENNReal.ofReal (unifSplit A i))*(keep n^w.length*s.terminalWeight n w (below T [i])) := by simp only [List.length_append,List.length_cons,List.length_nil,zero_add,add_comm 1,pow_succ];ac_rfl
      _ ≤ _ := mul_le_mul' hb hc

end Schedule

theorem next_stage_radius (n : ℕ) : (n+2)^3+entropyDepth (n+1)+1 ≤ (n+3)^3 := by
  have H:=entropyDepth_le (n+1)
  nlinarith [Nat.zero_le (n*n)]

theorem stage_star_realized {s n : ℕ} (hs : s≤n) {T : Tree} (hT : T∈everyBallClean s)
    (u : Address) (hL : Legal T u) (hu : u.length≤(n+2)^3) (J : ℕ→ℕ) (hJ : 0<J n) {v : Address}
    (hv : polynomialSchedule.stageKernel J n v (below T u)≠0) :
    stageKeep n*polynomialSchedule.stageKernel J n v (below T u) ≤ polynomialSchedule.actualFlow (below T u) (addressCone v) ∧
    polynomialSchedule.actualFlow (below T u) (addressCone v) ≤ ENNReal.ofReal ((J n:ℝ)⁻¹) ∧
    (u++v).length≤(n+3)^3 := by
  let S:=polynomialSchedule
  let U:=below T u
  obtain ⟨i,w,rfl,hStar,hi,hwt,hleg,_hpos,hdepth,_hend⟩:=S.stageKernel_shape J n hv
  have hroot : U []=markerDegree n :=hStar.1
  have hiL : i<U []:=hleg.1
  have hlen : w.length≤entropyDepth (n+1) := (S.terminalWeight_shape (n+1) hwt).2.2
  have hB := cleanThrough_on_ball hT hs u hL 0 (by unfold farRadius;nlinarith [Nat.zero_le (n*n)])
  have hFC : S.FullOK U n := by
    have hC:=S.star_censored_by_barrier n hroot (fun j hj hfar=>(polynomial_censor_bounds n j hj hfar).2)
    simpa only [below_nil] using hB [] trivial le_rfl (by simpa using hC)
  have hc : S.cleanThrough U (n+1) (S.depth (n+1)+1) := by
    apply cleanThrough_on_ball hT (by omega) u hL
    have H:=next_stage_radius n;unfold farRadius;change u.length+(entropyDepth (n+1)+1)≤_;nlinarith
  have hsplit:=S.star_transition_sandwich n hFC hc hroot hi
  have he (z : Address) (hz : Legal (below U [i]) z) (hlz : z.length≤w.length) : S.cleanThrough (below (below U [i]) z) (n+1) (S.depth (n+1)) := by
    have hLegal : Legal T (u++i::z):=(legal_append T u _).mpr ⟨hL,hiL,hz⟩
    have hR : (u++i::z).length+entropyDepth (n+1)≤farRadius (n+1) := by
      simp only [List.length_append,List.length_cons,farRadius];have H:=entropyDepth_le (n+1);nlinarith
    change polynomialSchedule.cleanThrough (below (below U [i]) z) (n+1) (entropyDepth (n+1))
    simpa only [U,below_below,List.append_assoc,List.singleton_append] using cleanThrough_on_ball hT (by omega) (u++i::z) hLegal _ hR
  have h1 := S.terminal_realized (n+1) w hwt he
  have h2 : keep (n+1)*ENNReal.ofReal (unifSplit (S.censoredCandidates n U) i) ≤ S.actualFlow U (addressCone [i]) := by
    rw [S.flow_single U hiL,keep,←ENNReal.ofReal_mul (sub_nonneg.mpr (noise_lt_one _).le)];exact ENNReal.ofReal_le_ofReal hsplit.1
  have h3 : S.actualFlow U (addressCone [i])≤ENNReal.ofReal ((J n:ℝ)⁻¹) := by
    rw [S.flow_single U hiL]
    exact ENNReal.ofReal_le_ofReal (hsplit.2.trans (inv_anti₀ (by exact_mod_cast hJ) (by exact_mod_cast hStar.2)))
  refine ⟨?_,(measure_mono (cone_append_subset [i] w)).trans h3,?_⟩
  · have H:=mul_le_mul' h2 h1
    change stageKeep n*S.stageKernel J n (i::w) U≤_
    rw [Schedule.stageKernel,ite_eq_left hStar,show i::w=[i]++w from rfl,S.actualFlow_append_cone]
    calc
      _ ≤ keep (n+1)^(w.length+1)*(ENNReal.ofReal (unifSplit (S.censoredCandidates n U) i)*S.terminalWeight (n+1) w (below U [i])) := by
        exact mul_le_mul_left (pow_le_pow_of_le_one (bot_le) (keep_le_one _) (Nat.succ_le_succ hlen)) _
      _ = _ := by rw [pow_succ];ac_rfl
      _ ≤ _ := H
  · simp only [List.length_append,List.length_cons]
    have H:=next_stage_radius n;omega

#print axioms Schedule.terminal_realized
#print axioms stage_star_realized
end
end KiwiLean.S0012
