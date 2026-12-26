import KiwiLean.R033.WindowBarrierPrice
import KiwiLean.R033.ScaledWindowBarrier
import KiwiLean.R033.ExteriorOU
import KiwiLean.R033.NegativeCompactSech
/-! Genuine reversed-end outside cap at every finite physical width:
a compact terminal strip can be forced strictly inward with fixed mass;
the whole semi-infinite continuation remains below a vanishing exponential.
The Gaussian prefactor in the terminal extension is kept rather than
assuming reflection preserves the asymmetric Kac kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology ProbabilityTheory

theorem window_far_left_cap (F:FBM.{0} (1/2))(L:PathLaw stationary):
  ∃p:ℝ,0<p ∧ ∀{a b:ℝ},0<a→a<b→∀(Q:PathLaw (windowKernel a b))
    {ι:Type}[Countable ι](t:ι→ℝ),(∀i,t i≤log a)→
      p≤Q.μ.real {z|∀i,Q.X (t i) z≤exteriorWall (log a) (t i)}:=by
  obtain ⟨p,hp,U⟩:=exterior_ou_cap F L
  refine ⟨p,hp,?_⟩
  intro a b ap ab Q ι ci t time
  apply (U (log a) t time).trans
  apply le_trans _ (scaled_window_barrier ab L Q t (fun i=>exteriorWall (log a) (t i)))
  apply measureReal_mono ?_ (measure_ne_top L.μ _)
  intro z h i
  by_cases k:0≤L.X (t i) z
  · have s:windowScale a b (t i)≤exteriorWeight (log a) (t i):=(scale_at_most_edge ab).trans_eq (edge_at_clock ap (t i))
    exact (mul_le_mul_of_nonneg_right s k).trans (h i)
  · exact (mul_nonpos_of_nonneg_of_nonpos (scale_pos _ ab).le (le_of_not_ge k)).trans (exp_pos _).le

theorem window_initial_strip (G:PathLaw stationary){J L D:ℝ}(jp:0≤J)(lp:0≤L)(dp:0≤D):
   ∃p:ℝ,0<p ∧ ∀{a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
     {ι:Type}[Countable ι](t:ι→ℝ),(∀i,t i∈Icc (log a-J) (log a+L))→
       p≤Q.μ.real {z|∀i,Q.X (t i) z≤-D}:=by
  let d:=clockBandFloor J L
  have x:0<d:=clockBandFloor_pos J L
  obtain ⟨p,pp,U⟩:=negative_compact_countable G (add_nonneg jp lp) (div_nonneg dp x.le)
  refine ⟨p,pp,?_⟩
  intro a b ap wide Q ι ci t band
  have ab:a<b:=by linarith only [ap,wide]
  have V:=U (log a-J) t (fun j=>⟨(band j).1,by linarith only [(band j).2]⟩)
  apply V.trans
  apply le_trans _ (scaled_window_barrier ab G Q t (fun _=>-D))
  apply measureReal_mono ?_ (measure_ne_top G.μ _)
  intro z h j
  have a0:=mul_le_mul_of_nonneg_left (h j) (scale_pos (t j) ab).le
  have b0:=mul_le_mul_of_nonpos_right (scale_near_initial_clock ap wide (band j)) (neg_nonpos.mpr (div_nonneg dp x.le))
  exact a0.trans (b0.trans_eq (by change d * -(D/d)= -D;field_simp [x.ne']))

theorem reverse_outward_floor (F:FBM.{0} (1/2))(G:PathLaw stationary){J L D:ℝ}(jp:0≤J)(lp:0≤L)(dp:0≤D):
   ∃p:ℝ,0<p ∧ ∀{a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b))
     {ι κ:Type}[Countable ι][Countable κ](u:ι→ℝ)(v:κ→ℝ),
     (∀i,u i∈Icc (log a-J) (log a+L))→(∀i,v i≤log a-J)→
     p≤Q.μ.real ({z|∀i,Q.X (u i) z≤-D}∩{z|∀i,Q.X (v i) z≤exteriorWall (log a) (v i)}):=by
  obtain ⟨p,pp,A⟩:=window_initial_strip G jp lp dp
  obtain ⟨q,qp,B⟩:=window_far_left_cap F G
  refine ⟨p*q,mul_pos pp qp,?_⟩
  intro a b ap wide Q ι κ ci ck u v ht hv
  have ab:a<b:=by linarith only [ap,wide]
  have as:=KiwiLean.R007.Gaussian.countable_association Q.gaussian Q.meas Q.mean (window_cov_nonneg ab Q) u v
       (fun _=>-D) (fun i=>exteriorWall (log a) (v i))
  exact (mul_le_mul (A ap wide Q u ht) (B ap ab Q v (fun i=>(hv i).trans (sub_le_self _ jp))) qp.le measureReal_nonneg).trans as

#print axioms window_far_left_cap
#print axioms window_initial_strip
#print axioms reverse_outward_floor
end KiwiLean.R033
