import KiwiLean.R404.Dec23PlanarSquareSigns
import Mathlib.Topology.Path
import Mathlib.Topology.Order.ProjIcc
/-! Transverse buffered paths must meet in an arbitrary global chart;
the hypotheses separate the endpoints strictly from the whole opposing
path, not only its endpoints. No smoothness or inverse Lipschitz bound. -/
noncomputable section
namespace KiwiLean.R404.SquareDuality
open Set TopologicalSpace
open scoped unitInterval

theorem transverse_paths {X:Type*} [TopologicalSpace X](φ:X≃ₜℝ×ℝ){a b c d:X}
    (P:Path a b)(Q:Path c d)
    (left:∀v,(φ a).1<(φ (Q v)).1)(right:∀v,(φ (Q v)).1<(φ b).1)
    (bottom:∀u,(φ c).2<(φ (P u)).2)(top:∀u,(φ (P u)).2<(φ d).2):
    ∃u v,P u=Q v:=by
  let clip:=projIcc (0:ℝ) 1 zero_le_one
  have cc:Continuous clip:=continuous_projIcc
  have c0:clip 0=0:=projIcc_left zero_le_one
  have c1:clip 1=1:=projIcc_right zero_le_one
  let A:=fun x:ℝ×ℝ=>φ (P (clip x.1))
  let B:=fun x:ℝ×ℝ=>φ (Q (clip x.2))
  have ac:Continuous A:=φ.continuous.comp (P.continuous.comp (cc.comp continuous_fst))
  have bc:Continuous B:=φ.continuous.comp (Q.continuous.comp (cc.comp continuous_snd))
  let F:=fun x:ℝ×ℝ=>Complex.mk ((B x).1-(A x).1) ((B x).2-(A x).2)
  have fc:Continuous F:=Complex.equivRealProdCLM.symm.continuous.comp
    ((bc.fst.sub ac.fst).prodMk (bc.snd.sub ac.snd))
  obtain ⟨x,hit⟩:=Banks.square fc
    (fun s=>by change 0<(φ (Q (clip s))).1-(φ (P (clip 0))).1;rw [c0,P.source];exact sub_pos.mpr (left _))
    (fun s=>by change (φ (Q (clip s))).1-(φ (P (clip 1))).1<0;rw [c1,P.target];exact sub_neg.mpr (right _))
    (fun s=>by change (φ (Q (clip 0))).2-(φ (P (clip s))).2<0;rw [c0,Q.source];exact sub_neg.mpr (bottom _))
    (fun s=>by change 0<(φ (Q (clip 1))).2-(φ (P (clip s))).2;rw [c1,Q.target];exact sub_pos.mpr (top _))
  have one:(B x).1-(A x).1=0:=congrArg Complex.re hit
  have two:(B x).2-(A x).2=0:=congrArg Complex.im hit
  exact ⟨clip x.1,clip x.2,φ.injective (Prod.ext (sub_eq_zero.mp one).symm (sub_eq_zero.mp two).symm)⟩
#print axioms transverse_paths
end KiwiLean.R404.SquareDuality