import KiwiLean.R033.IndependentWindows
import Mathlib.MeasureTheory.Constructions.Pi
/-! Realize the entire cutoff Gram law on a product of an arbitrary
finite chain of adjacent frequency windows and its independent final
tail. The readout is the sum of those very paths, not only an equality
of finite-dimensional laws; this permits resampling any subset. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal

theorem independent_window_chain (n:ℕ):∀(d:ℕ→ℝ)(B:∀i:ℕ,PathLaw (windowKernel (d i) (d (i+1))))
    {b:ℝ}(R:PathLaw (windowKernel (d n) b)),
    ∃Q:PathLaw (windowKernel (d 0) b),∃F:((i:Fin n)→(B i.val).Ω)×R.Ω→Q.Ω,
    MeasurePreserving F ((Measure.pi (fun i:Fin n=>(B i.val).μ)).prod R.μ) Q.μ ∧
    ∀z t,Q.X t (F z)=(∑i:Fin n,(B i.val).X t (z.1 i))+R.X t z.2:=by
  induction n with
  | zero=>
    intro d B b R
    refine ⟨R,Prod.snd,measurePreserving_snd,?_⟩
    intro z t;simp
  | succ n ih=>
    intro d B b R
    let d':ℕ→ℝ:=fun i=>d (i+1)
    let B':∀i:ℕ,PathLaw (windowKernel (d' i) (d' (i+1))):=fun i=>B (i+1)
    obtain ⟨J,G,mg,get⟩:=ih d' B' R
    let Q:=independentWindow (B 0) J
    let F:=fun z:((i:Fin (n+1))→(B i.val).Ω)×R.Ω =>
      (z.1 0,G (fun j:Fin n=>z.1 j.succ,z.2))
    refine ⟨Q,F,?_,?_⟩
    · let V:=Measure.pi fun j:Fin n=>(B' j.val).μ
      have split:MeasurePreserving (fun z:((i:Fin (n+1))→(B i.val).Ω)=>(z 0,fun j:Fin n=>z j.succ))
          (Measure.pi (fun i:Fin (n+1)=>(B i.val).μ)) (((B 0).μ).prod V):=
        measurePreserving_piFinSuccAbove (fun i:Fin (n+1)=>(B i.val).μ) 0
      exact ((MeasurePreserving.id (B 0).μ).prod mg).comp
        ((measurePreserving_prodAssoc (B 0).μ V R.μ).comp (split.prod (MeasurePreserving.id R.μ)))
    · intro z t
      change (B 0).X t (z.1 0)+J.X t (G (fun j:Fin n=>z.1 j.succ,z.2))=_
      rw [get,Fin.sum_univ_succ]
      simp only [B',Fin.val_zero,Fin.val_succ,add_assoc]
#print axioms independent_window_chain
end KiwiLean.R033
