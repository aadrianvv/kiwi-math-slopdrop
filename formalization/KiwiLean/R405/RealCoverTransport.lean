import KiwiLean.R405.MullerRealMonodromy
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.Clopen
/-! # The real-monodromy block lemma on an actual connected topological covering
We use actual based loops and their unique lifts. In particular neither
transitivity nor normalization by the reflection is a monodromy axiom.
Clopen sets of the geometric fibre square are propagated along paths of
paired sheets, not by formal Galois-group certificates. -/
namespace KiwiLean.R405
open Set Function Topology unitInterval
noncomputable section
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] {p:X→Y} {b:Y}

abbrev coverFibre (p:X→Y) (b:Y) := (p ⁻¹' {b}:Set X)
abbrev coverSquare (p:X→Y) := {w:X×X // p w.1=p w.2}
def twoSheets (a c:coverFibre p b) : coverSquare p := ⟨(a.1,c.1),a.2.trans c.2.symm⟩

def basedLoopPerm (cov:IsCoveringMap p) (L:Path b b):Equiv.Perm (coverFibre p b) :=
  cov.monodromyPerm b (FundamentalGroup.fromPath (.mk L))

theorem represented_by_loop (cov:IsCoveringMap p) (k:Equiv.Perm (coverFibre p b))
    (hk:k∈(cov.monodromyPerm b).range) : ∃L:Path b b,k=basedLoopPerm cov L := by
  obtain ⟨g,rfl⟩:=hk
  obtain ⟨L,eq⟩:=Path.Homotopic.Quotient.mk_surjective g.toPath
  exact ⟨L,congrArg (cov.monodromyPerm b) (congrArg FundamentalGroup.fromPath eq.symm)⟩

theorem connected_monodromy_transitive [PathConnectedSpace X] (cov:IsCoveringMap p)
    (a c:coverFibre p b) : ∃k∈(cov.monodromyPerm b).range,k a=c := by
  let L:=PathConnectedSpace.somePath a.1 c.1
  let γ:Path b b:=(L.map cov.continuous).cast a.2.symm c.2.symm
  refine ⟨basedLoopPerm cov γ,⟨_,rfl⟩,Subtype.ext ?_⟩
  have H:=cov.monodromy_eq_apply_one (γ:=γ) (e:=a) (Γ:=L.toContinuousMap) rfl L.source
  exact H.trans L.target

def fibreReflection {J:X→X} {j:Y→Y} (square:Semiconj p J j)
    (base:j b=b) (ri:Involutive J) : Equiv.Perm (coverFibre p b) where
  toFun x:=⟨J x,(square x).trans ((congrArg j x.2).trans base)⟩
  invFun x:=⟨J x,(square x).trans ((congrArg j x.2).trans base)⟩
  left_inv x:=Subtype.ext (ri x.1)
  right_inv x:=Subtype.ext (ri x.1)

theorem reflection_normalizes_monodromy (cov:IsCoveringMap p) {J:X→X} {j:Y→Y}
    (cJ:Continuous J) (cj:Continuous j) (square:Semiconj p J j) (base:j b=b) (ri:Involutive J)
    (k:Equiv.Perm (coverFibre p b)) (hk:k∈(cov.monodromyPerm b).range) :
    let t:=fibreReflection square base ri
    t*k*t⁻¹∈(cov.monodromyPerm b).range := by
  let t:=fibreReflection square base ri
  obtain ⟨γ,rfl⟩:=represented_by_loop cov k hk
  let ψ:Path b b:=(γ.map cj).cast base.symm base.symm
  refine ⟨FundamentalGroup.fromPath (.mk ψ),?_⟩
  apply Equiv.ext
  intro u
  apply Subtype.ext
  let z:=t⁻¹ u
  let L:=cov.liftPath γ z.1 (γ.source.trans z.2.symm)
  have surv (s:I) : p (L s)=γ s := congrFun (cov.liftPath_lifts γ z.1 (γ.source.trans z.2.symm)) s
  have start:L 0=z.1:=cov.liftPath_zero ..
  exact cov.monodromy_eq_apply_one (γ:=ψ) (e:=u) (Γ:=⟨fun s=>J (L s),cJ.comp L.continuous⟩)
    (funext fun s=>(square (L s)).trans (congrArg j (surv s)))
    (show J (L 0)=u.1 from (congrArg J start).trans (ri _))

theorem clopen_square_monodromy (cov:IsCoveringMap p) (R:Set (coverSquare p)) (H:IsClopen R)
    (k:Equiv.Perm (coverFibre p b)) (hk:k∈(cov.monodromyPerm b).range)
    (a c:coverFibre p b) (rel:twoSheets a c∈R) : twoSheets (k a) (k c)∈R := by
  obtain ⟨γ,rfl⟩:=represented_by_loop cov k hk
  let L (x:coverFibre p b):=cov.liftPath γ x.1 (γ.source.trans x.2.symm)
  have surv (x:coverFibre p b) (s:I): p (L x s)=γ s := congrFun (cov.liftPath_lifts γ x.1 _) s
  let D (s:I):coverSquare p:=⟨(L a s,L c s),(surv a s).trans (surv c s).symm⟩
  have cd:Continuous D:=((L a).continuous.prodMk (L c).continuous).subtype_mk _
  have s0:D 0=twoSheets a c:=Subtype.ext (Prod.ext (cov.liftPath_zero ..) (cov.liftPath_zero ..))
  have s1:D 1=twoSheets (basedLoopPerm cov γ a) (basedLoopPerm cov γ c):=rfl
  have all':D ⁻¹' R=univ:=(H.preimage cd).eq_univ ⟨0,show D 0∈R from s0 ▸ rel⟩
  have f:D 1∈R:=show (1:I)∈D ⁻¹' R from all' ▸ mem_univ _
  rwa [s1] at f

/-- The clopen relation may be the equality of germs of a second
holomorphic read on two regular sheets. Only one fixed sheet is needed. -/
theorem clopen_square_real_descent [PathConnectedSpace X] (cov:IsCoveringMap p)
    [Finite (coverFibre p b)] {J:X→X} {j:Y→Y}
    (cJ:Continuous J) (cj:Continuous j) (square:Semiconj p J j) (base:j b=b) (ri:Involutive J)
    (o:coverFibre p b) (o0:J o=o) (only:∀ a:coverFibre p b,J a=a → a=o)
    (A:Set (coverSquare p)) (cl:IsClopen A)
    (E:Setoid (coverFibre p b)) (eq:∀a c,E.r a c ↔ twoSheets a c∈A) :
    let t:=fibreReflection square base ri
    ∀ a c,E.r (t a) (t c) ↔ E.r a c := by
  let t:=fibreReflection square base ri
  have order:t*t=1:=Equiv.ext fun a=>Subtype.ext (ri a.1)
  apply real_monodromy_blocks (cov.monodromyPerm b).range t o order (Subtype.ext o0)
    (fun a h=>only a (congrArg Subtype.val h)) (reflection_normalizes_monodromy cov cJ cj square base ri)
    (connected_monodromy_transitive cov o) E
  exact fun k hk a c h=>(eq _ _).mpr (clopen_square_monodromy cov A cl k hk a c ((eq a c).mp h))

#print axioms connected_monodromy_transitive
#print axioms reflection_normalizes_monodromy
#print axioms clopen_square_monodromy
#print axioms clopen_square_real_descent
end
end KiwiLean.R405
