import KiwiLean.R404.Dec25CorridorCenterColors
import KiwiLean.R404.TriangularCylinderHarris

/-! Disintegration against the entire actual IID vector of mark colors.
The remaining events are allowed to depend on one another in any way.
Their finite supports must omit the marked sites. Both the biased and
the uniform critical versions are valid, including the empty center set. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory
open scoped ENNReal Classical BigOperators

theorem centerFiber_reads (A:Finset Site)(σ:A→Bool):ReadsColors (A:Set Site) (centerFiber A σ):=by
  intro u v eq
  have E:A.restrict u=A.restrict v:=funext (fun z=>eq z.property)
  change A.restrict u=σ ↔ A.restrict v=σ
  rw [E]

private theorem pair_split (p:Set.Icc (0:ℝ) 1){U V:Set Site}{E F:Set Config}
    (uf:U.Finite)(vf:V.Finite)(sep:Disjoint U V)(e:ReadsColors U E)(f:ReadsColors V F):
    (siteLaw p).real (E∩F)=(siteLaw p).real E*(siteLaw p).real F:=by
  let D:Bool→Set Site:= fun b=>if b then V else U
  let A:Bool→Set Config:= fun b=>if b then F else E
  have dis:Pairwise (fun i j=>Disjoint (D i) (D j)):=by
    intro i j ij
    cases i <;> cases j <;> first | exact False.elim (ij rfl) | exact sep | exact sep.symm
  have all:=siteLaw_iInter_eq_prod_of_disjoint_support p D dis
    (fun i=>by cases i <;> first | exact uf | exact vf) A
    (fun i=>by cases i <;> first | exact e | exact f)
  have both:(⋂i:Bool,A i)=E∩F:=by ext x; simp [Bool.forall_bool, A]
  rw [both] at all
  simpa only [Fintype.prod_bool,A,Bool.false_eq_true,ite_false,ite_true,mul_comm] using all

theorem center_mixture (p:Set.Icc (0:ℝ) 1)(A:Finset Site)
    (F:(A→Bool)→Set Config)(V:(A→Bool)→Set Site)
    (fin:∀σ,(V σ).Finite)(sep:∀σ,Disjoint (A:Set Site) (V σ))(obs:∀σ,ReadsColors (V σ) (F σ)):
    (siteLaw p).real {u | u∈F (A.restrict u)}=
      ∑σ:A→Bool,(siteLaw p).real (centerFiber A σ)*(siteLaw p).real (F σ):=by
  let G (σ:A→Bool) := centerFiber A σ ∩ F σ
  have union:(⋃ σ:A→Bool,G σ)={u|u∈F (A.restrict u)}:=by
    ext u
    constructor
    · intro h
      obtain ⟨σ,mem,hit⟩:=mem_iUnion.mp h
      change A.restrict u=σ at mem
      change u∈F (A.restrict u)
      rw [mem]
      exact hit
    · intro h
      exact mem_iUnion.mpr ⟨A.restrict u,rfl,h⟩
  have ds:Pairwise (Function.onFun Disjoint G):=by
    intro σ τ ne
    exact disjoint_left.mpr (fun x hx hy=>ne (hx.1.symm.trans hy.1))
  have meas (σ:A→Bool):MeasurableSet (G σ):=
    (centerFiber_measurable A σ).inter ((obs σ).measurableSet (fin σ))
  rw [←union,measureReal_iUnion_fintype ds meas]
  apply Finset.sum_congr rfl
  intro σ _
  exact pair_split p A.finite_toSet (fin σ) (sep σ) (centerFiber_reads A σ) (obs σ)

theorem uniform_center_mixture (p:Set.Icc (0:ℝ) 1)(hp:(p:ℝ)=1/2)(A:Finset Site)
    (F:(A→Bool)→Set Config)(V:(A→Bool)→Set Site)
    (fin:∀σ,(V σ).Finite)(sep:∀σ,Disjoint (A:Set Site) (V σ))(obs:∀σ,ReadsColors (V σ) (F σ)):
    (siteLaw p).real {u | u∈F (A.restrict u)}= (1/2:ℝ)^A.card * ∑σ:A→Bool,(siteLaw p).real (F σ):=by
  rw [center_mixture p A F V fin sep obs,Finset.mul_sum]
  simp_rw [centerFiber_half p hp]

#print axioms center_mixture
#print axioms uniform_center_mixture
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
end
