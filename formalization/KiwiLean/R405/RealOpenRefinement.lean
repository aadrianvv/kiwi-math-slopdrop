import KiwiLean.R405.RealCoverTransport
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff
/-! # The real structure descends to any continuous open intermediate factor
On the actual regular covering, the fibre relation of an open refinement is
both closed (Hausdorff target) and open (one injective sheet of the original
projection suffices). Propagate the one marked real fibre conclusion along
the *same paths* and their reflected images. No intermediate field, algebraic
generator, ramification class, or choice of a second sheet action is needed. -/
namespace KiwiLean.R405
open Set Filter Function Topology unitInterval
noncomputable section
variable {X Y Z:Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {p:X→Y} {b:Y}

theorem clopen_open_factor_relation [T2Space Z] (cov:IsCoveringMap p)
    (k:X→Z) (ck:Continuous k) (ok:IsOpenMap k)
    (factor:∀x y,k x=k y→p x=p y) :
    IsClopen {v:coverSquare p | k v.1.1=k v.1.2} := by
  let A:=fun v:coverSquare p=>k v.1.1
  let B:=fun v:coverSquare p=>k v.1.2
  have ca:Continuous A:=ck.comp (continuous_fst.comp continuous_subtype_val)
  have cb:Continuous B:=ck.comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨isClosed_eq ca cb,isOpen_iff_mem_nhds.mpr ?_⟩
  intro v hv
  obtain ⟨e,he,eq⟩:=cov.isLocalHomeomorph v.1.1
  have inj:InjOn p e.source:=eq.symm ▸ e.injOn
  let V:=k '' e.source
  have op:IsOpen V:=ok _ e.open_source
  have ax:A v∈V:=⟨_,he,rfl⟩
  have bx:B v∈V:=show B v∈V from (show A v=B v from hv) ▸ ax
  filter_upwards [ca.continuousAt.eventually_mem (op.mem_nhds ax),
    cb.continuousAt.eventually_mem (op.mem_nhds bx)] with w ha hb
  obtain ⟨x,hx,ex⟩:=ha
  obtain ⟨y,hy,ey⟩:=hb
  have e':p x=p y:=((factor _ _ ex).trans w.2).trans (factor _ _ ey).symm
  exact ex.symm.trans ((congrArg k (inj hx hy e')).trans ey)

private theorem paired_path_ends {S:Type*} [TopologicalSpace S] {A:Set S}
    (cl:IsClopen A) (L:C(I,S)) : L 0∈A ↔ L 1∈A := by
  have H:=cl.preimage L.continuous
  rcases isClopen_iff.mp H with h|h
  · change (0:I)∈L ⁻¹' A ↔ (1:I)∈L ⁻¹' A
    rw [h];simp
  · change (0:I)∈L ⁻¹' A ↔ (1:I)∈L ⁻¹' A
    rw [h];simp

/-- Descend actual fibre equality at *every* target value in the good
covering, not just at the regular real basepoint. -/
theorem real_open_factor_every_fibre [T2Space Z] [PathConnectedSpace X] (cov:IsCoveringMap p)
    [Finite (coverFibre p b)] {J:X→X} {j:Y→Y}
    (cJ:Continuous J) (cj:Continuous j) (sq:Semiconj p J j) (base:j b=b) (ri:Involutive J)
    (o:coverFibre p b) (o0:J o=o) (only:∀a:coverFibre p b,J a=a→a=o)
    (k:X→Z) (ck:Continuous k) (ok:IsOpenMap k)
    (factor:∀x y,k x=k y→p x=p y) : ∀u v,k u=k v → k (J u)=k (J v) := by
  let R:Set (coverSquare p):={w|k w.1.1=k w.1.2}
  have cl:IsClopen R:=clopen_open_factor_relation cov k ck ok factor
  let E:Setoid (coverFibre p b):=Setoid.ker (fun x:coverFibre p b=>k x.1)
  have oval := clopen_square_real_descent cov cJ cj sq base ri o o0 only R cl E (fun _ _=>Iff.rfl)
  let refl:coverSquare p→coverSquare p:=fun z=>⟨(J z.1.1,J z.1.2),
    (sq _).trans ((congrArg j z.2).trans (sq _).symm)⟩
  have cr:Continuous refl:=((cJ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (cJ.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  intro u v eq
  let L:=PathConnectedSpace.somePath u o.1
  let γ:C(I,Y):=⟨fun s=>p (L s),cov.continuous.comp L.continuous⟩
  have v0:γ 0=p v:=(congrArg p L.source).trans (factor _ _ eq)
  let B:=cov.liftPath γ v v0
  have b0:B 0=v:=cov.liftPath_zero ..
  have lift (s:I):p (B s)=p (L s):=congrFun (cov.liftPath_lifts γ v v0) s
  let e:coverFibre p b:=⟨B 1,(lift 1).trans ((congrArg p L.target).trans o.2)⟩
  let D:C(I,coverSquare p):=⟨fun s=>⟨(L s,B s),(lift s).symm⟩,
    (L.continuous.prodMk B.continuous).subtype_mk _⟩
  have h0:D 0=⟨(u,v),factor _ _ eq⟩:=Subtype.ext (Prod.ext L.source b0)
  have h1:D 1=twoSheets o e:=Subtype.ext (Prod.ext L.target rfl)
  have m0:D 0∈R:=by rw [h0];exact eq
  have m1:= (paired_path_ends cl D).mp m0
  rw [h1] at m1
  have mr:refl (D 1)∈R:=by rw [h1];exact (oval o e).mpr m1
  have z:= (paired_path_ends cl ((⟨refl,cr⟩:C(coverSquare p,coverSquare p)).comp D)).mpr mr
  change refl (D 0)∈R at z
  rw [h0] at z
  exact z

/-- Return from the dense regular locus to *every* pair of actual source
points, including multiple or critical fibres: continuity and openness of
the original factor guarantee simultaneous approximation. -/
theorem extend_reflected_fibres [T2Space Z] (k:X→Z) (ck:Continuous k) (ok:IsOpenMap k)
    (J:X→X) (cj:Continuous J) (U:Set X) (du:Dense U)
    (sat:∀x∈U,∀y,k x=k y→y∈U)
    (reg:∀x∈U,∀y∈U,k x=k y→k (J x)=k (J y)) :
    ∀x y,k x=k y→k (J x)=k (J y) := by
  intro x y he
  by_contra ne
  obtain ⟨V,W,cV,cW,xV,yW,dis⟩:=t2_separation ne
  let A:=(k∘J) ⁻¹' V
  let B:=(k∘J) ⁻¹' W
  have aopen:IsOpen A:=cV.preimage (ck.comp cj)
  have bopen:IsOpen B:=cW.preimage (ck.comp cj)
  let N:=A∩k ⁻¹' (k '' B)
  have openN:IsOpen N:=aopen.inter ((ok _ bopen).preimage ck)
  have xn:x∈N:=⟨xV,⟨y,yW,he.symm⟩⟩
  obtain ⟨a,aU,aN⟩:=du.exists_mem_open openN ⟨x,xn⟩
  obtain ⟨c,cB,ce⟩:=aN.2
  have rc:=reg a aU c (sat _ aU _ ce.symm) ce.symm
  have inW:k (J c)∈W:=cB
  have inV:k (J a)∈V:=aN.1
  exact Set.disjoint_left.mp dis inV (by rw [rc];exact inW)

#print axioms clopen_open_factor_relation
#print axioms real_open_factor_every_fibre
#print axioms extend_reflected_fibres
end
end KiwiLean.R405
