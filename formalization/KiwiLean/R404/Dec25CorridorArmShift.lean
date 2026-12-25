import KiwiLean.R404.Dec25CorridorAnnularOrder
import KiwiLean.R404.TriangularArmTranslation

/-! Sliding the inner rhombus around inside a *fixed outer board*:
cuts seen at the old outer boundary force cyclic alternation at the
new, translated inner boundary. No rotational symmetry of the
configuration, nor any smooth exterior boundary, is being assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock
open scoped Classical

private theorem matching_back {D:Set Site}(c:Site){x y z t:Site}
    (h:connectors ((fun q=>c+q) ⁻¹' D) (-c+x) (-c+y) (-c+z) (-c+t)):
    connectors D x y z t :=by
  obtain ⟨A,B,a,b,g,p,q⟩:=h
  let f:=fun w:Site=>c+w
  refine ⟨f '' A,f '' B,?_,?_,?_,?_,?_⟩
  · exact fun _ ⟨w,hw,e⟩=>e ▸ a hw
  · exact fun _ ⟨w,hw,e⟩=>e ▸ b hw
  · apply disjoint_left.mpr
    rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,e⟩
    exact disjoint_left.mp g hv ((add_left_cancel e) ▸ hw)
  · simpa only [add_neg_cancel_left] using (p.add_left c (V:=f '' A) (fun w h=>⟨w,h,rfl⟩))
  · simpa only [add_neg_cancel_left] using (q.add_left c (V:=f '' B) (fun w h=>⟨w,h,rfl⟩))

theorem shifted_tails {D T:Set Site}{p q e:Fin 4→Site}{P:Fin 4→Set Site}{s:ℕ}{u:Config}{w:Bool}
    (c:Site)(sp:1≤s)(small:boxAround c (s+1)⊆D)
    (start:∀i,latticeDist c (p i)≤s+1)(distal:∀i,s+1<latticeDist c (q i))
    (walk:∀i,Walk (P i) (p i) (q i))(off:Pairwise fun i j=>Disjoint (P i) (P j))
    (sub:∀i,P i⊆D)(col:∀i z,z∈P i→u z=parityColor w i)
    (edge:∀i,adjacent (q i) (e i))(ex:∀i,e i∉D)(target:∀i,(-c+e i)∈T)
    (last:∀i,u (e i)=parityColor w i)(inj:Function.Injective e)
    (miss:¬connectors D (q 0) (q 2) (q 1) (q 3)):
    Nonempty (InnerOrdered s T (shiftConfig c u)):=by
  let f:=fun z:Site=>c+z
  let rel:=fun z:Site=>-c+z
  have id' (z):f (rel z)=z:=add_neg_cancel_left _ _
  have dist' (z):latticeDist 0 (rel z)=latticeDist c z:=by
    simpa only [neg_add_cancel] using latticeDist_add_left (-c) c z
  apply ordered_tails (D:=f ⁻¹' D) (p:=rel ∘ p) (q:=rel ∘ q) (e:=rel ∘ e)
    (P:=fun i=>f ⁻¹' P i) (w:=w) sp
  · intro z hz
    apply small
    change latticeDist c (c+z) ≤ s+1
    have H:=latticeDist_add_left c 0 z
    rw [add_zero] at H
    exact H.trans_le hz
  · intro i
    exact (dist' _).trans_le (start i)
  · intro i
    exact (distal i).trans_eq (dist' _).symm
  · intro i
    apply (walk i).add_left (-c)
    intro z hz
    change f (rel z)∈P i
    rw [id']
    exact hz
  · exact fun i j n=>Disjoint.preimage f (off n)
  · exact fun i=>preimage_mono (sub i)
  · exact fun i z h=>col i (f z) h
  · exact fun i=>(adjacent_add_left_iff (-c) _ _).mpr (edge i)
  · intro i h
    apply ex i
    change f (rel (e i))∈D at h
    rwa [id'] at h
  · exact target
  · intro i
    exact (congrArg u (id' _)).trans (last i)
  · exact (fun _ _ h=>inj (add_left_cancel h))
  · exact fun h=>miss (matching_back c h)

#print axioms shifted_tails
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end


