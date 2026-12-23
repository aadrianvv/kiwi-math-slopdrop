import KiwiLean.R404.Dec23PeriodicProjectedPivot
import KiwiLean.R404.TriangularPivotalProducts
/-! Genuine finite-quotient connectivity forces ordinary inner and outer
arm gates from every separated tag. The opened pivotal coordinate may
lie anywhere else; it is erased once it is outside the actual read set.
No continuum cluster or numerical bound is used in this geometry. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Function Pivotal
open scoped Classical
variable {Γ:Type*} [AddCommGroup Γ]

theorem lift_link_from_tag (π:Site→+Γ) (w:Γ→Bool)(a:Site)(B:Set Γ)
    (link:projectedConnection π {π a} B w):
    ∃b:Site,π b∈B ∧ Walk (openSites (broadcast π w)) a b:=by
  obtain ⟨x,hx,y,hy,path⟩:=link
  let z:=a-x
  have eq:π x=π a:=hx
  have zero:π z=0:=by dsimp only [z];rw [map_sub,eq,sub_self]
  have yes:=path.add_left z (V:=openSites (broadcast π w)) (by
    intro u hu;change w (π (z+u))=true;rw [map_add,zero,zero_add];exact hu)
  have st:z+x=a:=sub_add_cancel _ _
  exact ⟨z+y,by rwa [map_add,zero,zero_add],st ▸ yes⟩

theorem link_tag_gates (π:Site→+Γ) (w:Γ→Bool)(a:Site)(B:Set Γ){s t:ℕ}(sp:1≤s)(st:s≤t)
    (apart:Disjoint (boxAround a t) (π ⁻¹' B))(link:projectedConnection π {π a} B w):
    broadcast π w ∈fullPlaneArm a t ∧ OpenAnnulus (broadcast π w) a s t:=by
  obtain ⟨b,hb,path⟩:=lift_link_from_tag π w a B link
  have out:b∉boxAround a t:=fun h=>Set.disjoint_left.mp apart h hb
  have gt:t<latticeDist a b:=Nat.lt_of_not_ge out
  refine ⟨⟨b,gt.le,path⟩,?_⟩
  have self:a∈boxAround a (s-1):=by simp [boxAround,latticeDist_self]
  obtain ⟨v,hv,P⟩:=walk_first_hit_radius_prefix path (show a∈boxAround a t by simp [boxAround,latticeDist_self]) out
  obtain ⟨u,hu,Q⟩:=after_last_inner sp P self (show v∉boxAround a (s-1) from fun e=>(show ¬latticeDist a v≤s-1 by omega) e)
  exact ⟨u,v,hu,hv,by simpa only [inter_assoc] using Q⟩

theorem erase_outside_chart (π:Site→+Γ) (w:Γ→Bool)(i:Γ)(b:Bool){U:Set Site}{E:Set Config}
    (read:ReadsSites U E)(off:∀x∈U,π x≠i):
    broadcast π (update w i b)∈E ↔ broadcast π w∈E:=by
  apply read;intro x hx
  simp only [broadcast,Function.comp_apply,Function.update_of_ne (off x hx)]

def together {ι:Type*}(π:Site→+Γ)(tags:ι→Site)(w:Γ→Bool):Prop:=
  ∀u v,projectedConnection π {π (tags u)} {π (tags v)} w

theorem lost_pair {ι:Type*}(π:Site→+Γ)(tags:ι→Site)(w:Γ→Bool)(i:Γ)
    (yes:together π tags (update w i true))(no:¬together π tags (update w i false)):
    ∃u v,projectedConnection π {π (tags u)} {π (tags v)} (update w i true) ∧
        ¬projectedConnection π {π (tags u)} {π (tags v)} (update w i false):=by
  classical
  by_contra! h
  exact no (fun u v=>h u v (yes u v))

theorem open_tag_on_original {ι:Type*}(π:Site→+Γ)(tags:ι→Site)(w:Γ→Bool)(i:Γ)
    (yes:together π tags (update w i true))(u v:ι){t:ℕ}(tp:1≤t)
    (apart:Disjoint (boxAround (tags u) t) (π ⁻¹' {π (tags v)}))
    (off:∀x∈boxAround (tags u) t,π x≠i):
    broadcast π w∈fullPlaneArm (tags u) t:=by
  apply (erase_outside_chart π w i true (reads_fullPlaneArm _ _) off).mp
  exact (link_tag_gates π _ (tags u) {π (tags v)} (s:=1) le_rfl tp apart (yes u v)).1

#print axioms lift_link_from_tag
#print axioms link_tag_gates
#print axioms lost_pair
end KiwiLean.R404.Triangular.PeriodicPlateau