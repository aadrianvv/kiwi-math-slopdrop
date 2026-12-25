import KiwiLean.R404.Dec25CorridorSparseObstruction
import KiwiLean.R404.Dec25CorridorSeamOracle

/-! Local two-colour gluing without the global disk/near-critical comparison
stack. Construct the two bright arms in the ORIGINAL two reachable components
of the bounded box. The two opposite genuine arms come from the deterministic
triangular separator. The resulting gate relay works in an arbitrary
containing domain and simultaneously in both colours on the same board. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Corridor ArmMenger
open scoped Classical

private theorem truncate {W:Set Site}{c x a:Site}{r t:ℕ}(rt:r≤t)
    (near:x∈boxAround c r)(out:a∉boxAround c (t+1))(p:Walk W x a):
    ∃v∉boxAround c t,Walk (W∩boxAround c (t+1)) x v:=by
  obtain ⟨v,e,path⟩:=walk_first_hit_radius_prefix p
    ((show latticeDist c x≤r from near).trans (rt.trans (Nat.le_succ t))) out
  exact ⟨v,fun h=>(show ¬latticeDist c v≤t by omega) h,path⟩

private theorem rootArm {W:Set Site}{c x v:Site}{r t:ℕ}(rt:r≤t)
    (inside:x∈boxAround c r)(out:v∉boxAround c t)(path:Walk W x v):
    ∃e,latticeDist c e=t ∧ Walk ({w|Walk W x w}∩boxAround c t) x e:=by
  have p:= (path.restrict_of_component (V:={w|Walk W x w}) (fun _ z=>z)).mono inter_subset_right
  exact walk_first_hit_radius_prefix p ((show latticeDist c x≤r from inside).trans rt) out

theorem failed_gate_shell {w:Config}{c x y a b:Site}{r t:ℕ}(rt:r+2≤t)
    (xs:x∈boxAround c r)(ys:y∈boxAround c r)(far:a∉boxAround c (t+1))(far':b∉boxAround c (t+1))
    (p:Walk (openSites w) x a)(q:Walk (openSites w) y b)
    (miss:¬Walk (openSites w∩boxAround c (t+1)) x y):
    shellArms 2 w c (r+2) t:=by
  obtain ⟨v,vf,pv⟩:=truncate (by omega) xs far p
  obtain ⟨z,zf,qz⟩:=truncate (by omega) ys far' q
  obtain ⟨D⟩:=closed_pair_bundle (twoClosedArms_of_no_shortcut (by omega) (Nat.le_succ _) xs ys pv qz vf zf miss)
  let W:=openSites w∩boxAround c (t+1)
  let X: Set Site:={j|Walk W x j}∩boxAround c t
  let Y: Set Site:={j|Walk W y j}∩boxAround c t
  obtain ⟨e,he,pe⟩:=rootArm (by omega:r≤t) xs vf pv
  obtain ⟨f,hf,pf⟩:=rootArm (by omega:r≤t) ys zf qz
  have sep:Disjoint X Y:=Set.disjoint_left.mpr fun _ l h=>miss (l.1.trans h.1.symm)
  have pair:ColorArmBundle (Fin 2) (fun _=>openSites w) c r t :={
    region:=![X,Y]
    source:=![x,y]
    target:=![e,f]
    disjoint:=by intro i j ne;fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact sep | exact sep.symm
    colored:=by intro i;fin_cases i <;> exact fun _ h=>⟨h.1.target_mem.1,h.2⟩
    starts:=by intro i;fin_cases i <;> first | exact xs | exact ys
    ends:=by intro i;fin_cases i <;> first | exact he | exact hf
    walk:=by intro i;fin_cases i <;> first | exact pe | exact pf}
  exact ⟨annularJoin (recut pair (by omega) rt) (recut D (by omega) rt)⟩

def sameColour (b:Bool)(w:Config):Config:=if b then w else KiwiLean.R398.flipColors w

theorem sameColour_sites (w:Config)(b:Bool):openSites (sameColour b w)={z|w z=b}:=by
  ext z
  change sameColour b w z=true ↔ w z=b
  cases b <;> simp [sameColour,KiwiLean.R398.flipColors]

theorem physical_gate_relay {I:Type*}{D:Set Site}(u:Config)(b:Bool)(c:I→Site)(r h:ℕ)
    (width:r+2≤h)(buf:∀i,boxAround (c i) (h+1)⊆D)
    (safe:∀i,¬shellArms 2 u (c i) (r+2) h):
    Relay (D∩{z|u z=b}) (fun i=>boxAround (c i) r) (fun i=>boxAround (c i) (h+1)):=by
  intro i x xs y ys a af z zf p q
  let w:=sameColour b u
  have col:openSites w={z|u z=b}:=sameColour_sites u b
  have cap:Walk (openSites w∩boxAround (c i) (h+1)) x y:=by
    by_contra miss
    have pi:Walk (openSites w) x a:=by rw [col];exact p.mono inter_subset_right
    have qi:Walk (openSites w) y z:=by rw [col];exact q.mono inter_subset_right
    have g:=failed_gate_shell width xs ys af zf pi qi miss
    cases b
    · exact safe i ((flip_balanced u _ _ _).mp g)
    exact safe i g
  change Walk (D ∩ {v | u v = b}) x y
  apply cap.mono
  intro v hv
  exact ⟨buf i hv.2, col ▸ hv.1⟩

#print axioms failed_gate_shell
#print axioms physical_gate_relay
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

