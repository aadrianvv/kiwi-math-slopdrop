import KiwiLean.R404.Dec23PeriodicMajorityReroute
import KiwiLean.R404.TriangularMultipointCutoff
/-! Remove the unbounded-plane read from an arbitrary family of ordinary
two-terminal link tests, uniformly at ALL Bernoulli biases. Every link,
including ones using the infinite cluster, stabilizes simultaneously on one
genuine monochrome exterior ring. Conditioning on an arbitrary event inside
the starting scale incurs exactly its true probability factor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PlaneFusion
open Set MeasureTheory Pivotal PeriodicPlateau
open scoped ENNReal Classical

def diskLinks {ι:Type*}(D E:ι→Set Site):Set Config:={w|∀i,OpenBetween w (D i) (E i)}
def boxedLinks {ι:Type*}(U:Set Site)(D E:ι→Set Site):Set Config:=
  {w|∀i,∃x∈D i,∃y∈E i,Walk (openSites w∩U) x y}
theorem boxed_subset {ι:Type*}(U:Set Site)(D E:ι→Set Site):boxedLinks U D E⊆diskLinks D E:=by
  intro w h i
  obtain ⟨x,xd,y,ye,walk⟩:=h i
  exact ⟨x,xd,y,ye,walk.mono inter_subset_left⟩
theorem boxed_measurable {ι:Type*}[Countable ι](U:Set Site)(D E:ι→Set Site):MeasurableSet (boxedLinks U D E):=by
  have single (x y:Site):MeasurableSet {w:Config|Walk (openSites w∩U) x y}:=by
    apply measurableSet_walk
    intro z
    by_cases hz:z∈U
    · change MeasurableSet {w:Config|w z=true ∧ z∈U}
      simp only [hz,and_true]
      change MeasurableSet ((fun w:Config=>w z) ⁻¹' ({true}:Set Bool))
      exact (measurableSet_singleton true).preimage (measurable_pi_apply z)
    · simp [Set.mem_inter_iff,hz]
  have eq:boxedLinks U D E=⋂i,⋃x:D i,⋃y:E i,{w:Config|Walk (openSites w∩U) x y}:=by
    ext w
    simp [boxedLinks]
  rw [eq]
  exact MeasurableSet.iInter fun i=>MeasurableSet.iUnion fun x=>MeasurableSet.iUnion fun y=>single x y

theorem exterior_ring_localizes {ι:Type*}{D E:ι→Set Site}{c:Site}{t n N:ℕ}(wide:20≤t)
    (room:annularTrialScale t n≤N)(marks:∀i,D i⊆boxAround c (t/4) ∧ E i⊆boxAround c (t/4)):
    diskLinks D E \ boxedLinks (boxAround c N) D E ⊆ noRing c t n:=by
  intro w h
  refine mem_iInter.mpr ?_
  intro i rim
  apply h.2
  intro j
  obtain ⟨x,xd,y,ye,walk⟩:=h.1 j
  let a:=annularTrialScale t i.val
  have ta:t≤a:=Nat.le_mul_of_pos_right _ (by positivity)
  have last:a≤N:=(annularTrialScale_mono t i.isLt.le).trans room
  have xy {x:Site}(h:x∈boxAround c (t/4)):x∈boxAround c (a/4):=(show latticeDist c x≤t/4 from h).trans (Nat.div_le_div_right ta)
  let π:=AddMonoidHom.id Site
  have iso:Set.InjOn π (boxAround c a):=fun _ _ _ _ he=>he
  have link:projectedConnection π {π x} {π y} w:=⟨x,rfl,y,rfl,walk⟩
  have localPath:=bounded_of_periodic_ring π w iso (wide.trans ta) (xy ((marks j).1 xd)) (xy ((marks j).2 ye)) link rim
  exact ⟨x,xd,y,ye,localPath.mono (inter_subset_inter_right _ (fun _ hz=>(show latticeDist _ _≤a from hz).trans last))⟩

theorem finite_frame_relative_cost : ∃q:ℝ,0<q ∧ q≤1 ∧ ∀{ι:Type*}[Countable ι](p:Icc (0:ℝ) 1)(D E:ι→Set Site)
    {c:Site}{t n N:ℕ},20≤t→annularTrialScale t n≤N→(∀i,D i⊆boxAround c (t/4) ∧ E i⊆boxAround c (t/4))→
    ∀ A:Set Config,Pivotal.ReadsSites (boxAround c (t/4)) A→
    (siteLaw p).real (A∩diskLinks D E)-(siteLaw p).real (A∩boxedLinks (boxAround c N) D E)≤(siteLaw p).real A*(1-q)^n:=by
  obtain ⟨q,qp,q1,bound⟩:=uniform_many_rings
  refine ⟨q,qp,q1,?_⟩
  intro ι _ p D E c t n N wide fits marks A read
  have localRead:ReadsColors (boxAround c (t/4)) A:=fun {_ _} eq=>read _ _ (fun _ hx=>eq hx)
  have mA:=localRead.measurableSet (finite_boxAround _ _)
  have fit: A∩boxedLinks (boxAround c N) D E⊆A∩diskLinks D E:=inter_subset_inter_right _ (boxed_subset _ _ _)
  have incl:(A∩diskLinks D E)\(A∩boxedLinks (boxAround c N) D E)⊆A∩noRing c t n:=
    fun _ h=>⟨h.1.1,exterior_ring_localizes wide fits marks ⟨h.1.2,fun b=>h.2 ⟨h.1.1,b⟩⟩⟩
  have off:Disjoint (boxAround c (t/4)) (allTrialBits c t n):=by
    apply Set.disjoint_left.mpr
    intro x h b
    obtain ⟨i,bi⟩:=mem_iUnion.mp b
    have low:(annularTrialScale t i.val)/2≤latticeDist c x:=bi.1
    have high:latticeDist c x≤t/4:=h
    have large:t≤annularTrialScale t i.val:=Nat.le_mul_of_pos_right _ (by positivity)
    omega
  rw [←measureReal_sdiff fit (mA.inter (boxed_measurable _ _ _)) (measure_ne_top _ _)]
  apply (measureReal_mono incl (measure_ne_top _ _)).trans
  rw [measureReal_inter_of_reads p (finite_boxAround _ _) (finite_allTrialBits c t n) off read (failure_reads c t n)]
  exact mul_le_mul_of_nonneg_left (bound p c t n wide) measureReal_nonneg

#print axioms finite_frame_relative_cost
end KiwiLean.R404.Triangular.PlaneFusion
