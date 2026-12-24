import KiwiLean.R404.Dec23PeriodicContactGates
import KiwiLean.R404.Dec23PeriodicChartLaw
/-! Remove a finite periodic cutoff using a genuinely observable bounded
connection, not an assumed continuum or torus-to-plane comparison. A
failed bounded rooted path together with genuine connectivity forces
the very same root to hit the outer wall in either model. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Function MeasureTheory Pivotal
open scoped ENNReal Classical
variable {Γ ι:Type*} [AddCommGroup Γ]
def boundedRoot (U:Set Site)(a:Site)(u:ι→Site):Set Config:=
  {w|∀j,Walk (openSites w∩U) a (u j)}
def planeRoot (a:Site)(u:ι→Site):Set Config:={w|∀j,Walk (openSites w) a (u j)}
def periodicRoot (π:Site→+Γ)(a:Site)(u:ι→Site):Set (Γ→Bool):=
  {w|∀j,projectedConnection π {π a} {π (u j)} w}

theorem together_iff_root (π:Site→+Γ)(tags:ι→Site)(z:ι)(w:Γ→Bool):together π tags w ↔ w∈periodicRoot π (tags z) tags:=by
  constructor
  · exact fun h j=>h z j
  · intro h a b
    obtain ⟨x,xe,l⟩:=lift_link_from_tag π w (tags z) {π (tags a)} (h a)
    obtain ⟨y,ye,r⟩:=lift_link_from_tag π w (tags z) {π (tags b)} (h b)
    exact ⟨x,xe,y,ye,l.symm.trans r⟩

theorem bounded_read (U:Set Site)(a:Site)(u:ι→Site):ReadsSites U (boundedRoot U a u):=by
  intro w v eq
  have move {b e:Config}(agree:∀x∈U,b x=e x)(h:b∈boundedRoot U a u):e∈boundedRoot U a u:=by
    intro j
    have subset : openSites b∩U ⊆ openSites e∩U := by
      intro x hx
      exact ⟨(agree x hx.2).symm.trans hx.1,hx.2⟩
    exact (h j).mono subset
  exact ⟨move eq,move (fun x hx=>(eq x hx).symm)⟩

theorem bounded_subset_plane (U:Set Site)(a:Site)(u:ι→Site):boundedRoot U a u⊆planeRoot a u:=
  fun _ h j=>(h j).mono inter_subset_left

theorem bounded_subset_periodic (π:Site→+Γ)(U:Set Site)(a:Site)(u:ι→Site):
    {w|broadcast π w∈boundedRoot U a u}⊆periodicRoot π a u:=
  fun _ h j=>⟨a,rfl,u j,rfl,(h j).mono inter_subset_left⟩

theorem price_bounded (π:Site→+Γ){U:Set Site}(fin:U.Finite)(chart:Set.InjOn π U)(a:Site)(u:ι→Site)(p:Icc (0:ℝ) 1):
    (quotientBits Γ p).real {w|broadcast π w∈boundedRoot U a u}=(siteLaw p).real (boundedRoot U a u):=
  chart_probability π fin chart (bounded_read U a u) p

theorem escape_prefix {U F:Set Site}{a b:Site}(h:Walk F a b)(inside:a∈U)(no:¬Walk (F∩U) a b):
    ∃x, x∉U ∧ Walk F a x:=by
  rcases h.stay_or_first_exit inside with yes|⟨y,x,w,e,hx,out⟩
  · exact (no yes).elim
  · exact ⟨x,out,(w.mono inter_subset_left).tail e hx⟩

theorem planar_failed_cut (a c:Site)(tags:ι→Site)(N:ℕ)(inside:a∈boxAround c N){w:Config}
    (glob:w∈planeRoot a tags)(failed:w∉boundedRoot (boxAround c N) a tags):
    ∃b,b∉boxAround c N ∧ Walk (openSites w) a b:=by
  by_contra! h
  apply failed
  intro j
  by_contra no
  obtain ⟨b,out,yes⟩:=escape_prefix (glob j) inside no
  exact h b out yes

theorem periodic_failed_cut (π:Site→+Γ)(a c:Site)(tags:ι→Site)(N:ℕ)(inside:a∈boxAround c N)
    (all:∀j,tags j∈boxAround c N)(chart:Set.InjOn π (boxAround c N)){w:Γ→Bool}
    (glob:w∈periodicRoot π a tags)(failed:broadcast π w∉boundedRoot (boxAround c N) a tags):
    ∃b,b∉boxAround c N ∧ Walk (openSites (broadcast π w)) a b:=by
  by_contra! no
  apply failed
  intro j
  obtain ⟨b,eq,path⟩:=lift_link_from_tag π w a {π (tags j)} (glob j)
  have bin:b∈boxAround c N:=by by_contra out;exact no b out path
  have same:b=tags j:=chart bin (all j) eq
  rw [←same]
  by_contra miss
  obtain ⟨d,out,cross⟩:=escape_prefix path inside miss
  exact no d out cross

#print axioms price_bounded
#print axioms periodic_failed_cut
end KiwiLean.R404.Triangular.PeriodicPlateau