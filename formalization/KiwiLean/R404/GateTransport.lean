import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R404.TriangularOrdinaryShieldOpen
import KiwiLean.R404.PartialHarris

/-! Transport a coloured path through a chain of mesh balls. Each
step uses a surrounding circuit and one short rectangle. These
increasing tests can overlap arbitrarily within one colour. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Relation KiwiLean.R398.Arm RectPivotal
open scoped Classical

def hop (c : Site) (m : ℕ) : Set Config :=
  openSurroundingCircuit c (8*m) ∩ horizontalRect c.1 c.2 (9*m) m

def route (L : Finset Site) (m : ℕ) (u v : Site) : Prop :=
  ReflTransGen (fun x y => y ∈ L ∧ latticeDist x y ≤ m) u v

def tube (L : Finset Site) (m : ℕ) : Set Site :=
  ⋃ c ∈ L, boxAround c (9*m)

def linked (L : Finset Site) (m : ℕ) : Set Config :=
  ⋂ c ∈ L, hop c m

theorem finite_tube (L : Finset Site) (m : ℕ) : (tube L m).Finite :=
  L.finite_toSet.biUnion fun _ _ => finite_boxAround _ _

private theorem hop_rect {c : Site} {m : ℕ} :
    axisRectangle c.1 c.2 (9*m) m ⊆ boxAround c (9*m) := by
  rintro z ⟨⟨a,b⟩,d,e⟩
  rw [boxAround_eq_prod]
  exact ⟨⟨by omega,b⟩,by omega,by omega⟩

private theorem hop_ring {c : Site} {m : ℕ} :
    boxAround c (8*m) ⊆ boxAround c (9*m) :=
  fun _ hz => (show latticeDist _ _ ≤ 8*m from hz).trans (by omega)

theorem hop_reads (c : Site) (m : ℕ) : ReadsColors (boxAround c (9*m)) (hop c m) := by
  intro ω ν he
  exact and_congr (readsColors_openSurroundingCircuit c (8*m)
    (he.mono (inter_subset_right.trans hop_ring)))
    (local_reads (local_horizontalRect ..) (he.mono hop_rect))

theorem hop_inc (c : Site) (m : ℕ) : IncreasingColors (hop c m) := by
  intro ω ν h up
  exact ⟨openSurroundingCircuit_increasing c _ h.1 up,
    upper_increasing (upper_horizontalRect ..) h.2 up⟩

theorem linked_reads (L : Finset Site) (m : ℕ) : ReadsColors (tube L m) (linked L m) := by
  intro ω ν he
  simp only [linked,mem_iInter]
  exact forall_congr' fun c => forall_congr' fun hc =>
    hop_reads c m (he.mono (fun _ hz => mem_iUnion₂.mpr ⟨c,hc,hz⟩))

theorem linked_inc (L : Finset Site) (m : ℕ) : IncreasingColors (linked L m) := by
  intro ω ν h up
  simp only [linked,mem_iInter] at h ⊢
  exact fun c hc => hop_inc c m (h c hc) up

theorem linked_strip {a : ℝ} (ap : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ (p : Icc (0:ℝ) 1) (m : ℕ), 3 ≤ m → StripWindow p a m →
      ∀ L : Finset Site, b^L.card ≤ (siteLaw p).real (linked L m) := by
  let b := min 1 ((a^41)^4 * a^(2*9+1))
  have bp : 0 < b := lt_min one_pos (by positivity)
  refine ⟨b,bp,min_le_left _ _,?_⟩
  intro p m hm window L
  have one (c : Site) : b ≤ (siteLaw p).real (hop c m) := by
    have ring : (a^41)^4 ≤ (siteLaw p).real (openSurroundingCircuit c (8*m)) :=
      window.open_circuit (by omega) c (by omega) (j:=20) (by omega) (by omega)
    have strip := window.horizontal (by omega) c.1 c.2
      (by omega : 0<9*m) (by omega : 0<m) (le_refl (9*m)) le_rfl
    apply (min_le_right _ _).trans
    exact (mul_le_mul ring strip (by positivity) measureReal_nonneg).trans
      (siteLaw_finite_harris p (finite_circuitTestBand ..) (axisRectangle_finite ..)
        (readsColors_openSurroundingCircuit ..) (local_reads (local_horizontalRect ..))
        (openSurroundingCircuit_increasing ..) (upper_increasing (upper_horizontalRect ..)))
  induction L using Finset.induction_on with
  | empty => simp [linked]
  | @insert c L notin ih =>
    have eq : linked (insert c L) m = hop c m ∩ linked L m := by
      ext ω
      simp [linked]
    rw [eq,Finset.card_insert_of_notMem notin,pow_succ']
    exact (mul_le_mul (one c) ih (pow_nonneg bp.le _) measureReal_nonneg).trans
      (siteLaw_finite_harris p (finite_boxAround ..) (finite_tube L m)
        (hop_reads c m) (linked_reads L m) (hop_inc c m) (linked_inc L m))

theorem linked_critical :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∀ m : ℕ, 3 ≤ m → ∀ L : Finset Site,
      b^L.card ≤ (siteLaw critical).real (linked L m) := by
  obtain ⟨a,ap,strips⟩ := record_critical_strip_windows
  obtain ⟨b,bp,b1,law⟩ := linked_strip ap
  exact ⟨b,bp,b1,fun m hm => law critical m hm (strips m)⟩

private theorem hop_step {ω : Config} {m : ℕ} (hm : 3 ≤ m) {U : Set Site} {a x c : Site}
    (free : boxAround c (9*m) ⊆ U) (far : a ∉ boxAround c (9*m))
    (near : latticeDist c x ≤ 2*m) (path : Walk (openSites ω ∩ U) a x) (h : ω ∈ hop c m) :
    ∃ y ∈ boxAround c m, Walk (openSites ω ∩ U) a y := by
  obtain ⟨⟨Q,openQ⟩,l,r,left,right,span⟩ := h
  have big : 20 ≤ 8*m := by omega
  have aOut : a ∉ Q.inside := fun ha => far (hop_ring (Q.inside_subset_box ha))
  have xIn : x ∈ Q.inside := Q.inner_box_inside big (near.trans (by omega))
  have close : l ∈ boxAround c m := by
    have h := span.1.2
    have := h.2.1
    rw [boxAround_eq_prod]
    exact ⟨⟨by omega,by omega⟩,by omega,h.2.2⟩
  have lIn : l ∈ Q.inside := Q.inner_box_inside big
    ((show latticeDist c l ≤ m from close).trans (by omega))
  have rOut : r ∉ Q.inside := by
    intro hr
    have box := Q.inside_subset_box hr
    rw [boxAround_eq_prod] at box
    have := box.1.2
    omega
  obtain ⟨s,hs,toS⟩ := hit_annular_boundary Q path.symm xIn aOut
  obtain ⟨t,ht,toT⟩ := hit_annular_boundary Q span lIn rOut
  have arc : Walk (openSites ω ∩ U) s t := (Q.val.walk_vertices hs ht).mono (V:=openSites ω ∩ U)
    (fun z hz => ⟨openQ hz,free (hop_ring (Q.boundary_subset_box hz))⟩)
  exact ⟨l,close,((path.trans toS).trans arc).trans
    (toT.symm.mono (V:=openSites ω ∩ U) (fun _ hz => ⟨hz.1,free (hop_rect hz.2)⟩))⟩

theorem linked_transfer {ω : Config} {m : ℕ} (hm : 3 ≤ m) {L : Finset Site}
    {U : Set Site} {a x u v : Site} (room : tube L m ⊆ U) (away : a ∉ tube L m)
    (way : route L m u v) (near : x ∈ boxAround u m)
    (path : Walk (openSites ω ∩ U) a x) (ok : ω ∈ linked L m) :
    ∃ y ∈ boxAround v m, Walk (openSites ω ∩ U) a y := by
  induction way with
  | refl => exact ⟨x,near,path⟩
  | @tail b c _ step ih =>
    obtain ⟨y,hy,toY⟩ := ih
    have sub : boxAround c (9*m) ⊆ tube L m := fun _ hz => mem_iUnion₂.mpr ⟨c,step.1,hz⟩
    have d := latticeDist_triangle c b y
    rw [latticeDist_comm c b] at d
    have cb := step.2
    have by' : latticeDist b y ≤ m := hy
    exact hop_step hm (sub.trans room) (fun ha => away (sub ha)) (by omega : latticeDist c y ≤ 2*m)
      toY (mem_iInter₂.mp ok c step.1)

#print axioms linked_critical
#print axioms linked_transfer
end KiwiLean.R404.Triangular.Nolin.Gates
