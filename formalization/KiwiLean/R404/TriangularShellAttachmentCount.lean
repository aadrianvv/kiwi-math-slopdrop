import KiwiLean.R404.TriangularGridOrient

/-! R404: translate attachments seen in a rotated crossing into
attachments in the one actual selected grid of the origin cluster.
Circuit replacement avoids any equivariance assumption on ties in
the selector. The resulting count is the actual shell layout count. -/

noncomputable section

open Set MeasureTheory Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def gridAttachedToOrigin {R t : ℕ} (b : GridBox R t) : Set Config :=
  {ω | ∃ D : AnnularCandidate (gridCenter t b.val) t,
    AnnularCandidate.select (gridCenter t b.val) t ω = some D ∧
    ∃ x ∈ D.boundary, x ∈ originCluster ω}

def gridActualCount {R t : ℕ} [Fact (0 < t)] : Config → ℝ :=
  trialCount (gridAttachedToOrigin (R := R) (t := t))

theorem trialCount_eq_card_subtype {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    (E : ι → Set α) (ω : α) : trialCount E ω = (Fintype.card {i // ω ∈ E i} : ℝ) := by
  rw [Fintype.card_subtype]
  unfold trialCount
  calc
    _ = ∑ i ∈ (Finset.univ : Finset ι).filter (fun i => ω ∈ E i), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : ω ∈ E i <;> simp [h]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_one]

theorem gridAttachedToOrigin_of_oriented {R t : ℕ} (hR : 0 < R)
    (swap turn : Bool) {ω : Config} {root : Site} (hroot : orientSite swap turn root ∈ originCluster ω)
    (henv : ∀ b : GridBox R t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    {b : GridBox R t} (h : orientConfig swap turn ω ∈ gridAttachedFrom root b) :
    ω ∈ gridAttachedToOrigin (gridBoxOrient swap turn b) := by
  obtain ⟨D,hDsel,x,hx,hw⟩ := h
  let D' := D.orient swap turn
  let center' := orientSite swap turn (gridCenter t b.val)
  have hopenD := (AnnularCandidate.select_some_spec hDsel).1
  have hD' : D'.boundary ⊆ openSites ω := by
    intro y hy
    let v := orientSite swap turn y
    have he : orientSite swap turn v = y := orientSite_involutive swap turn y
    have hv : v ∈ D.boundary := (D.val.orient_mem_vertices_iff swap turn v).mp (he.symm ▸ hy)
    have h' : ω (orientSite swap turn v) = true := hopenD hv
    rw [he] at h'
    exact h'
  have hxD : orientSite swap turn x ∈ D'.boundary := (D.val.orient_mem_vertices_iff swap turn x).mpr hx
  have hwalk : Walk (openSites ω) 0 (orientSite swap turn x) :=
    (mem_originCluster_iff_walk.mp hroot).trans (hw.orient_of_mapsTo swap turn
      (show Set.MapsTo _ (exteriorOpenForArm R (orientConfig swap turn ω)) (openSites ω) from
        fun _ hz => hz.1))
  have hzero : (0 : Site) ∉ boxAround center' t := by
    intro hz
    have hz' : (0 : Site) ∈ boxAround (gridCenter t (gridBoxOrient swap turn b).val) t := by
      change (0 : Site) ∈ boxAround (gridCenter t (orientSite swap turn b.val)) t
      rwa [← orientSite_gridCenter]
    have h' := ((gridBoxOrient swap turn b).property 0 hz').1
    rw [siteRadius_zero] at h'
    omega
  have hEnv' : AnnularCandidate.ExteriorEnvelope center' t := by
    have h' := henv (gridBoxOrient swap turn b)
    change AnnularCandidate.ExteriorEnvelope (gridCenter t (orientSite swap turn b.val)) t at h'
    rwa [← orientSite_gridCenter] at h'
  obtain ⟨C,hC,y,hy,hyw⟩ :=
    AnnularCandidate.selected_boundary_reachable_of_test hEnv' hD' hD' hxD hzero hwalk.symm
  change ∃ E : AnnularCandidate (gridCenter t (orientSite swap turn b.val)) t,
      AnnularCandidate.select (gridCenter t (orientSite swap turn b.val)) t ω = some E ∧
        ∃ x ∈ E.boundary, x ∈ originCluster ω
  rw [← orientSite_gridCenter]
  exact ⟨C,hC,y,hy,mem_originCluster_iff_walk.mpr hyw⟩

theorem gridAttachmentCountFrom_oriented_le_actual {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    (swap turn : Bool) {ω : Config} {root : Site} (hroot : orientSite swap turn root ∈ originCluster ω)
    (henv : ∀ b : GridBox R t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t) :
    gridAttachmentCountFrom (R := R) (t := t) root (orientConfig swap turn ω) ≤
      gridActualCount (R := R) (t := t) ω := by
  unfold gridAttachmentCountFrom gridActualCount
  rw [trialCount_eq_card_subtype,trialCount_eq_card_subtype]
  let D := {b : GridBox R t // orientConfig swap turn ω ∈ gridAttachedFrom root b}
  let A := {b : GridBox R t // ω ∈ gridAttachedToOrigin b}
  let f (b : D) : A := ⟨gridBoxOrient swap turn b.val,gridAttachedToOrigin_of_oriented hR swap turn hroot henv b.property⟩
  have hF : Injective f :=
    fun a b he => Subtype.ext (gridBoxOrient_injective swap turn (congrArg Subtype.val he))
  exact_mod_cast Fintype.card_le_of_injective f hF

theorem gridAttachedToOrigin_iff_localAttached {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    {ω : Config} (hshell : ω ∈ radialShell clusterRadius (R : ℝ))
    (i : Fin (gridSize (gridModeOf R t ω))) :
    ω ∈ gridAttachedToOrigin (gridPickedBox (gridModeOf R t ω) i) ↔
      (gridContourGeometry hR (gridModeOf R t ω)).LocalAttached (2*R) ω i := by
  let m := gridModeOf R t ω
  let G := gridContourGeometry hR m
  let b := gridPickedBox m i
  let C := gridPickedCandidate m i
  have hC : AnnularCandidate.select (gridCenter t b.val) t ω = some C :=
    (Option.some_get (gridPicked m i).property).symm
  have hG := gridContourGeometry_opened (t := t) hR ω
  have he (x : Site) (hx : x ∈ C.boundary) : x ∈ originCluster ω ↔ x ∈ G.localExteriorCluster (2*R) ω := by
    have h := G.mem_originCluster_iff_exterior hG (G.boundary_subset_exterior i hx)
    rwa [G.exteriorCluster_eq_local_on_shell hshell] at h
  constructor
  · rintro ⟨D,hD,x,hx,h⟩
    have hEq : C = D := Option.some.inj (hC.symm.trans hD)
    subst D
    exact ⟨x,hx,(he x hx).mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨C,hC,x,hx,(he x hx).mpr h⟩

theorem gridActualCount_eq_layout_card {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    {ω : Config} (hshell : ω ∈ radialShell clusterRadius (R : ℝ)) :
    gridActualCount (R := R) (t := t) ω =
      (Fintype.card {i : Fin (gridSize (gridModeOf R t ω)) //
        (gridContourGeometry hR (gridModeOf R t ω)).LocalAttached (2*R) ω i} : ℝ) := by
  let m := gridModeOf R t ω
  let A := {i : Fin (gridSize m) // (gridContourGeometry hR m).LocalAttached (2*R) ω i}
  let B := {b : GridBox R t // ω ∈ gridAttachedToOrigin b}
  let f (i : A) : B := ⟨gridPickedBox m i.val,
    (gridAttachedToOrigin_iff_localAttached hR hshell i.val).mpr i.property⟩
  have hf : Bijective f := by
    constructor
    · intro a b he
      have hb : gridPickedBox m a.val = gridPickedBox m b.val :=
        congrArg (fun x : B => x.val) he
      exact Subtype.ext (gridPickedBox_injective m hb)
    · intro b
      obtain ⟨C,hC,_,_,_⟩ := b.property
      have hb : (m b.val).isSome := by change (AnnularCandidate.select _ _ ω).isSome; simp [hC]
      let b' : GridPicked m := ⟨b.val,hb⟩
      let i := Fintype.equivFin (GridPicked m) b'
      have hi : gridPickedBox m i = b.val := by simp [i,gridPickedBox,gridPicked,b']
      have hB : ω ∈ gridAttachedToOrigin (gridPickedBox m i) := by rw [hi]; exact b.property
      exact ⟨⟨i,(gridAttachedToOrigin_iff_localAttached hR hshell i).mp hB⟩,Subtype.ext hi⟩
  rw [gridActualCount,trialCount_eq_card_subtype]
  exact_mod_cast (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem gridActualCount_eq_record_count {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    (henv : ∀ b : GridBox R t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    {ω : Config} {q : (gridExploration hR henv).Code}
    (hq : ω ∈ (gridExploration hR henv).record q) :
    gridActualCount (R := R) (t := t) ω = ((gridExploration hR henv).count q : ℝ) := by
  let X := gridExploration hR henv
  have hs := X.shell_of_mem hR hq
  have hqr := X.read_of_mem hq
  subst q
  rw [gridActualCount_eq_layout_card hR hs]
  have hloc := (X.layoutOf (X.read ω)).localExteriorCluster_eq_of_agrees (X.valid_and_agrees_of_mem hq).2
  change (Fintype.card {i : Fin (X.size (X.select ω)) //
      (X.layoutOf (X.read ω)).LocalAttached (2*R) ω i} : ℝ) =
    (Fintype.card {i : Fin (X.size (X.select ω)) //
      (X.layoutOf (X.read ω)).LocalAttached (2*R) (X.complete (X.read ω)) i} : ℝ)
  apply congrArg (fun n : ℕ => (n : ℝ))
  let e : {i : Fin (X.size (X.select ω)) // (X.layoutOf (X.read ω)).LocalAttached (2*R) ω i} ≃
      X.Active (X.read ω) := Equiv.subtypeEquivRight fun i => by
    unfold ReservoirGeometry.LocalAttached
    rw [hloc]
  refine @Fintype.card_congr _ _ ?_ ?_ e

#print axioms gridAttachedToOrigin_of_oriented
#print axioms gridAttachmentCountFrom_oriented_le_actual
#print axioms gridActualCount_eq_record_count

end KiwiLean.R404.Triangular
