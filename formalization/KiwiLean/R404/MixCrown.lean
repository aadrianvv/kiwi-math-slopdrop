import KiwiLean.R404.MixBase

/-! # Last contacts from a wildcard annular test -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal Shore

variable {R T m h r n D s : ℕ}

theorem crown_cover (charts : DomainCharts) (M : Mesh R m r n) (hp : 0 < h) (dp : 1 ≤ D)
    (size : 2*R ≤ 160*D*h) (sr : 2*s ≤ R) (rt : 2*R ≤ T) :
    frozen 0 s T \ unsafeCut R m r n ⊆
      ⋃ g : Fin 4 → ↥(cutGrid R h D), crown R T m h (fun i => (g i).val) := by
  rintro ω ⟨⟨ν,h,hit⟩,free⟩
  have eq {x : Site} (hx : s < latticeDist 0 x) : ω x = ν x := by
    by_contra ne;exact Bool.false_ne_true (h x hx.not_ge (Ne.symm ne))
  have safe : ν ∉ unsafeCut R m r n := mt (unsafe_reads M ω ν (fun x hx =>
    eq (by have := hx.1;omega))).mpr free
  obtain ⟨A,loc⟩ := (at_origin ..).mp hit
  have rp : 2 ≤ R := by have := M.mp;have := M.mr;have := M.rr;omega
  choose t high road using first_contact (by omega : 2 ≤ T) A loc
  obtain ⟨α,order,b,color⟩ := sorted_alternating (by omega : 2 ≤ T) A t high road
  have low (i : Fin 4) : latticeDist 0 (neighbor (A.direction i)) = 1 := by
    generalize A.direction i = x;fin_cases x <;> rfl
  have slices (i : Fin 4) :
      Nonempty (Slice false R (A.region i) (t i) (neighbor (A.direction i))) :=
    sliced ((road i).mono inter_subset_left).symm
      (by simp [firstSide,high];omega) (by simp [firstSide,low];omega)
  let P i := (slices i).some
  have col (i : Fin 4) : ∀ z ∈ A.region i, ν z = parityColor A.first i :=
    fun z hz => (A.colored i z hz).2
  have apart (i j : Fin 4) (ne : i ≠ j) (x) (hx : x ∈ (P i).region)
      (near : latticeDist 0 x ≤ R + m) (y) (hy : y ∈ (P j).region) :
      2*m < latticeDist x y := by
    have sm : R ≤ latticeDist 0 x := (P i).outside x hx
    exact (P i).separated (P j) (A.disjoint ne) (col i) (col j)
      (.inr (by rw [high];omega)) (.inl (by rw [low];omega)) (.inr (by rw [high];omega))
      M safe hx (by omega) near hy
  have away (i j : Fin 4) (ne : i ≠ j) : Disjoint (P i).region (P j).region :=
    (A.disjoint ne).mono (P i).sub (P j).sub
  let V : Passages R T (fun i => (P (α i)).hit) (fun i => t (α i)) :=
    ⟨fun i => (P (α i)).region,fun i => (P (α i)).sub.trans (loc _),by
      intro i x hx
      rcases (P (α i)).stopped hx with e|lo
      · exact .inl e
      exact .inr (not_le.mpr (show R < latticeDist 0 x from lo)),
      fun _ _ ne => away _ _ (α.injective.ne ne),fun i => (P (α i)).walk.symm⟩
  obtain ⟨σ,ord,c,pattern⟩ := V.order charts rp (by omega) (fun _ => Slice.on_edge _)
    (fun _ => high _) order b
  let a := σ.trans α
  obtain ⟨τ,g,K,mark⟩ := patches rp (fun i => (P (a i)).on_edge) ord
    (fun i j ne => apart _ _ (a.injective.ne ne) _ (P (a i)).walk.target_mem
      (by rw [Slice.on_edge];omega) _ (P (a j)).walk.target_mem)
    size hp dp c
  let f := τ.trans a
  refine mem_iUnion.mpr ⟨g,⟨⟨K,fun i => (P (f i)).region,?_,?_,
    fun i j ne => away _ _ (f.injective.ne ne),fun i j ne => apart _ _ (f.injective.ne ne),?_⟩⟩⟩
  · intro i x hx
    have out := (P (f i)).outside x hx
    exact ⟨loc _ ((P (f i)).sub hx),not_le.mpr (show R-1 < latticeDist 0 x by omega)⟩
  · intro i x hx
    have out := (P (f i)).outside x hx
    rw [eq (by omega : s < latticeDist 0 x),col _ _ ((P (f i)).sub hx)]
    exact (color (σ (τ i))).trans ((pattern (τ i)).trans (mark i).2)
  intro i
  rw [(mark i).1]
  exact ⟨_,high _,(P (f i)).walk⟩

#print axioms crown_cover
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
