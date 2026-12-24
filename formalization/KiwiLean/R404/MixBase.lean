import KiwiLean.R404.MixEnds
import KiwiLean.R404.RimFan

/-! # First contacts of the inner condition -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal Shore

variable {R T m h r n D : ℕ}

theorem base_cover (M : Mesh R m r n) (hp : 0 < h) (dp : 1 ≤ D)
    (size : 2*R ≤ 160*D*h) (rt : 2*R ≤ T) :
    frozen 0 0 T \ unsafeCut R m r n ⊆
      ⋃ g : Fin 4 → ↥(cutGrid R h D), base R m h (fun i => (g i).val) := by
  rintro ω ⟨hit,safe⟩
  obtain ⟨A,_⟩ := (at_origin ..).mp ((frozen_center ..).mp hit)
  have rp : 2 ≤ R := by have := M.mp;have := M.mr;have := M.rr;omega
  choose t far road using A.reaches
  have low (i : Fin 4) : latticeDist 0 (neighbor (A.direction i)) = 1 := by
    generalize A.direction i = x;fin_cases x <;> rfl
  have high (i : Fin 4) : latticeDist 0 (t i) = T := far i
  have slices (i : Fin 4) :
      Nonempty (Slice true R (A.region i) (neighbor (A.direction i)) (t i)) :=
    sliced (road i) (by simp [firstSide,low];omega) (by simp [firstSide,high];omega)
  let P i := (slices i).some
  let B : Threads ω {z | latticeDist 0 z = R} :=
    { A with
      region := fun i => (P i).region
      disjoint := fun {i j} e => (A.disjoint e).mono (P i).sub (P j).sub
      colored := fun i z hz => A.colored i z ((P i).sub hz)
      reaches := fun i => ⟨_,(P i).on_edge,(P i).walk⟩ }
  have col (i : Fin 4) : ∀ z ∈ A.region i, ω z = parityColor A.first i :=
    fun z hz => (A.colored i z hz).2
  have apart (i j : Fin 4) (ne : i ≠ j) (x) (hx : x ∈ (P i).region)
      (near : R ≤ latticeDist 0 x + m) (y) (hy : y ∈ (P j).region) :
      2*m < latticeDist x y := by
    have sm : latticeDist 0 x ≤ R := (P i).inside hx
    exact (P i).separated (P j) (A.disjoint ne) (col i) (col j)
      (.inl (by rw [low];omega)) (.inr (by rw [high];omega)) (.inl (by rw [low];omega))
      M safe hx near (by omega) hy
  have land (i : Fin 4) :
      Walk (B.region i ∩ insert (P i).hit (boxAround 0 (R-1))) (neighbor (B.direction i)) (P i).hit := by
    apply (P i).walk.mono
    intro x hx
    refine ⟨hx,?_⟩
    rcases (P i).stopped hx with e|lo
    · exact .inl e
    exact .inr (show latticeDist 0 x ≤ R-1 by have : latticeDist 0 x < R := lo;omega)
  obtain ⟨σ,ord,b,color⟩ := sorted_alternating rp B (fun i => (P i).hit) (fun i => (P i).on_edge) land
  obtain ⟨τ,g,K,loc⟩ := patches rp (fun i => (P (σ i)).on_edge) ord
    (fun i j ne => apart _ _ (σ.injective.ne ne) _ (P (σ i)).walk.target_mem
      (by rw [Slice.on_edge];omega) _ (P (σ j)).walk.target_mem)
    size hp dp b
  let a := τ.trans σ
  refine mem_iUnion.mpr ⟨g,⟨⟨K,B,a,fun i => (color (τ i)).trans (loc i).2,
    fun i => (P (a i)).inside,fun i j ne => apart _ _ (a.injective.ne ne),?_⟩⟩⟩
  intro i
  rw [(loc i).1]
  exact (P (a i)).walk

#print axioms base_cover
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
