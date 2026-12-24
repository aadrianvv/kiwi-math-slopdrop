import KiwiLean.R404.TriangularShortcutGrid
import KiwiLean.R404.TriangularAnnularTrialsHarris
import KiwiLean.R404.TriangularMultipointCutoff
import Mathlib.Combinatorics.Pigeonhole

/-! R404 SHORTCUTS §3: simultaneous control of the number of wide
disjoint intervals of any simple open path. Exact grid pigeonhole,
first exits and closed blocking give the estimate from ordinary
single-circuit RSW and a literal finite BK input. -/

noncomputable section

open Set Relation Function SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

def closedShortcutCircuit (c : Site) (t : ℕ) : Set Config :=
  {ω | ∃ C : AnnularCandidate c t, ∀ z ∈ C.boundary, ω z = false}

theorem measurableSet_closedShortcutCircuit (c : Site) (t : ℕ) :
    MeasurableSet (closedShortcutCircuit c t) := by
  apply ReadsColors.measurableSet (S := circuitTestBand c t) _ (finite_circuitTestBand _ _)
  intro ω ω' he
  have H (C : AnnularCandidate c t) (z : Site) (hz : z ∈ C.boundary) : ω z = ω' z :=
    he ⟨C.boundary_lower hz,C.boundary_subset_box hz⟩
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun z hz => (H C z hz).symm.trans (hC z hz)⟩
  · rintro ⟨C,hC⟩
    exact ⟨C,fun z hz => (H C z hz).trans (hC z hz)⟩

def shortcutOpenCrossing (c : Site) (s : ℕ) : Set Config :=
  {ω | OpenBetween ω (boxAround c s) {z | latticeDist c z = 8*s}}

theorem shortcutOpenCrossing_subset_not_closed_circuit (c : Site) {s : ℕ} (hs : 5 ≤ s) :
    shortcutOpenCrossing c s ⊆ (closedShortcutCircuit c (4*s))ᶜ := by
  rintro ω ⟨x,hx,y,hy,hw⟩ ⟨C,hC⟩
  have hxI : x ∈ C.inside := C.inner_box_inside (by omega)
    (show latticeDist c x ≤ (4*s)/4 from (show latticeDist c x ≤ s from hx).trans (by omega))
  have hyI : y ∉ C.inside := by
    intro hyInside
    have H : latticeDist c y ≤ 4*s := C.inside_subset_box hyInside
    have H' : latticeDist c y = 8*s := hy
    omega
  obtain ⟨z,hz,hzW,_⟩ := hw.split_at_circuit hxI hyI
  exact Bool.false_ne_true ((hC z hz).symm.trans (Walk.target_mem hzW))

def repeatedShortcutOpenCrossing (c : Site) (s k : ℕ) : Set Config :=
  {ω | Nonempty (ColorArmBundle (Fin k) (fun _ => openSites ω) c s (8*s))}

/-- Exact ordinary repeated BK needed here. Each witness can be
restricted to its finite arm support, which is already vertex
disjoint from the other witnesses. The event is not a bound for
many arbitrary path segments. -/
def ShortcutOpenCrossingBK (p : Set.Icc (0 : ℝ) 1) (c : Site) (s : ℕ) : Prop :=
  ∀ k, (siteLaw p).real (repeatedShortcutOpenCrossing c s k) ≤ (siteLaw p).real (shortcutOpenCrossing c s)^k

theorem measureReal_repeatedShortcutOpenCrossing_le (p : Set.Icc (0 : ℝ) 1) (c : Site)
    {s : ℕ} (hs : 5 ≤ s) {q : ℝ} (hC : q ≤ (siteLaw p).real (closedShortcutCircuit c (4*s)))
    (hBK : ShortcutOpenCrossingBK p c s) (k : ℕ) :
    (siteLaw p).real (repeatedShortcutOpenCrossing c s k) ≤ (1-q)^k := by
  have H := measureReal_mono (μ := siteLaw p) (shortcutOpenCrossing_subset_not_closed_circuit c hs)
  rw [measureReal_compl (measurableSet_closedShortcutCircuit _ _),probReal_univ] at H
  exact (hBK k).trans (pow_le_pow_left₀ measureReal_nonneg (by linarith only [H,hC]) _)

structure WideOpenPathSegments (ω : Config) (B s n : ℕ) where
  region : Fin n → Set Site
  source : Fin n → Site
  target : Fin n → Site
  disjoint : Pairwise (Disjoint on region)
  colored : ∀ i, region i ⊆ openSites ω
  starts : ∀ i, source i ∈ boxAround 0 B
  wide : ∀ i, 9*s < latticeDist (source i) (target i)
  walk : ∀ i, Walk (region i) (source i) (target i)

def manyWideOpenSegments (B s n : ℕ) : Set Config :=
  {ω | Nonempty (WideOpenPathSegments ω B s n)}

private theorem card_shortcutGrid (B s : ℕ) [Fintype (boxAround 0 (B/s+1))] :
    Fintype.card (boxAround 0 (B/s+1)) = (2*(B/s+1)+1)^2 := by
  rw [Set.fintypeCard_eq_ncard,ncard_boxAround]

theorem manyWideOpenSegments_subset_grid {B s n k : ℕ} (hs : 0 < s)
    (hn : (2*(B/s+1)+1)^2*k ≤ n) :
    manyWideOpenSegments B s n ⊆ ⋃ j : boxAround 0 (B/s+1),
      repeatedShortcutOpenCrossing (shortcutGridCenter s j.val) s k := by
  rintro ω ⟨A⟩
  let G := boxAround 0 (B/s+1)
  let _ : Fintype G := (finite_boxAround 0 _).fintype
  let _ : Nonempty G := ⟨⟨0,by change latticeDist _ _ ≤ _; rw [latticeDist_self]; exact Nat.zero_le _⟩⟩
  let f (i : Fin n) : G := ⟨shortcutGridIndex s (A.source i),shortcutGridIndex_mem_box hs (A.starts i)⟩
  obtain ⟨j,hj⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f
    (show Fintype.card G*k ≤ Fintype.card (Fin n) by
      simpa only [G,card_shortcutGrid,Fintype.card_fin] using hn)
  let J := {i : Fin n // f i = j}
  have hj' : k ≤ Fintype.card J := by simpa only [J,Fintype.card_subtype] using hj
  let pick (i : Fin k) : J := (Fintype.equivFin J).symm (Fin.castLE hj' i)
  let pick' (i : Fin k) : Fin n := (pick i).val
  have hi : Function.Injective pick' := by
    intro i i' he
    have H : Fin.castLE hj' i = Fin.castLE hj' i' :=
      (Fintype.equivFin J).symm.injective (Subtype.ext he)
    exact Fin.ext (congrArg (fun j : Fin (Fintype.card J) => j.val) H)
  let c := shortcutGridCenter s j.val
  have hNear (i : Fin k) : A.source (pick' i) ∈ boxAround c s := by
    have h := shortcutGridCenter_close hs (A.source (pick' i))
    have hj₁ : shortcutGridIndex s (A.source (pick' i)) = j.val :=
      congrArg Subtype.val (pick i).property
    rw [hj₁] at h
    exact h
  have hFar (i : Fin k) : A.target (pick' i) ∉ boxAround c (8*s) := by
    intro ht
    have h₁ : latticeDist (A.source (pick' i)) c ≤ s := by
      rw [latticeDist_comm]
      exact hNear i
    have h₂ : latticeDist c (A.target (pick' i)) ≤ 8*s := ht
    have h₃ := (latticeDist_triangle (A.source (pick' i)) c (A.target (pick' i))).trans
      (Nat.add_le_add h₁ h₂)
    have h₄ := A.wide (pick' i)
    omega
  have hP (i : Fin k) : ∃ u, latticeDist c u = 8*s ∧
      Walk (A.region (pick' i) ∩ boxAround c (8*s)) (A.source (pick' i)) u :=
    walk_first_hit_radius_prefix (A.walk (pick' i))
      ((show latticeDist c (A.source (pick' i)) ≤ s from hNear i).trans (by omega)) (hFar i)
  choose end' hEnd hWalk using hP
  apply mem_iUnion.mpr
  refine ⟨j,⟨⟨fun i => A.region (pick' i) ∩ boxAround c (8*s),fun i => A.source (pick' i),end',
    ?_,?_,hNear,hEnd,hWalk⟩⟩⟩
  · exact fun i i' h => (A.disjoint (fun e => h (hi e))).mono inter_subset_left inter_subset_left
  · exact fun i _ hz => ⟨A.colored (pick' i) hz.1,hz.2⟩

theorem measureReal_manyWideOpenSegments_le {B s n k : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (hs : 5 ≤ s) (hn : (2*(B/s+1)+1)^2*k ≤ n)
    {q : ℝ} (hC : ∀ j : boxAround 0 (B/s+1),
      q ≤ (siteLaw p).real (closedShortcutCircuit (shortcutGridCenter s j.val) (4*s)))
    (hBK : ∀ j : boxAround 0 (B/s+1), ShortcutOpenCrossingBK p (shortcutGridCenter s j.val) s) :
    (siteLaw p).real (manyWideOpenSegments B s n) ≤ (((2*(B/s+1)+1 : ℕ) : ℝ)^2)*(1-q)^k := by
  let _ : Fintype (boxAround 0 (B/s+1)) := (finite_boxAround 0 _).fintype
  let E (i : boxAround 0 (B/s+1)) := repeatedShortcutOpenCrossing (shortcutGridCenter s i.val) s k
  calc
    _ ≤ (siteLaw p).real (⋃ i, E i) := measureReal_mono (manyWideOpenSegments_subset_grid (by omega) hn)
    _ ≤ ∑ i, (siteLaw p).real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : boxAround 0 (B/s+1), (1-q)^k := Finset.sum_le_sum
      (fun i _ => measureReal_repeatedShortcutOpenCrossing_le p _ hs (hC i) (hBK i) k)
    _ = _ := by simp [ncard_boxAround]

#print axioms manyWideOpenSegments_subset_grid
#print axioms measureReal_manyWideOpenSegments_le

end KiwiLean.R404.Triangular
