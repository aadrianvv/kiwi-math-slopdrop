import KiwiLean.R404.GateOpen

/-! A pair of occupied gates forces two disjoint short four-arm tests
and a third test outside both short ones. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger RectPivotal
open scoped Classical

def hub3 (h : ℕ) : Site := (3*(h:ℤ),3*(h:ℤ))

variable {h : ℕ} {x y : Site}

theorem gate_four (hp : 1 ≤ h) (hx : x ∈ boxAround (hub3 h) h)
    {ω : Config} (yes : ω ∈ occupiedGate h x) {t : ℕ} (tp : 1 ≤ t) (th : t ≤ h) :
    FourBox ω x t := by
  simp only [hub3,boxAround,mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub] at hx
  have landed := cross_lands_at hp (s := 2*h) (a := 34*h) (by omega) (by omega)
    (x := x) (by omega) (by omega) (by omega) (by omega) yes.2
  have piv := landedSides_subset_pivotal (by omega : 0 < 4*(2*h)) x landed
  apply pivotal_four_near (by omega) (by omega) piv tp
  unfold nearestDepth horizontalDepth verticalDepth leftDepth rightDepth bottomDepth topDepth
  omega

def shortShell (x : Site) (d : ℕ) : Set Config :=
  if 16 ≤ d then phaseEvent 2 x 2 (d/8) else univ

def longShell (x : Site) (d h : ℕ) : Set Config :=
  if 2*(d+1) ≤ h then phaseEvent 2 x (2*(d+1)) h else univ

private theorem short_read (x : Site) (d : ℕ) :
    Pivotal.ReadsSites (boxAround x (d/8)) (shortShell x d) := by
  unfold shortShell
  split
  · exact fun _ _ he => shell_reads _ _ _ _ _ _ fun z hz => he z hz.1
  simp [Pivotal.ReadsSites]

private theorem long_read (x : Site) (d h : ℕ) :
    Pivotal.ReadsSites (boxAround x h ∩ (boxAround x (2*(d+1)-1))ᶜ) (longShell x d h) := by
  unfold longShell
  split
  · exact shell_reads _ _ _ _
  simp [Pivotal.ReadsSites]

theorem occupied_pair (hp : 1 ≤ h) (hx : x ∈ boxAround (hub3 h) h)
    (hy : y ∈ boxAround (hub3 h) h) :
    let d := latticeDist x y
    (siteLaw critical).real (occupiedGate h x ∩ occupiedGate h y) ≤
      (siteLaw critical).real (shortShell x d) * (siteLaw critical).real (shortShell y d) *
      (siteLaw critical).real (longShell x d h) := by
  intro d
  have size : d ≤ 2*h := by
    have a : latticeDist (hub3 h) x ≤ h := hx
    have b : latticeDist (hub3 h) y ≤ h := hy
    have c := latticeDist_triangle x (hub3 h) y
    rw [latticeDist_comm x (hub3 h)] at c
    dsimp [d]; omega
  have inc : occupiedGate h x ∩ occupiedGate h y ⊆
      (shortShell x d ∩ shortShell y d) ∩ longShell x d h := by
    rintro ω ⟨a,b⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · unfold shortShell
      split
      · exact point_to_annular_four (by omega) (gate_four hp hx a (by omega) (by omega))
      exact mem_univ _
    · unfold shortShell
      split
      · exact point_to_annular_four (by omega) (gate_four hp hy b (by omega) (by omega))
      exact mem_univ _
    · unfold longShell
      split
      · obtain ⟨W⟩ := gate_four hp hx a hp le_rfl
        exact ⟨recut W (by omega) (by omega)⟩
      exact mem_univ _
  apply (measureReal_mono (μ:=siteLaw critical) inc).trans_eq
  by_cases dp : 0 < d
  · refine measureReal_inter_three_of_reads _ (finite_boxAround ..) (finite_boxAround ..)
      ((finite_boxAround ..).subset inter_subset_left) (box_disjoint' ?_) ?_ ?_
      (short_read _ _) (short_read _ _) (long_read _ _ _)
    · change d/8+d/8 < d
      omega
    · exact disjoint_left.mpr fun _ l r => r.2
        ((show latticeDist _ _ ≤ d/8 from l).trans (by omega))
    · apply disjoint_left.mpr
      intro z a b
      apply b.2
      have l : latticeDist y z ≤ d/8 := a
      exact (latticeDist_triangle x y z).trans (by change d + _ ≤ _; omega)
  simp [shortShell,show ¬16 ≤ d by omega]

#print axioms occupied_pair
end KiwiLean.R404.Triangular.Nolin.Gates
