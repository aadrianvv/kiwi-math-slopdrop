module
public import KiwiLean.Wave14_4Sign
import all Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

@[expose] public section
namespace KiwiLean.Wave14_4
set_option maxHeartbeats 0
set_option maxRecDepth 12000
def retained4 : List (List ℤ) := [[-8, -7, -5, -4, 3],
  [-8, -7, -5, -3, 4],
  [-8, -7, -5, 3, 4],
  [-8, -7, 3, 4, 6],
  [-8, -7, 3, 5, 6],
  [-8, -6, -5, -4, 3],
  [-8, -6, -5, -3, 4],
  [-8, -6, -5, 3, 4],
  [-8, -6, 3, 4, 5],
  [-8, 3, 4, 5, 7],
  [-8, 3, 4, 6, 7],
  [-8, 3, 5, 6, 7],
  [-7, -6, -5, -3, 8],
  [-7, -6, -4, -3, 5],
  [-7, -6, -4, -3, 8],
  [-7, -6, -4, 3, 5],
  [-7, -6, -3, 4, 5],
  [-7, -5, -4, -3, 6],
  [-7, -5, -4, -3, 8],
  [-7, -5, -4, 3, 6],
  [-7, -5, -3, 4, 6],
  [-7, -5, 3, 4, 6],
  [-7, -4, -3, 5, 6],
  [-7, -4, 3, 5, 6],
  [-7, -3, 4, 5, 6],
  [-6, -5, -4, 3, 7],
  [-6, -5, -3, 4, 7],
  [-6, -5, -3, 7, 8],
  [-6, -5, 3, 4, 7],
  [-6, -4, -3, 5, 7],
  [-6, -4, -3, 7, 8],
  [-6, -4, 3, 5, 7],
  [-6, -3, 4, 5, 7],
  [-6, 3, 4, 5, 7],
  [-5, -4, -3, 6, 8],
  [-5, -4, 3, 6, 7],
  [-5, -3, 4, 6, 7],
  [-5, 3, 4, 6, 7],
  [-4, -3, 5, 6, 8],
  [-4, -3, 5, 7, 8],
  [-4, 3, 5, 6, 8],
  [-4, 3, 5, 7, 8],
  [-3, 4, 5, 6, 8],
  [-3, 4, 5, 7, 8]]
def vertices4 : List ℤ := [-8, -7, -6, -5, -4, -3, 3, 4, 5, 6, 7, 8]

private theorem certificate4Case0 (B : List ℤ → ℝ) (gp : ThreeTerm 4 B)
    (sides : FacetSides B retained4 vertices4) : False := by
  have h0 : Rel true (B [-8, -7, -5, -4, -3, 3]) (B [-8, -7, -6, -5, -4, 3]) :=
    checked_facet sides [-8, -7, -5, -4, 3] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h1 : Rel false (B [-8, -7, -5, -4, 3, 4]) (B [-8, -7, -6, -5, -4, 3]) :=
    checked_facet sides [-8, -7, -5, -4, 3] 4 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 : Rel false (B [-8, -7, -5, -4, 3, 5]) (B [-8, -7, -6, -5, -4, 3]) :=
    checked_facet sides [-8, -7, -5, -4, 3] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 : Rel false (B [-8, -7, -5, -4, 3, 6]) (B [-8, -7, -6, -5, -4, 3]) :=
    checked_facet sides [-8, -7, -5, -4, 3] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h6 : Rel false (B [-8, -7, -5, -4, -3, 4]) (B [-8, -7, -6, -5, -3, 4]) :=
    checked_facet sides [-8, -7, -5, -3, 4] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : Rel true (B [-8, -7, -5, -3, 3, 4]) (B [-8, -7, -6, -5, -3, 4]) :=
    checked_facet sides [-8, -7, -5, -3, 4] 3 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h8 : Rel false (B [-8, -7, -5, -3, 4, 5]) (B [-8, -7, -6, -5, -3, 4]) :=
    checked_facet sides [-8, -7, -5, -3, 4] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h9 : Rel false (B [-8, -7, -5, -3, 4, 6]) (B [-8, -7, -6, -5, -3, 4]) :=
    checked_facet sides [-8, -7, -5, -3, 4] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h11 : Rel false (B [-8, -7, -5, -3, 4, 8]) (B [-8, -7, -6, -5, -3, 4]) :=
    checked_facet sides [-8, -7, -5, -3, 4] 8 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h12 : Rel false (B [-8, -7, -5, -4, 3, 4]) (B [-8, -7, -6, -5, 3, 4]) :=
    checked_facet sides [-8, -7, -5, 3, 4] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h13 : Rel false (B [-8, -7, -5, -3, 3, 4]) (B [-8, -7, -6, -5, 3, 4]) :=
    checked_facet sides [-8, -7, -5, 3, 4] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h14 : Rel false (B [-8, -7, -5, 3, 4, 5]) (B [-8, -7, -6, -5, 3, 4]) :=
    checked_facet sides [-8, -7, -5, 3, 4] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h15 : Rel false (B [-8, -7, -5, 3, 4, 6]) (B [-8, -7, -6, -5, 3, 4]) :=
    checked_facet sides [-8, -7, -5, 3, 4] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h16 : Rel false (B [-8, -7, -5, 3, 4, 7]) (B [-8, -7, -6, -5, 3, 4]) :=
    checked_facet sides [-8, -7, -5, 3, 4] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h18 : Rel true (B [-8, -7, -5, 3, 4, 6]) (B [-8, -7, -6, 3, 4, 6]) :=
    checked_facet sides [-8, -7, 3, 4, 6] (-5) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h19 : Rel true (B [-8, -7, -4, 3, 4, 6]) (B [-8, -7, -6, 3, 4, 6]) :=
    checked_facet sides [-8, -7, 3, 4, 6] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h20 : Rel true (B [-8, -7, -3, 3, 4, 6]) (B [-8, -7, -6, 3, 4, 6]) :=
    checked_facet sides [-8, -7, 3, 4, 6] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h21 : Rel true (B [-8, -7, 3, 4, 5, 6]) (B [-8, -7, -6, 3, 4, 6]) :=
    checked_facet sides [-8, -7, 3, 4, 6] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h22 : Rel false (B [-8, -7, 3, 4, 6, 7]) (B [-8, -7, -6, 3, 4, 6]) :=
    checked_facet sides [-8, -7, 3, 4, 6] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h25 : Rel true (B [-8, -7, -4, 3, 5, 6]) (B [-8, -7, -6, 3, 5, 6]) :=
    checked_facet sides [-8, -7, 3, 5, 6] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h27 : Rel false (B [-8, -7, 3, 4, 5, 6]) (B [-8, -7, -6, 3, 5, 6]) :=
    checked_facet sides [-8, -7, 3, 5, 6] 4 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h28 : Rel false (B [-8, -7, 3, 5, 6, 7]) (B [-8, -7, -6, 3, 5, 6]) :=
    checked_facet sides [-8, -7, 3, 5, 6] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h30 : Rel false (B [-8, -6, -5, -4, -3, 3]) (B [-8, -7, -6, -5, -4, 3]) :=
    checked_facet sides [-8, -6, -5, -4, 3] (-3) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h31 : Rel true (B [-8, -6, -5, -4, 3, 4]) (B [-8, -7, -6, -5, -4, 3]) :=
    checked_facet sides [-8, -6, -5, -4, 3] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h34 : Rel true (B [-8, -6, -5, -4, 3, 7]) (B [-8, -7, -6, -5, -4, 3]) :=
    checked_facet sides [-8, -6, -5, -4, 3] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h36 : Rel true (B [-8, -6, -5, -4, -3, 4]) (B [-8, -7, -6, -5, -3, 4]) :=
    checked_facet sides [-8, -6, -5, -3, 4] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h40 : Rel true (B [-8, -6, -5, -3, 4, 7]) (B [-8, -7, -6, -5, -3, 4]) :=
    checked_facet sides [-8, -6, -5, -3, 4] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h48 : Rel true (B [-8, -6, -5, 3, 4, 5]) (B [-8, -7, -6, -5, 3, 4]) :=
    checked_facet sides [-8, -6, -5, 3, 4] 5 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h52 : Rel false (B [-8, -6, -5, 3, 4, 5]) (B [-8, -7, -6, 3, 4, 5]) :=
    checked_facet sides [-8, -6, 3, 4, 5] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h54 : Rel false (B [-8, -6, -3, 3, 4, 5]) (B [-8, -7, -6, 3, 4, 5]) :=
    checked_facet sides [-8, -6, 3, 4, 5] (-3) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h56 : Rel true (B [-8, -6, 3, 4, 5, 7]) (B [-8, -7, -6, 3, 4, 5]) :=
    checked_facet sides [-8, -6, 3, 4, 5] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h58 : Rel true (B [-8, -6, 3, 4, 5, 7]) (B [-8, -7, 3, 4, 5, 7]) :=
    checked_facet sides [-8, 3, 4, 5, 7] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h60 : Rel true (B [-8, -4, 3, 4, 5, 7]) (B [-8, -7, 3, 4, 5, 7]) :=
    checked_facet sides [-8, 3, 4, 5, 7] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h61 : Rel true (B [-8, -3, 3, 4, 5, 7]) (B [-8, -7, 3, 4, 5, 7]) :=
    checked_facet sides [-8, 3, 4, 5, 7] (-3) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h66 : Rel true (B [-8, -4, 3, 4, 6, 7]) (B [-8, -7, 3, 4, 6, 7]) :=
    checked_facet sides [-8, 3, 4, 6, 7] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h67 : Rel true (B [-8, -3, 3, 4, 6, 7]) (B [-8, -7, 3, 4, 6, 7]) :=
    checked_facet sides [-8, 3, 4, 6, 7] (-3) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h79 : Rel true (B [-8, 3, 4, 6, 7, 8]) (B [-8, -7, 3, 4, 6, 7]) :=
    checked_facet sides [-8, 3, 4, 6, 7] 8 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h82 : Rel true (B [-8, -4, 3, 5, 6, 7]) (B [-8, -7, 3, 5, 6, 7]) :=
    checked_facet sides [-8, 3, 5, 6, 7] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h99 : Rel false (B [-7, -6, -5, -4, -3, 8]) (B [-8, -7, -6, -5, -3, 8]) :=
    checked_facet sides [-7, -6, -5, -3, 8] (-4) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h100 : Rel true (B [-7, -6, -5, -3, 3, 8]) (B [-8, -7, -6, -5, -3, 8]) :=
    checked_facet sides [-7, -6, -5, -3, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h101 : Rel true (B [-7, -6, -5, -3, 4, 8]) (B [-8, -7, -6, -5, -3, 8]) :=
    checked_facet sides [-7, -6, -5, -3, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h102 : Rel true (B [-7, -6, -5, -3, 5, 8]) (B [-8, -7, -6, -5, -3, 8]) :=
    checked_facet sides [-7, -6, -5, -3, 8] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h104 : Rel true (B [-7, -6, -5, -3, 7, 8]) (B [-8, -7, -6, -5, -3, 8]) :=
    checked_facet sides [-7, -6, -5, -3, 8] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h105 : Rel true (B [-7, -6, -5, -4, -3, 5]) (B [-8, -7, -6, -4, -3, 5]) :=
    checked_facet sides [-7, -6, -4, -3, 5] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h106 : Rel true (B [-7, -6, -4, -3, 3, 5]) (B [-8, -7, -6, -4, -3, 5]) :=
    checked_facet sides [-7, -6, -4, -3, 5] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h107 : Rel true (B [-7, -6, -4, -3, 4, 5]) (B [-8, -7, -6, -4, -3, 5]) :=
    checked_facet sides [-7, -6, -4, -3, 5] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h108 : Rel false (B [-7, -6, -4, -3, 5, 6]) (B [-8, -7, -6, -4, -3, 5]) :=
    checked_facet sides [-7, -6, -4, -3, 5] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h109 : Rel false (B [-7, -6, -4, -3, 5, 7]) (B [-8, -7, -6, -4, -3, 5]) :=
    checked_facet sides [-7, -6, -4, -3, 5] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h110 : Rel false (B [-7, -6, -4, -3, 5, 8]) (B [-8, -7, -6, -4, -3, 5]) :=
    checked_facet sides [-7, -6, -4, -3, 5] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h111 : Rel true (B [-7, -6, -5, -4, -3, 8]) (B [-8, -7, -6, -4, -3, 8]) :=
    checked_facet sides [-7, -6, -4, -3, 8] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h112 : Rel true (B [-7, -6, -4, -3, 3, 8]) (B [-8, -7, -6, -4, -3, 8]) :=
    checked_facet sides [-7, -6, -4, -3, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h113 : Rel true (B [-7, -6, -4, -3, 4, 8]) (B [-8, -7, -6, -4, -3, 8]) :=
    checked_facet sides [-7, -6, -4, -3, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h114 : Rel true (B [-7, -6, -4, -3, 5, 8]) (B [-8, -7, -6, -4, -3, 8]) :=
    checked_facet sides [-7, -6, -4, -3, 8] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h115 : Rel true (B [-7, -6, -4, -3, 6, 8]) (B [-8, -7, -6, -4, -3, 8]) :=
    checked_facet sides [-7, -6, -4, -3, 8] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h116 : Rel true (B [-7, -6, -4, -3, 7, 8]) (B [-8, -7, -6, -4, -3, 8]) :=
    checked_facet sides [-7, -6, -4, -3, 8] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h118 : Rel false (B [-7, -6, -4, -3, 3, 5]) (B [-8, -7, -6, -4, 3, 5]) :=
    checked_facet sides [-7, -6, -4, 3, 5] (-3) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h121 : Rel false (B [-7, -6, -4, 3, 5, 7]) (B [-8, -7, -6, -4, 3, 5]) :=
    checked_facet sides [-7, -6, -4, 3, 5] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h123 : Rel true (B [-7, -6, -5, -3, 4, 5]) (B [-8, -7, -6, -3, 4, 5]) :=
    checked_facet sides [-7, -6, -3, 4, 5] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h124 : Rel true (B [-7, -6, -4, -3, 4, 5]) (B [-8, -7, -6, -3, 4, 5]) :=
    checked_facet sides [-7, -6, -3, 4, 5] (-4) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h126 : Rel false (B [-7, -6, -3, 4, 5, 6]) (B [-8, -7, -6, -3, 4, 5]) :=
    checked_facet sides [-7, -6, -3, 4, 5] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h127 : Rel false (B [-7, -6, -3, 4, 5, 7]) (B [-8, -7, -6, -3, 4, 5]) :=
    checked_facet sides [-7, -6, -3, 4, 5] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h128 : Rel false (B [-7, -6, -3, 4, 5, 8]) (B [-8, -7, -6, -3, 4, 5]) :=
    checked_facet sides [-7, -6, -3, 4, 5] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h129 : Rel false (B [-7, -6, -5, -4, -3, 6]) (B [-8, -7, -5, -4, -3, 6]) :=
    checked_facet sides [-7, -5, -4, -3, 6] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h130 : Rel true (B [-7, -5, -4, -3, 3, 6]) (B [-8, -7, -5, -4, -3, 6]) :=
    checked_facet sides [-7, -5, -4, -3, 6] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h134 : Rel false (B [-7, -5, -4, -3, 6, 8]) (B [-8, -7, -5, -4, -3, 6]) :=
    checked_facet sides [-7, -5, -4, -3, 6] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h135 : Rel false (B [-7, -6, -5, -4, -3, 8]) (B [-8, -7, -5, -4, -3, 8]) :=
    checked_facet sides [-7, -5, -4, -3, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h136 : Rel true (B [-7, -5, -4, -3, 3, 8]) (B [-8, -7, -5, -4, -3, 8]) :=
    checked_facet sides [-7, -5, -4, -3, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h137 : Rel true (B [-7, -5, -4, -3, 4, 8]) (B [-8, -7, -5, -4, -3, 8]) :=
    checked_facet sides [-7, -5, -4, -3, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h138 : Rel true (B [-7, -5, -4, -3, 5, 8]) (B [-8, -7, -5, -4, -3, 8]) :=
    checked_facet sides [-7, -5, -4, -3, 8] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h139 : Rel true (B [-7, -5, -4, -3, 6, 8]) (B [-8, -7, -5, -4, -3, 8]) :=
    checked_facet sides [-7, -5, -4, -3, 8] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h140 : Rel true (B [-7, -5, -4, -3, 7, 8]) (B [-8, -7, -5, -4, -3, 8]) :=
    checked_facet sides [-7, -5, -4, -3, 8] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h142 : Rel false (B [-7, -5, -4, -3, 3, 6]) (B [-8, -7, -5, -4, 3, 6]) :=
    checked_facet sides [-7, -5, -4, 3, 6] (-3) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h145 : Rel false (B [-7, -5, -4, 3, 6, 7]) (B [-8, -7, -5, -4, 3, 6]) :=
    checked_facet sides [-7, -5, -4, 3, 6] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h162 : Rel false (B [-7, -5, -3, 4, 6, 7]) (B [-8, -7, -5, -3, 4, 6]) :=
    checked_facet sides [-7, -5, -3, 4, 6] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h180 : Rel false (B [-7, -6, -4, -3, 5, 6]) (B [-8, -7, -4, -3, 5, 6]) :=
    checked_facet sides [-7, -4, -3, 5, 6] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h196 : Rel false (B [-7, -4, -3, 5, 6, 8]) (B [-8, -7, -4, -3, 5, 6]) :=
    checked_facet sides [-7, -4, -3, 5, 6] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h265 : Rel false (B [-7, -4, 3, 5, 6, 8]) (B [-8, -7, -4, 3, 5, 6]) :=
    checked_facet sides [-7, -4, 3, 5, 6] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h266 : Rel false (B [-7, -6, -3, 4, 5, 6]) (B [-8, -7, -3, 4, 5, 6]) :=
    checked_facet sides [-7, -3, 4, 5, 6] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h305 : Rel false (B [-7, -3, 4, 5, 6, 8]) (B [-8, -7, -3, 4, 5, 6]) :=
    checked_facet sides [-7, -3, 4, 5, 6] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h307 : Rel false (B [-6, -5, -4, -3, 3, 7]) (B [-8, -6, -5, -4, 3, 7]) :=
    checked_facet sides [-6, -5, -4, 3, 7] (-3) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h309 : Rel true (B [-6, -5, -4, 3, 5, 7]) (B [-8, -6, -5, -4, 3, 7]) :=
    checked_facet sides [-6, -5, -4, 3, 7] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h310 : Rel true (B [-6, -5, -4, 3, 6, 7]) (B [-8, -6, -5, -4, 3, 7]) :=
    checked_facet sides [-6, -5, -4, 3, 7] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h311 : Rel false (B [-6, -5, -4, 3, 7, 8]) (B [-8, -6, -5, -4, 3, 7]) :=
    checked_facet sides [-6, -5, -4, 3, 7] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h316 : Rel true (B [-6, -5, -3, 4, 6, 7]) (B [-8, -6, -5, -3, 4, 7]) :=
    checked_facet sides [-6, -5, -3, 4, 7] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h317 : Rel false (B [-6, -5, -3, 4, 7, 8]) (B [-8, -6, -5, -3, 4, 7]) :=
    checked_facet sides [-6, -5, -3, 4, 7] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h318 : Rel true (B [-7, -6, -5, -3, 7, 8]) (B [-8, -6, -5, -3, 7, 8]) :=
    checked_facet sides [-6, -5, -3, 7, 8] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h319 : Rel true (B [-6, -5, -4, -3, 7, 8]) (B [-8, -6, -5, -3, 7, 8]) :=
    checked_facet sides [-6, -5, -3, 7, 8] (-4) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h320 : Rel false (B [-6, -5, -3, 3, 7, 8]) (B [-8, -6, -5, -3, 7, 8]) :=
    checked_facet sides [-6, -5, -3, 7, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h342 : Rel false (B [-6, -5, -3, 5, 7, 8]) (B [-8, -6, -5, -3, 7, 8]) :=
    checked_facet sides [-6, -5, -3, 7, 8] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h360 : Rel true (B [-7, -6, -4, -3, 5, 7]) (B [-8, -6, -4, -3, 5, 7]) :=
    checked_facet sides [-6, -4, -3, 5, 7] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h361 : Rel false (B [-6, -5, -4, -3, 5, 7]) (B [-8, -6, -4, -3, 5, 7]) :=
    checked_facet sides [-6, -4, -3, 5, 7] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h365 : Rel false (B [-6, -4, -3, 5, 7, 8]) (B [-8, -6, -4, -3, 5, 7]) :=
    checked_facet sides [-6, -4, -3, 5, 7] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h366 : Rel true (B [-7, -6, -4, -3, 7, 8]) (B [-8, -6, -4, -3, 7, 8]) :=
    checked_facet sides [-6, -4, -3, 7, 8] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h377 : Rel false (B [-6, -4, -3, 4, 7, 8]) (B [-8, -6, -4, -3, 7, 8]) :=
    checked_facet sides [-6, -4, -3, 7, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h387 : Rel false (B [-6, -4, -3, 6, 7, 8]) (B [-8, -6, -4, -3, 7, 8]) :=
    checked_facet sides [-6, -4, -3, 7, 8] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h388 : Rel true (B [-7, -6, -4, 3, 5, 7]) (B [-8, -6, -4, 3, 5, 7]) :=
    checked_facet sides [-6, -4, 3, 5, 7] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h420 : Rel true (B [-6, -4, 3, 5, 6, 7]) (B [-8, -6, -4, 3, 5, 7]) :=
    checked_facet sides [-6, -4, 3, 5, 7] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h421 : Rel false (B [-6, -4, 3, 5, 7, 8]) (B [-8, -6, -4, 3, 5, 7]) :=
    checked_facet sides [-6, -4, 3, 5, 7] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h422 : Rel true (B [-7, -6, -3, 4, 5, 7]) (B [-8, -6, -3, 4, 5, 7]) :=
    checked_facet sides [-6, -3, 4, 5, 7] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h460 : Rel true (B [-6, -3, 4, 5, 6, 7]) (B [-8, -6, -3, 4, 5, 7]) :=
    checked_facet sides [-6, -3, 4, 5, 7] 6 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h461 : Rel false (B [-6, -3, 4, 5, 7, 8]) (B [-8, -6, -3, 4, 5, 7]) :=
    checked_facet sides [-6, -3, 4, 5, 7] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h525 : Rel true (B [-7, -5, -4, -3, 6, 8]) (B [-8, -5, -4, -3, 6, 8]) :=
    checked_facet sides [-5, -4, -3, 6, 8] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h526 : Rel true (B [-6, -5, -4, -3, 6, 8]) (B [-8, -5, -4, -3, 6, 8]) :=
    checked_facet sides [-5, -4, -3, 6, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h527 : Rel false (B [-5, -4, -3, 3, 6, 8]) (B [-8, -5, -4, -3, 6, 8]) :=
    checked_facet sides [-5, -4, -3, 6, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h528 : Rel false (B [-5, -4, -3, 4, 6, 8]) (B [-8, -5, -4, -3, 6, 8]) :=
    checked_facet sides [-5, -4, -3, 6, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h529 : Rel false (B [-5, -4, -3, 5, 6, 8]) (B [-8, -5, -4, -3, 6, 8]) :=
    checked_facet sides [-5, -4, -3, 6, 8] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h530 : Rel true (B [-5, -4, -3, 6, 7, 8]) (B [-8, -5, -4, -3, 6, 8]) :=
    checked_facet sides [-5, -4, -3, 6, 8] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h531 : Rel true (B [-7, -5, -4, 3, 6, 7]) (B [-8, -5, -4, 3, 6, 7]) :=
    checked_facet sides [-5, -4, 3, 6, 7] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h539 : Rel false (B [-5, -4, 3, 4, 6, 7]) (B [-8, -5, -4, 3, 6, 7]) :=
    checked_facet sides [-5, -4, 3, 6, 7] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h540 : Rel false (B [-5, -4, 3, 5, 6, 7]) (B [-8, -5, -4, 3, 6, 7]) :=
    checked_facet sides [-5, -4, 3, 6, 7] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h541 : Rel false (B [-5, -4, 3, 6, 7, 8]) (B [-8, -5, -4, 3, 6, 7]) :=
    checked_facet sides [-5, -4, 3, 6, 7] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h542 : Rel true (B [-7, -5, -3, 4, 6, 7]) (B [-8, -5, -3, 4, 6, 7]) :=
    checked_facet sides [-5, -3, 4, 6, 7] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h550 : Rel true (B [-5, -3, 3, 4, 6, 7]) (B [-8, -5, -3, 4, 6, 7]) :=
    checked_facet sides [-5, -3, 4, 6, 7] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h551 : Rel false (B [-5, -3, 4, 5, 6, 7]) (B [-8, -5, -3, 4, 6, 7]) :=
    checked_facet sides [-5, -3, 4, 6, 7] 5 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h552 : Rel false (B [-5, -3, 4, 6, 7, 8]) (B [-8, -5, -3, 4, 6, 7]) :=
    checked_facet sides [-5, -3, 4, 6, 7] 8 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h596 : Rel true (B [-7, -4, -3, 5, 6, 8]) (B [-8, -4, -3, 5, 6, 8]) :=
    checked_facet sides [-4, -3, 5, 6, 8] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h597 : Rel true (B [-6, -4, -3, 5, 6, 8]) (B [-8, -4, -3, 5, 6, 8]) :=
    checked_facet sides [-4, -3, 5, 6, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h613 : Rel true (B [-4, -3, 3, 5, 6, 8]) (B [-8, -4, -3, 5, 6, 8]) :=
    checked_facet sides [-4, -3, 5, 6, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h614 : Rel true (B [-4, -3, 4, 5, 6, 8]) (B [-8, -4, -3, 5, 6, 8]) :=
    checked_facet sides [-4, -3, 5, 6, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h615 : Rel true (B [-4, -3, 5, 6, 7, 8]) (B [-8, -4, -3, 5, 6, 8]) :=
    checked_facet sides [-4, -3, 5, 6, 8] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h617 : Rel true (B [-6, -4, -3, 5, 7, 8]) (B [-8, -4, -3, 5, 7, 8]) :=
    checked_facet sides [-4, -3, 5, 7, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h618 : Rel true (B [-5, -4, -3, 5, 7, 8]) (B [-8, -4, -3, 5, 7, 8]) :=
    checked_facet sides [-4, -3, 5, 7, 8] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h633 : Rel true (B [-7, -4, 3, 5, 6, 8]) (B [-8, -4, 3, 5, 6, 8]) :=
    checked_facet sides [-4, 3, 5, 6, 8] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h634 : Rel true (B [-6, -4, 3, 5, 6, 8]) (B [-8, -4, 3, 5, 6, 8]) :=
    checked_facet sides [-4, 3, 5, 6, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h635 : Rel true (B [-5, -4, 3, 5, 6, 8]) (B [-8, -4, 3, 5, 6, 8]) :=
    checked_facet sides [-4, 3, 5, 6, 8] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h669 : Rel true (B [-4, 3, 4, 5, 6, 8]) (B [-8, -4, 3, 5, 6, 8]) :=
    checked_facet sides [-4, 3, 5, 6, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h670 : Rel true (B [-4, 3, 5, 6, 7, 8]) (B [-8, -4, 3, 5, 6, 8]) :=
    checked_facet sides [-4, 3, 5, 6, 8] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h672 : Rel true (B [-6, -4, 3, 5, 7, 8]) (B [-8, -4, 3, 5, 7, 8]) :=
    checked_facet sides [-4, 3, 5, 7, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h673 : Rel true (B [-5, -4, 3, 5, 7, 8]) (B [-8, -4, 3, 5, 7, 8]) :=
    checked_facet sides [-4, 3, 5, 7, 8] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h689 : Rel true (B [-4, 3, 4, 5, 7, 8]) (B [-8, -4, 3, 5, 7, 8]) :=
    checked_facet sides [-4, 3, 5, 7, 8] 4 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h726 : Rel true (B [-7, -3, 4, 5, 6, 8]) (B [-8, -3, 4, 5, 6, 8]) :=
    checked_facet sides [-3, 4, 5, 6, 8] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h727 : Rel true (B [-6, -3, 4, 5, 6, 8]) (B [-8, -3, 4, 5, 6, 8]) :=
    checked_facet sides [-3, 4, 5, 6, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h728 : Rel true (B [-5, -3, 4, 5, 6, 8]) (B [-8, -3, 4, 5, 6, 8]) :=
    checked_facet sides [-3, 4, 5, 6, 8] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h744 : Rel false (B [-3, 3, 4, 5, 6, 8]) (B [-8, -3, 4, 5, 6, 8]) :=
    checked_facet sides [-3, 4, 5, 6, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h745 : Rel true (B [-3, 4, 5, 6, 7, 8]) (B [-8, -3, 4, 5, 6, 8]) :=
    checked_facet sides [-3, 4, 5, 6, 8] 7 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h746 : Rel true (B [-7, -3, 4, 5, 7, 8]) (B [-8, -3, 4, 5, 7, 8]) :=
    checked_facet sides [-3, 4, 5, 7, 8] (-7) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h747 : Rel true (B [-6, -3, 4, 5, 7, 8]) (B [-8, -3, 4, 5, 7, 8]) :=
    checked_facet sides [-3, 4, 5, 7, 8] (-6) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h748 : Rel true (B [-5, -3, 4, 5, 7, 8]) (B [-8, -3, 4, 5, 7, 8]) :=
    checked_facet sides [-3, 4, 5, 7, 8] (-5) (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h764 : Rel false (B [-3, 3, 4, 5, 7, 8]) (B [-8, -3, 4, 5, 7, 8]) :=
    checked_facet sides [-3, 4, 5, 7, 8] 3 (-8) (by decide) (by decide) (by decide) (by decide +kernel)
  have h777 := rel_symm h1
  have h778 := rel_chain h777 h12
  have h779 := rel_symm h48
  have h780 := rel_chain h778 h779
  have h781 := rel_chain h780 h52
  have h782 := rel_symm h12
  have h783 := rel_chain h782 h1
  have h784 := rel_symm h3
  have h785 := rel_chain h783 h784
  have h786 := rel_symm h142
  have h787 := rel_chain h785 h786
  have h788 := rel_chain h787 h130
  have h789 := rel_symm h134
  have h790 := rel_chain h788 h789
  have h791 := rel_chain h790 h139
  have h792 := rel_symm h135
  have h793 := rel_chain h791 h792
  have h794 := rel_chain h793 h111
  have h795 := rel_symm h114
  have h796 := rel_chain h794 h795
  have h797 := rel_chain h796 h110
  have h798 := rel_symm h106
  have h799 := rel_chain h797 h798
  have h800 := rel_chain h799 h118
  have h801 : Rel true (B [-8, -7, -6, -5, 3, 5]) (B [-8, -7, -6, -4, 3, 4]) := by
    have G := gp [-8, -7, -6, 3] (by decide) (-5) (-4) 4 5 (by decide)
    change (B [-8, -7, -6, -5, -4, 3]) * (B [-8, -7, -6, 3, 4, 5]) - (-(B [-8, -7, -6, -5, 3, 4])) * (-(B [-8, -7, -6, -4, 3, 5])) + (-(B [-8, -7, -6, -5, 3, 5])) * (-(B [-8, -7, -6, -4, 3, 4])) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -4, 3]) * (B [-8, -7, -6, 3, 4, 5]) < 0 := h781
    have z1 : (B [-8, -7, -6, -5, 3, 4]) * (B [-8, -7, -6, -4, 3, 5]) > 0 := h800
    change (B [-8, -7, -6, -5, 3, 5]) * (B [-8, -7, -6, -4, 3, 4]) > 0
    linarith only [G, z0, z1]
  have h802 := rel_symm h7
  have h803 := rel_chain h802 h13
  have h804 := rel_symm h12
  have h805 := rel_chain h803 h804
  have h806 := rel_chain h805 h1
  have h807 := rel_symm h3
  have h808 := rel_chain h806 h807
  have h809 := rel_symm h142
  have h810 := rel_chain h808 h809
  have h811 := rel_chain h810 h130
  have h812 := rel_symm h134
  have h813 := rel_chain h811 h812
  have h814 := rel_chain h813 h139
  have h815 := rel_symm h99
  have h816 := rel_chain h815 h135
  have h817 := rel_symm h139
  have h818 := rel_chain h816 h817
  have h819 := rel_chain h818 h134
  have h820 := rel_symm h130
  have h821 := rel_chain h819 h820
  have h822 := rel_chain h821 h142
  have h823 := rel_chain h822 h3
  have h824 := rel_symm h1
  have h825 := rel_chain h823 h824
  have h826 := rel_chain h825 h12
  have h827 := rel_symm h13
  have h828 := rel_chain h826 h827
  have h829 := rel_chain h828 h7
  have h830 := rel_symm h6
  have h831 := rel_chain h829 h830
  have h832 : Rel true (B [-8, -7, -6, -5, -4, -3]) (B [-8, -7, -5, -3, 4, 8]) := by
    have G := gp [-8, -7, -5, -3] (by decide) (-6) (-4) 4 8 (by decide)
    change (-(B [-8, -7, -6, -5, -4, -3])) * (B [-8, -7, -5, -3, 4, 8]) - (B [-8, -7, -6, -5, -3, 4]) * (-(B [-8, -7, -5, -4, -3, 8])) + (B [-8, -7, -6, -5, -3, 8]) * (-(B [-8, -7, -5, -4, -3, 4])) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -3, 4]) * (B [-8, -7, -5, -4, -3, 8]) > 0 := h814
    have z1 : (B [-8, -7, -6, -5, -3, 8]) * (B [-8, -7, -5, -4, -3, 4]) < 0 := h831
    change (B [-8, -7, -6, -5, -4, -3]) * (B [-8, -7, -5, -3, 4, 8]) > 0
    linarith only [G, z0, z1]
  have h833 := rel_symm h15
  have h834 := rel_chain h12 h833
  have h835 := rel_chain h834 h18
  have h836 := rel_symm h21
  have h837 := rel_chain h835 h836
  have h838 := rel_chain h837 h27
  have h839 := rel_symm h25
  have h840 := rel_chain h838 h839
  have h841 := rel_symm h1
  have h842 := rel_chain h2 h841
  have h843 := rel_chain h842 h12
  have h844 := rel_symm h15
  have h845 := rel_chain h843 h844
  have h846 := rel_chain h845 h18
  have h847 := rel_symm h19
  have h848 := rel_chain h846 h847
  have h849 : Rel true (B [-8, -7, -5, -4, 3, 6]) (B [-8, -7, -4, 3, 4, 5]) := by
    have G := gp [-8, -7, -4, 3] (by decide) (-5) 4 5 6 (by decide)
    change (B [-8, -7, -5, -4, 3, 4]) * (B [-8, -7, -4, 3, 5, 6]) - (B [-8, -7, -5, -4, 3, 5]) * (B [-8, -7, -4, 3, 4, 6]) + (B [-8, -7, -5, -4, 3, 6]) * (B [-8, -7, -4, 3, 4, 5]) = 0 at G
    have z0 : (B [-8, -7, -5, -4, 3, 4]) * (B [-8, -7, -4, 3, 5, 6]) < 0 := h840
    have z1 : (B [-8, -7, -5, -4, 3, 5]) * (B [-8, -7, -4, 3, 4, 6]) > 0 := h848
    change (B [-8, -7, -5, -4, 3, 6]) * (B [-8, -7, -4, 3, 4, 5]) > 0
    linarith only [G, z0, z1]
  have h850 := rel_symm h12
  have h851 := rel_chain h13 h850
  have h852 := rel_chain h851 h1
  have h853 := rel_symm h3
  have h854 := rel_chain h852 h853
  have h855 := rel_symm h142
  have h856 := rel_chain h854 h855
  have h857 := rel_chain h856 h130
  have h858 := rel_symm h134
  have h859 := rel_chain h857 h858
  have h860 := rel_chain h859 h139
  have h861 := rel_symm h135
  have h862 := rel_chain h860 h861
  have h863 := rel_chain h862 h111
  have h864 := rel_symm h114
  have h865 := rel_chain h863 h864
  have h866 := rel_chain h865 h110
  have h867 := rel_symm h107
  have h868 := rel_chain h866 h867
  have h869 := rel_chain h868 h124
  have h870 := rel_symm h126
  have h871 := rel_chain h869 h870
  have h872 := rel_chain h871 h266
  have h873 := rel_symm h7
  have h874 := rel_chain h8 h873
  have h875 := rel_chain h874 h13
  have h876 := rel_symm h15
  have h877 := rel_chain h875 h876
  have h878 := rel_chain h877 h18
  have h879 := rel_symm h20
  have h880 := rel_chain h878 h879
  have h881 : Rel false (B [-8, -7, -5, -3, 4, 6]) (B [-8, -7, -3, 3, 4, 5]) := by
    have G := gp [-8, -7, -3, 4] (by decide) (-5) 3 5 6 (by decide)
    change (-(B [-8, -7, -5, -3, 3, 4])) * (B [-8, -7, -3, 4, 5, 6]) - (B [-8, -7, -5, -3, 4, 5]) * (-(B [-8, -7, -3, 3, 4, 6])) + (B [-8, -7, -5, -3, 4, 6]) * (-(B [-8, -7, -3, 3, 4, 5])) = 0 at G
    have z0 : (B [-8, -7, -5, -3, 3, 4]) * (B [-8, -7, -3, 4, 5, 6]) > 0 := h872
    have z1 : (B [-8, -7, -5, -3, 4, 5]) * (B [-8, -7, -3, 3, 4, 6]) < 0 := h880
    change (B [-8, -7, -5, -3, 4, 6]) * (B [-8, -7, -3, 3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h882 := rel_symm h48
  have h883 := rel_chain h12 h882
  have h884 := rel_chain h883 h52
  have h885 := rel_symm h56
  have h886 := rel_chain h884 h885
  have h887 := rel_chain h886 h58
  have h888 := rel_symm h12
  have h889 := rel_chain h16 h888
  have h890 := rel_chain h889 h1
  have h891 := rel_symm h3
  have h892 := rel_chain h890 h891
  have h893 := rel_chain h892 h849
  have h894 : Rel true (B [-8, -7, -5, 3, 4, 5]) (B [-8, -7, -4, 3, 4, 7]) := by
    have G := gp [-8, -7, 3, 4] (by decide) (-5) (-4) 5 7 (by decide)
    change (B [-8, -7, -5, -4, 3, 4]) * (B [-8, -7, 3, 4, 5, 7]) - (B [-8, -7, -5, 3, 4, 5]) * (B [-8, -7, -4, 3, 4, 7]) + (B [-8, -7, -5, 3, 4, 7]) * (B [-8, -7, -4, 3, 4, 5]) = 0 at G
    have z0 : (B [-8, -7, -5, -4, 3, 4]) * (B [-8, -7, 3, 4, 5, 7]) > 0 := h887
    have z1 : (B [-8, -7, -5, 3, 4, 7]) * (B [-8, -7, -4, 3, 4, 5]) > 0 := h893
    change (B [-8, -7, -5, 3, 4, 5]) * (B [-8, -7, -4, 3, 4, 7]) > 0
    linarith only [G, z0, z1]
  have h895 := rel_symm h48
  have h896 := rel_chain h13 h895
  have h897 := rel_chain h896 h52
  have h898 := rel_symm h56
  have h899 := rel_chain h897 h898
  have h900 := rel_chain h899 h58
  have h901 := rel_symm h13
  have h902 := rel_chain h16 h901
  have h903 := rel_chain h902 h7
  have h904 := rel_symm h9
  have h905 := rel_chain h903 h904
  have h906 := rel_chain h905 h881
  have h907 : Rel true (B [-8, -7, -5, 3, 4, 5]) (B [-8, -7, -3, 3, 4, 7]) := by
    have G := gp [-8, -7, 3, 4] (by decide) (-5) (-3) 5 7 (by decide)
    change (B [-8, -7, -5, -3, 3, 4]) * (B [-8, -7, 3, 4, 5, 7]) - (B [-8, -7, -5, 3, 4, 5]) * (B [-8, -7, -3, 3, 4, 7]) + (B [-8, -7, -5, 3, 4, 7]) * (B [-8, -7, -3, 3, 4, 5]) = 0 at G
    have z0 : (B [-8, -7, -5, -3, 3, 4]) * (B [-8, -7, 3, 4, 5, 7]) > 0 := h900
    have z1 : (B [-8, -7, -5, 3, 4, 7]) * (B [-8, -7, -3, 3, 4, 5]) > 0 := h906
    change (B [-8, -7, -5, 3, 4, 5]) * (B [-8, -7, -3, 3, 4, 7]) > 0
    linarith only [G, z0, z1]
  have h908 := rel_symm h118
  have h909 := rel_chain h908 h106
  have h910 := rel_symm h110
  have h911 := rel_chain h909 h910
  have h912 := rel_chain h911 h114
  have h913 := rel_symm h111
  have h914 := rel_chain h912 h913
  have h915 := rel_chain h914 h135
  have h916 := rel_symm h139
  have h917 := rel_chain h915 h916
  have h918 := rel_chain h917 h134
  have h919 := rel_symm h130
  have h920 := rel_chain h918 h919
  have h921 := rel_chain h920 h142
  have h922 := rel_chain h921 h3
  have h923 := rel_symm h1
  have h924 := rel_chain h922 h923
  have h925 := rel_chain h924 h12
  have h926 := rel_symm h14
  have h927 := rel_chain h925 h926
  have h928 := rel_symm h52
  have h929 := rel_chain h928 h48
  have h930 := rel_symm h12
  have h931 := rel_chain h929 h930
  have h932 := rel_chain h931 h1
  have h933 := rel_symm h2
  have h934 := rel_chain h932 h933
  have h935 : Rel false (B [-8, -7, -6, -5, 3, 5]) (B [-8, -7, -4, 3, 4, 5]) := by
    have G := gp [-8, -7, 3, 5] (by decide) (-6) (-5) (-4) 4 (by decide)
    change (B [-8, -7, -6, -5, 3, 5]) * (-(B [-8, -7, -4, 3, 4, 5])) - (B [-8, -7, -6, -4, 3, 5]) * (-(B [-8, -7, -5, 3, 4, 5])) + (-(B [-8, -7, -6, 3, 4, 5])) * (B [-8, -7, -5, -4, 3, 5]) = 0 at G
    have z0 : (B [-8, -7, -6, -4, 3, 5]) * (B [-8, -7, -5, 3, 4, 5]) < 0 := h927
    have z1 : (B [-8, -7, -6, 3, 4, 5]) * (B [-8, -7, -5, -4, 3, 5]) > 0 := h934
    change (B [-8, -7, -6, -5, 3, 5]) * (B [-8, -7, -4, 3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h936 := rel_chain h832 h11
  have h937 := rel_symm h7
  have h938 := rel_chain h936 h937
  have h939 := rel_chain h938 h13
  have h940 := rel_symm h12
  have h941 := rel_chain h939 h940
  have h942 := rel_chain h941 h1
  have h943 := rel_symm h31
  have h944 := rel_chain h942 h943
  have h945 := rel_symm h1
  have h946 := rel_chain h945 h12
  have h947 := rel_symm h13
  have h948 := rel_chain h946 h947
  have h949 := rel_chain h948 h7
  have h950 := rel_symm h36
  have h951 := rel_chain h949 h950
  have h952 : Rel false (B [-8, -7, -6, -5, -4, 4]) (B [-8, -6, -5, -4, -3, 3]) := by
    have G := gp [-8, -6, -5, -4] (by decide) (-7) (-3) 3 4 (by decide)
    change (-(B [-8, -7, -6, -5, -4, -3])) * (B [-8, -6, -5, -4, 3, 4]) - (-(B [-8, -7, -6, -5, -4, 3])) * (B [-8, -6, -5, -4, -3, 4]) + (-(B [-8, -7, -6, -5, -4, 4])) * (B [-8, -6, -5, -4, -3, 3]) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -4, -3]) * (B [-8, -6, -5, -4, 3, 4]) > 0 := h944
    have z1 : (B [-8, -7, -6, -5, -4, 3]) * (B [-8, -6, -5, -4, -3, 4]) < 0 := h951
    change (B [-8, -7, -6, -5, -4, 4]) * (B [-8, -6, -5, -4, -3, 3]) < 0
    linarith only [G, z0, z1]
  have h953 := rel_symm h849
  have h954 := rel_chain h953 h3
  have h955 := rel_symm h1
  have h956 := rel_chain h954 h955
  have h957 := rel_chain h956 h12
  have h958 := rel_symm h15
  have h959 := rel_chain h957 h958
  have h960 := rel_chain h959 h18
  have h961 := rel_symm h22
  have h962 := rel_chain h960 h961
  have h963 := rel_symm h66
  have h964 := rel_chain h962 h963
  have h965 := rel_symm h18
  have h966 := rel_chain h19 h965
  have h967 := rel_chain h966 h15
  have h968 := rel_symm h48
  have h969 := rel_chain h967 h968
  have h970 := rel_chain h969 h52
  have h971 := rel_symm h56
  have h972 := rel_chain h970 h971
  have h973 := rel_chain h972 h58
  have h974 := rel_symm h60
  have h975 := rel_chain h973 h974
  have h976 : Rel true (B [-8, -7, -4, 3, 4, 7]) (B [-8, -4, 3, 4, 5, 6]) := by
    have G := gp [-8, -4, 3, 4] (by decide) (-7) 5 6 7 (by decide)
    change (-(B [-8, -7, -4, 3, 4, 5])) * (B [-8, -4, 3, 4, 6, 7]) - (-(B [-8, -7, -4, 3, 4, 6])) * (B [-8, -4, 3, 4, 5, 7]) + (-(B [-8, -7, -4, 3, 4, 7])) * (B [-8, -4, 3, 4, 5, 6]) = 0 at G
    have z0 : (B [-8, -7, -4, 3, 4, 5]) * (B [-8, -4, 3, 4, 6, 7]) < 0 := h964
    have z1 : (B [-8, -7, -4, 3, 4, 6]) * (B [-8, -4, 3, 4, 5, 7]) > 0 := h975
    change (B [-8, -7, -4, 3, 4, 7]) * (B [-8, -4, 3, 4, 5, 6]) > 0
    linarith only [G, z0, z1]
  have h977 := rel_symm h976
  have h978 := rel_symm h894
  have h979 := rel_chain h977 h978
  have h980 := rel_chain h979 h14
  have h981 := rel_symm h12
  have h982 := rel_chain h980 h981
  have h983 := rel_chain h982 h1
  have h984 := rel_symm h3
  have h985 := rel_chain h983 h984
  have h986 := rel_symm h142
  have h987 := rel_chain h985 h986
  have h988 := rel_chain h987 h130
  have h989 := rel_symm h134
  have h990 := rel_chain h988 h989
  have h991 := rel_chain h990 h139
  have h992 := rel_symm h135
  have h993 := rel_chain h991 h992
  have h994 := rel_chain h993 h111
  have h995 := rel_symm h114
  have h996 := rel_chain h994 h995
  have h997 := rel_chain h996 h110
  have h998 := rel_symm h106
  have h999 := rel_chain h997 h998
  have h1000 := rel_chain h999 h118
  have h1001 := rel_symm h121
  have h1002 := rel_chain h1000 h1001
  have h1003 := rel_chain h1002 h388
  have h1004 := rel_symm h421
  have h1005 := rel_chain h1003 h1004
  have h1006 := rel_chain h1005 h672
  have h1007 := rel_symm h58
  have h1008 := rel_chain h60 h1007
  have h1009 := rel_chain h1008 h56
  have h1010 := rel_symm h52
  have h1011 := rel_chain h1009 h1010
  have h1012 := rel_chain h1011 h48
  have h1013 := rel_symm h15
  have h1014 := rel_chain h1012 h1013
  have h1015 := rel_chain h1014 h18
  have h1016 := rel_symm h21
  have h1017 := rel_chain h1015 h1016
  have h1018 := rel_chain h1017 h27
  have h1019 := rel_symm h25
  have h1020 := rel_chain h1018 h1019
  have h1021 := rel_symm h265
  have h1022 := rel_chain h1020 h1021
  have h1023 := rel_chain h1022 h633
  have h1024 : Rel true (B [-8, -4, 3, 4, 5, 8]) (B [-8, -4, 3, 5, 6, 7]) := by
    have G := gp [-8, -4, 3, 5] (by decide) 4 6 7 8 (by decide)
    change (-(B [-8, -4, 3, 4, 5, 6])) * (B [-8, -4, 3, 5, 7, 8]) - (-(B [-8, -4, 3, 4, 5, 7])) * (B [-8, -4, 3, 5, 6, 8]) + (-(B [-8, -4, 3, 4, 5, 8])) * (B [-8, -4, 3, 5, 6, 7]) = 0 at G
    have z0 : (B [-8, -4, 3, 4, 5, 6]) * (B [-8, -4, 3, 5, 7, 8]) < 0 := h1006
    have z1 : (B [-8, -4, 3, 4, 5, 7]) * (B [-8, -4, 3, 5, 6, 8]) > 0 := h1023
    change (B [-8, -4, 3, 4, 5, 8]) * (B [-8, -4, 3, 5, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h1025 := rel_symm h881
  have h1026 := rel_chain h1025 h9
  have h1027 := rel_symm h7
  have h1028 := rel_chain h1026 h1027
  have h1029 := rel_chain h1028 h13
  have h1030 := rel_symm h15
  have h1031 := rel_chain h1029 h1030
  have h1032 := rel_chain h1031 h18
  have h1033 := rel_symm h22
  have h1034 := rel_chain h1032 h1033
  have h1035 := rel_symm h67
  have h1036 := rel_chain h1034 h1035
  have h1037 := rel_symm h18
  have h1038 := rel_chain h20 h1037
  have h1039 := rel_chain h1038 h15
  have h1040 := rel_symm h48
  have h1041 := rel_chain h1039 h1040
  have h1042 := rel_chain h1041 h52
  have h1043 := rel_symm h56
  have h1044 := rel_chain h1042 h1043
  have h1045 := rel_chain h1044 h58
  have h1046 := rel_symm h61
  have h1047 := rel_chain h1045 h1046
  have h1048 : Rel true (B [-8, -7, -3, 3, 4, 7]) (B [-8, -3, 3, 4, 5, 6]) := by
    have G := gp [-8, -3, 3, 4] (by decide) (-7) 5 6 7 (by decide)
    change (-(B [-8, -7, -3, 3, 4, 5])) * (B [-8, -3, 3, 4, 6, 7]) - (-(B [-8, -7, -3, 3, 4, 6])) * (B [-8, -3, 3, 4, 5, 7]) + (-(B [-8, -7, -3, 3, 4, 7])) * (B [-8, -3, 3, 4, 5, 6]) = 0 at G
    have z0 : (B [-8, -7, -3, 3, 4, 5]) * (B [-8, -3, 3, 4, 6, 7]) < 0 := h1036
    have z1 : (B [-8, -7, -3, 3, 4, 6]) * (B [-8, -3, 3, 4, 5, 7]) > 0 := h1047
    change (B [-8, -7, -3, 3, 4, 7]) * (B [-8, -3, 3, 4, 5, 6]) > 0
    linarith only [G, z0, z1]
  have h1049 := rel_symm h124
  have h1050 := rel_chain h1049 h107
  have h1051 := rel_symm h110
  have h1052 := rel_chain h1050 h1051
  have h1053 := rel_chain h1052 h114
  have h1054 := rel_symm h111
  have h1055 := rel_chain h1053 h1054
  have h1056 := rel_chain h1055 h135
  have h1057 := rel_symm h139
  have h1058 := rel_chain h1056 h1057
  have h1059 := rel_chain h1058 h134
  have h1060 := rel_symm h130
  have h1061 := rel_chain h1059 h1060
  have h1062 := rel_chain h1061 h142
  have h1063 := rel_chain h1062 h3
  have h1064 := rel_symm h1
  have h1065 := rel_chain h1063 h1064
  have h1066 := rel_chain h1065 h12
  have h1067 := rel_symm h48
  have h1068 := rel_chain h1066 h1067
  have h1069 := rel_chain h1068 h52
  have h1070 := rel_symm h56
  have h1071 := rel_chain h1069 h1070
  have h1072 := rel_chain h1071 h58
  have h1073 := rel_symm h61
  have h1074 := rel_chain h1072 h1073
  have h1075 := rel_symm h881
  have h1076 := rel_chain h1075 h9
  have h1077 := rel_symm h7
  have h1078 := rel_chain h1076 h1077
  have h1079 := rel_chain h1078 h13
  have h1080 := rel_symm h12
  have h1081 := rel_chain h1079 h1080
  have h1082 := rel_chain h1081 h1
  have h1083 := rel_symm h3
  have h1084 := rel_chain h1082 h1083
  have h1085 := rel_symm h142
  have h1086 := rel_chain h1084 h1085
  have h1087 := rel_chain h1086 h130
  have h1088 := rel_symm h134
  have h1089 := rel_chain h1087 h1088
  have h1090 := rel_chain h1089 h139
  have h1091 := rel_symm h135
  have h1092 := rel_chain h1090 h1091
  have h1093 := rel_chain h1092 h111
  have h1094 := rel_symm h114
  have h1095 := rel_chain h1093 h1094
  have h1096 := rel_chain h1095 h110
  have h1097 := rel_symm h107
  have h1098 := rel_chain h1096 h1097
  have h1099 := rel_chain h1098 h124
  have h1100 := rel_symm h127
  have h1101 := rel_chain h1099 h1100
  have h1102 := rel_chain h1101 h422
  have h1103 : Rel false (B [-8, -7, -3, 4, 5, 7]) (B [-8, -6, -3, 3, 4, 5]) := by
    have G := gp [-8, -3, 4, 5] (by decide) (-7) (-6) 3 7 (by decide)
    change (B [-8, -7, -6, -3, 4, 5]) * (B [-8, -3, 3, 4, 5, 7]) - (-(B [-8, -7, -3, 3, 4, 5])) * (-(B [-8, -6, -3, 4, 5, 7])) + (-(B [-8, -7, -3, 4, 5, 7])) * (-(B [-8, -6, -3, 3, 4, 5])) = 0 at G
    have z0 : (B [-8, -7, -6, -3, 4, 5]) * (B [-8, -3, 3, 4, 5, 7]) > 0 := h1074
    have z1 : (B [-8, -7, -3, 3, 4, 5]) * (B [-8, -6, -3, 4, 5, 7]) < 0 := h1102
    change (B [-8, -7, -3, 4, 5, 7]) * (B [-8, -6, -3, 3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h1104 := rel_symm h266
  have h1105 := rel_chain h1104 h126
  have h1106 := rel_symm h127
  have h1107 := rel_chain h1105 h1106
  have h1108 := rel_chain h1107 h422
  have h1109 := rel_symm h461
  have h1110 := rel_chain h1108 h1109
  have h1111 := rel_chain h1110 h747
  have h1112 := rel_chain h1103 h54
  have h1113 := rel_symm h52
  have h1114 := rel_chain h1112 h1113
  have h1115 := rel_chain h1114 h48
  have h1116 := rel_symm h12
  have h1117 := rel_chain h1115 h1116
  have h1118 := rel_chain h1117 h1
  have h1119 := rel_symm h3
  have h1120 := rel_chain h1118 h1119
  have h1121 := rel_symm h142
  have h1122 := rel_chain h1120 h1121
  have h1123 := rel_chain h1122 h130
  have h1124 := rel_symm h134
  have h1125 := rel_chain h1123 h1124
  have h1126 := rel_chain h1125 h139
  have h1127 := rel_symm h135
  have h1128 := rel_chain h1126 h1127
  have h1129 := rel_chain h1128 h111
  have h1130 := rel_symm h114
  have h1131 := rel_chain h1129 h1130
  have h1132 := rel_chain h1131 h110
  have h1133 := rel_symm h107
  have h1134 := rel_chain h1132 h1133
  have h1135 := rel_chain h1134 h124
  have h1136 := rel_symm h126
  have h1137 := rel_chain h1135 h1136
  have h1138 := rel_chain h1137 h266
  have h1139 := rel_symm h305
  have h1140 := rel_chain h1138 h1139
  have h1141 := rel_chain h1140 h726
  have h1142 : Rel false (B [-8, -7, -3, 4, 5, 8]) (B [-8, -3, 4, 5, 6, 7]) := by
    have G := gp [-8, -3, 4, 5] (by decide) (-7) 6 7 8 (by decide)
    change (-(B [-8, -7, -3, 4, 5, 6])) * (B [-8, -3, 4, 5, 7, 8]) - (-(B [-8, -7, -3, 4, 5, 7])) * (B [-8, -3, 4, 5, 6, 8]) + (-(B [-8, -7, -3, 4, 5, 8])) * (B [-8, -3, 4, 5, 6, 7]) = 0 at G
    have z0 : (B [-8, -7, -3, 4, 5, 6]) * (B [-8, -3, 4, 5, 7, 8]) > 0 := h1111
    have z1 : (B [-8, -7, -3, 4, 5, 7]) * (B [-8, -3, 4, 5, 6, 8]) < 0 := h1141
    change (B [-8, -7, -3, 4, 5, 8]) * (B [-8, -3, 4, 5, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h1143 := rel_symm h1048
  have h1144 := rel_symm h907
  have h1145 := rel_chain h1143 h1144
  have h1146 := rel_chain h1145 h14
  have h1147 := rel_symm h12
  have h1148 := rel_chain h1146 h1147
  have h1149 := rel_chain h1148 h1
  have h1150 := rel_symm h3
  have h1151 := rel_chain h1149 h1150
  have h1152 := rel_symm h142
  have h1153 := rel_chain h1151 h1152
  have h1154 := rel_chain h1153 h130
  have h1155 := rel_symm h134
  have h1156 := rel_chain h1154 h1155
  have h1157 := rel_chain h1156 h139
  have h1158 := rel_symm h135
  have h1159 := rel_chain h1157 h1158
  have h1160 := rel_chain h1159 h111
  have h1161 := rel_symm h114
  have h1162 := rel_chain h1160 h1161
  have h1163 := rel_chain h1162 h110
  have h1164 := rel_symm h107
  have h1165 := rel_chain h1163 h1164
  have h1166 := rel_chain h1165 h124
  have h1167 := rel_symm h127
  have h1168 := rel_chain h1166 h1167
  have h1169 := rel_chain h1168 h422
  have h1170 := rel_symm h461
  have h1171 := rel_chain h1169 h1170
  have h1172 := rel_chain h1171 h747
  have h1173 := rel_symm h58
  have h1174 := rel_chain h61 h1173
  have h1175 := rel_chain h1174 h56
  have h1176 := rel_symm h52
  have h1177 := rel_chain h1175 h1176
  have h1178 := rel_chain h1177 h48
  have h1179 := rel_symm h12
  have h1180 := rel_chain h1178 h1179
  have h1181 := rel_chain h1180 h1
  have h1182 := rel_symm h3
  have h1183 := rel_chain h1181 h1182
  have h1184 := rel_symm h142
  have h1185 := rel_chain h1183 h1184
  have h1186 := rel_chain h1185 h130
  have h1187 := rel_symm h134
  have h1188 := rel_chain h1186 h1187
  have h1189 := rel_chain h1188 h139
  have h1190 := rel_symm h135
  have h1191 := rel_chain h1189 h1190
  have h1192 := rel_chain h1191 h111
  have h1193 := rel_symm h114
  have h1194 := rel_chain h1192 h1193
  have h1195 := rel_chain h1194 h110
  have h1196 := rel_symm h107
  have h1197 := rel_chain h1195 h1196
  have h1198 := rel_chain h1197 h124
  have h1199 := rel_symm h126
  have h1200 := rel_chain h1198 h1199
  have h1201 := rel_chain h1200 h266
  have h1202 := rel_symm h305
  have h1203 := rel_chain h1201 h1202
  have h1204 := rel_chain h1203 h726
  have h1205 : Rel false (B [-8, -3, 3, 4, 5, 8]) (B [-8, -3, 4, 5, 6, 7]) := by
    have G := gp [-8, -3, 4, 5] (by decide) 3 6 7 8 (by decide)
    change (B [-8, -3, 3, 4, 5, 6]) * (B [-8, -3, 4, 5, 7, 8]) - (B [-8, -3, 3, 4, 5, 7]) * (B [-8, -3, 4, 5, 6, 8]) + (B [-8, -3, 3, 4, 5, 8]) * (B [-8, -3, 4, 5, 6, 7]) = 0 at G
    have z0 : (B [-8, -3, 3, 4, 5, 6]) * (B [-8, -3, 4, 5, 7, 8]) > 0 := h1172
    have z1 : (B [-8, -3, 3, 4, 5, 7]) * (B [-8, -3, 4, 5, 6, 8]) < 0 := h1204
    change (B [-8, -3, 3, 4, 5, 8]) * (B [-8, -3, 4, 5, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h1206 := rel_chain h832 h11
  have h1207 := rel_symm h7
  have h1208 := rel_chain h1206 h1207
  have h1209 := rel_chain h1208 h13
  have h1210 := rel_symm h12
  have h1211 := rel_chain h1209 h1210
  have h1212 := rel_chain h1211 h1
  have h1213 := rel_symm h3
  have h1214 := rel_chain h1212 h1213
  have h1215 := rel_symm h142
  have h1216 := rel_chain h1214 h1215
  have h1217 := rel_chain h1216 h130
  have h1218 := rel_symm h134
  have h1219 := rel_chain h1217 h1218
  have h1220 := rel_chain h1219 h139
  have h1221 := rel_symm h135
  have h1222 := rel_chain h1220 h1221
  have h1223 := rel_chain h1222 h111
  have h1224 := rel_symm h114
  have h1225 := rel_chain h1223 h1224
  have h1226 := rel_chain h1225 h110
  have h1227 := rel_symm h107
  have h1228 := rel_chain h1226 h1227
  have h1229 := rel_chain h1228 h124
  have h1230 := rel_symm h123
  have h1231 := rel_chain h1229 h1230
  have h1232 := rel_symm h7
  have h1233 := rel_chain h1232 h13
  have h1234 := rel_symm h12
  have h1235 := rel_chain h1233 h1234
  have h1236 := rel_chain h1235 h1
  have h1237 := rel_symm h3
  have h1238 := rel_chain h1236 h1237
  have h1239 := rel_symm h142
  have h1240 := rel_chain h1238 h1239
  have h1241 := rel_chain h1240 h130
  have h1242 := rel_symm h134
  have h1243 := rel_chain h1241 h1242
  have h1244 := rel_chain h1243 h139
  have h1245 := rel_symm h135
  have h1246 := rel_chain h1244 h1245
  have h1247 := rel_chain h1246 h111
  have h1248 := rel_symm h114
  have h1249 := rel_chain h1247 h1248
  have h1250 := rel_chain h1249 h110
  have h1251 := rel_symm h105
  have h1252 := rel_chain h1250 h1251
  have h1253 : Rel true (B [-8, -7, -6, -5, -3, 5]) (B [-7, -6, -5, -4, -3, 4]) := by
    have G := gp [-7, -6, -5, -3] (by decide) (-8) (-4) 4 5 (by decide)
    change (-(B [-8, -7, -6, -5, -4, -3])) * (B [-7, -6, -5, -3, 4, 5]) - (B [-8, -7, -6, -5, -3, 4]) * (-(B [-7, -6, -5, -4, -3, 5])) + (B [-8, -7, -6, -5, -3, 5]) * (-(B [-7, -6, -5, -4, -3, 4])) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -4, -3]) * (B [-7, -6, -5, -3, 4, 5]) < 0 := h1231
    have z1 : (B [-8, -7, -6, -5, -3, 4]) * (B [-7, -6, -5, -4, -3, 5]) > 0 := h1252
    change (B [-8, -7, -6, -5, -3, 5]) * (B [-7, -6, -5, -4, -3, 4]) > 0
    linarith only [G, z0, z1]
  have h1254 := rel_symm h7
  have h1255 := rel_chain h1254 h13
  have h1256 := rel_symm h12
  have h1257 := rel_chain h1255 h1256
  have h1258 := rel_chain h1257 h1
  have h1259 := rel_symm h3
  have h1260 := rel_chain h1258 h1259
  have h1261 := rel_symm h142
  have h1262 := rel_chain h1260 h1261
  have h1263 := rel_chain h1262 h130
  have h1264 := rel_symm h134
  have h1265 := rel_chain h1263 h1264
  have h1266 := rel_chain h1265 h139
  have h1267 := rel_symm h135
  have h1268 := rel_chain h1266 h1267
  have h1269 := rel_chain h1268 h99
  have h1270 := rel_symm h102
  have h1271 := rel_chain h1269 h1270
  have h1272 := rel_symm h99
  have h1273 := rel_chain h1272 h111
  have h1274 := rel_symm h114
  have h1275 := rel_chain h1273 h1274
  have h1276 := rel_chain h1275 h110
  have h1277 := rel_symm h107
  have h1278 := rel_chain h1276 h1277
  have h1279 := rel_chain h1278 h124
  have h1280 := rel_symm h123
  have h1281 := rel_chain h1279 h1280
  have h1282 : Rel true (B [-8, -7, -6, -5, -3, 5]) (B [-7, -6, -5, -3, 4, 8]) := by
    have G := gp [-7, -6, -5, -3] (by decide) (-8) 4 5 8 (by decide)
    change (B [-8, -7, -6, -5, -3, 4]) * (B [-7, -6, -5, -3, 5, 8]) - (B [-8, -7, -6, -5, -3, 5]) * (B [-7, -6, -5, -3, 4, 8]) + (B [-8, -7, -6, -5, -3, 8]) * (B [-7, -6, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -3, 4]) * (B [-7, -6, -5, -3, 5, 8]) > 0 := h1271
    have z1 : (B [-8, -7, -6, -5, -3, 8]) * (B [-7, -6, -5, -3, 4, 5]) > 0 := h1281
    change (B [-8, -7, -6, -5, -3, 5]) * (B [-7, -6, -5, -3, 4, 8]) > 0
    linarith only [G, z0, z1]
  have h1283 := rel_symm h7
  have h1284 := rel_chain h1283 h13
  have h1285 := rel_symm h12
  have h1286 := rel_chain h1284 h1285
  have h1287 := rel_chain h1286 h1
  have h1288 := rel_symm h3
  have h1289 := rel_chain h1287 h1288
  have h1290 := rel_symm h142
  have h1291 := rel_chain h1289 h1290
  have h1292 := rel_chain h1291 h130
  have h1293 := rel_symm h134
  have h1294 := rel_chain h1292 h1293
  have h1295 := rel_chain h1294 h139
  have h1296 := rel_symm h135
  have h1297 := rel_chain h1295 h1296
  have h1298 := rel_chain h1297 h111
  have h1299 := rel_symm h114
  have h1300 := rel_chain h1298 h1299
  have h1301 := rel_chain h1300 h110
  have h1302 := rel_symm h107
  have h1303 := rel_chain h1301 h1302
  have h1304 := rel_symm h124
  have h1305 := rel_chain h1304 h107
  have h1306 := rel_symm h110
  have h1307 := rel_chain h1305 h1306
  have h1308 := rel_chain h1307 h114
  have h1309 := rel_symm h111
  have h1310 := rel_chain h1308 h1309
  have h1311 := rel_chain h1310 h99
  have h1312 := rel_symm h101
  have h1313 := rel_chain h1311 h1312
  have h1314 := rel_symm h1282
  have h1315 := rel_chain h1313 h1314
  have h1316 := rel_chain h1315 h1253
  have h1317 : Rel true (B [-8, -7, -6, -4, -3, 4]) (B [-7, -6, -5, -3, 4, 5]) := by
    have G := gp [-7, -6, -3, 4] (by decide) (-8) (-5) (-4) 5 (by decide)
    change (B [-8, -7, -6, -5, -3, 4]) * (B [-7, -6, -4, -3, 4, 5]) - (B [-8, -7, -6, -4, -3, 4]) * (B [-7, -6, -5, -3, 4, 5]) + (B [-8, -7, -6, -3, 4, 5]) * (B [-7, -6, -5, -4, -3, 4]) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -3, 4]) * (B [-7, -6, -4, -3, 4, 5]) > 0 := h1303
    have z1 : (B [-8, -7, -6, -3, 4, 5]) * (B [-7, -6, -5, -4, -3, 4]) > 0 := h1316
    change (B [-8, -7, -6, -4, -3, 4]) * (B [-7, -6, -5, -3, 4, 5]) > 0
    linarith only [G, z0, z1]
  have h1318 := rel_chain h832 h11
  have h1319 := rel_symm h7
  have h1320 := rel_chain h1318 h1319
  have h1321 := rel_chain h1320 h13
  have h1322 := rel_symm h12
  have h1323 := rel_chain h1321 h1322
  have h1324 := rel_chain h1323 h1
  have h1325 := rel_symm h3
  have h1326 := rel_chain h1324 h1325
  have h1327 := rel_symm h142
  have h1328 := rel_chain h1326 h1327
  have h1329 := rel_symm h3
  have h1330 := rel_chain h0 h1329
  have h1331 := rel_symm h142
  have h1332 := rel_chain h1330 h1331
  have h1333 := rel_chain h1332 h130
  have h1334 := rel_symm h129
  have h1335 := rel_chain h1333 h1334
  have h1336 : Rel false (B [-8, -7, -5, -4, -3, 6]) (B [-7, -6, -5, -4, -3, 3]) := by
    have G := gp [-7, -5, -4, -3] (by decide) (-8) (-6) 3 6 (by decide)
    change (-(B [-8, -7, -6, -5, -4, -3])) * (B [-7, -5, -4, -3, 3, 6]) - (B [-8, -7, -5, -4, -3, 3]) * (-(B [-7, -6, -5, -4, -3, 6])) + (B [-8, -7, -5, -4, -3, 6]) * (-(B [-7, -6, -5, -4, -3, 3])) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -4, -3]) * (B [-7, -5, -4, -3, 3, 6]) > 0 := h1328
    have z1 : (B [-8, -7, -5, -4, -3, 3]) * (B [-7, -6, -5, -4, -3, 6]) < 0 := h1335
    change (B [-8, -7, -5, -4, -3, 6]) * (B [-7, -6, -5, -4, -3, 3]) < 0
    linarith only [G, z0, z1]
  have h1337 := rel_symm h127
  have h1338 := rel_chain h1337 h422
  have h1339 := rel_symm h461
  have h1340 := rel_chain h1338 h1339
  have h1341 := rel_chain h1340 h747
  have h1342 := rel_symm h746
  have h1343 := rel_chain h1341 h1342
  have h1344 := rel_chain h1103 h54
  have h1345 := rel_symm h52
  have h1346 := rel_chain h1344 h1345
  have h1347 := rel_chain h1346 h48
  have h1348 := rel_symm h12
  have h1349 := rel_chain h1347 h1348
  have h1350 := rel_chain h1349 h1
  have h1351 := rel_symm h3
  have h1352 := rel_chain h1350 h1351
  have h1353 := rel_symm h142
  have h1354 := rel_chain h1352 h1353
  have h1355 := rel_chain h1354 h130
  have h1356 := rel_symm h134
  have h1357 := rel_chain h1355 h1356
  have h1358 := rel_chain h1357 h139
  have h1359 := rel_symm h135
  have h1360 := rel_chain h1358 h1359
  have h1361 := rel_chain h1360 h111
  have h1362 := rel_symm h114
  have h1363 := rel_chain h1361 h1362
  have h1364 := rel_chain h1363 h110
  have h1365 := rel_symm h107
  have h1366 := rel_chain h1364 h1365
  have h1367 := rel_chain h1366 h124
  have h1368 := rel_symm h128
  have h1369 := rel_chain h1367 h1368
  have h1370 : Rel false (B [-8, -7, -3, 4, 5, 8]) (B [-7, -6, -3, 4, 5, 7]) := by
    have G := gp [-7, -3, 4, 5] (by decide) (-8) (-6) 7 8 (by decide)
    change (-(B [-8, -7, -6, -3, 4, 5])) * (B [-7, -3, 4, 5, 7, 8]) - (B [-8, -7, -3, 4, 5, 7]) * (-(B [-7, -6, -3, 4, 5, 8])) + (B [-8, -7, -3, 4, 5, 8]) * (-(B [-7, -6, -3, 4, 5, 7])) = 0 at G
    have z0 : (B [-8, -7, -6, -3, 4, 5]) * (B [-7, -3, 4, 5, 7, 8]) > 0 := h1343
    have z1 : (B [-8, -7, -3, 4, 5, 7]) * (B [-7, -6, -3, 4, 5, 8]) < 0 := h1369
    change (B [-8, -7, -3, 4, 5, 8]) * (B [-7, -6, -3, 4, 5, 7]) < 0
    linarith only [G, z0, z1]
  have h1371 := rel_symm h360
  have h1372 := rel_chain h361 h1371
  have h1373 := rel_chain h1372 h109
  have h1374 := rel_symm h110
  have h1375 := rel_chain h1373 h1374
  have h1376 := rel_chain h1375 h114
  have h1377 := rel_symm h111
  have h1378 := rel_chain h1376 h1377
  have h1379 := rel_chain h1378 h135
  have h1380 := rel_symm h139
  have h1381 := rel_chain h1379 h1380
  have h1382 := rel_chain h1381 h134
  have h1383 := rel_symm h130
  have h1384 := rel_chain h1382 h1383
  have h1385 := rel_chain h1384 h142
  have h1386 := rel_chain h1385 h3
  have h1387 := rel_symm h34
  have h1388 := rel_chain h1386 h1387
  have h1389 := rel_symm h311
  have h1390 := rel_chain h1388 h1389
  have h1391 := rel_symm h318
  have h1392 := rel_chain h319 h1391
  have h1393 := rel_chain h1392 h104
  have h1394 := rel_symm h99
  have h1395 := rel_chain h1393 h1394
  have h1396 := rel_chain h1395 h135
  have h1397 := rel_symm h139
  have h1398 := rel_chain h1396 h1397
  have h1399 := rel_chain h1398 h134
  have h1400 := rel_symm h130
  have h1401 := rel_chain h1399 h1400
  have h1402 := rel_chain h1401 h142
  have h1403 := rel_chain h1402 h3
  have h1404 := rel_symm h34
  have h1405 := rel_chain h1403 h1404
  have h1406 := rel_symm h309
  have h1407 := rel_chain h1405 h1406
  have h1408 : Rel true (B [-6, -5, -4, -3, 3, 7]) (B [-6, -5, -4, 5, 7, 8]) := by
    have G := gp [-6, -5, -4, 7] (by decide) (-3) 3 5 8 (by decide)
    change (B [-6, -5, -4, -3, 3, 7]) * (-(B [-6, -5, -4, 5, 7, 8])) - (B [-6, -5, -4, -3, 5, 7]) * (-(B [-6, -5, -4, 3, 7, 8])) + (-(B [-6, -5, -4, -3, 7, 8])) * (B [-6, -5, -4, 3, 5, 7]) = 0 at G
    have z0 : (B [-6, -5, -4, -3, 5, 7]) * (B [-6, -5, -4, 3, 7, 8]) > 0 := h1390
    have z1 : (B [-6, -5, -4, -3, 7, 8]) * (B [-6, -5, -4, 3, 5, 7]) < 0 := h1407
    change (B [-6, -5, -4, -3, 3, 7]) * (B [-6, -5, -4, 5, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h1409 := rel_symm h114
  have h1410 := rel_chain h111 h1409
  have h1411 := rel_chain h1410 h110
  have h1412 := rel_symm h108
  have h1413 := rel_chain h1411 h1412
  have h1414 := rel_chain h1413 h180
  have h1415 := rel_symm h196
  have h1416 := rel_chain h1414 h1415
  have h1417 := rel_chain h1416 h596
  have h1418 := rel_symm h597
  have h1419 := rel_chain h1417 h1418
  have h1420 := rel_symm h111
  have h1421 := rel_chain h114 h1420
  have h1422 := rel_chain h1421 h135
  have h1423 := rel_symm h139
  have h1424 := rel_chain h1422 h1423
  have h1425 := rel_chain h1424 h525
  have h1426 := rel_symm h526
  have h1427 := rel_chain h1425 h1426
  have h1428 : Rel false (B [-7, -6, -4, -3, 6, 8]) (B [-6, -5, -4, -3, 5, 8]) := by
    have G := gp [-6, -4, -3, 8] (by decide) (-7) (-5) 5 6 (by decide)
    change (-(B [-7, -6, -5, -4, -3, 8])) * (B [-6, -4, -3, 5, 6, 8]) - (-(B [-7, -6, -4, -3, 5, 8])) * (B [-6, -5, -4, -3, 6, 8]) + (-(B [-7, -6, -4, -3, 6, 8])) * (B [-6, -5, -4, -3, 5, 8]) = 0 at G
    have z0 : (B [-7, -6, -5, -4, -3, 8]) * (B [-6, -4, -3, 5, 6, 8]) > 0 := h1419
    have z1 : (B [-7, -6, -4, -3, 5, 8]) * (B [-6, -5, -4, -3, 6, 8]) < 0 := h1427
    change (B [-7, -6, -4, -3, 6, 8]) * (B [-6, -5, -4, -3, 5, 8]) < 0
    linarith only [G, z0, z1]
  have h1429 := rel_symm h525
  have h1430 := rel_chain h529 h1429
  have h1431 := rel_chain h1430 h134
  have h1432 := rel_symm h130
  have h1433 := rel_chain h1431 h1432
  have h1434 := rel_chain h1433 h142
  have h1435 := rel_symm h145
  have h1436 := rel_chain h1434 h1435
  have h1437 := rel_chain h1436 h531
  have h1438 := rel_symm h541
  have h1439 := rel_chain h1437 h1438
  have h1440 := rel_symm h525
  have h1441 := rel_chain h530 h1440
  have h1442 := rel_chain h1441 h134
  have h1443 := rel_symm h130
  have h1444 := rel_chain h1442 h1443
  have h1445 := rel_chain h1444 h142
  have h1446 := rel_chain h1445 h3
  have h1447 := rel_symm h1
  have h1448 := rel_chain h1446 h1447
  have h1449 := rel_chain h1448 h12
  have h1450 := rel_symm h15
  have h1451 := rel_chain h1449 h1450
  have h1452 := rel_chain h1451 h18
  have h1453 := rel_symm h21
  have h1454 := rel_chain h1452 h1453
  have h1455 := rel_chain h1454 h27
  have h1456 := rel_symm h25
  have h1457 := rel_chain h1455 h1456
  have h1458 := rel_symm h265
  have h1459 := rel_chain h1457 h1458
  have h1460 := rel_chain h1459 h633
  have h1461 := rel_symm h635
  have h1462 := rel_chain h1460 h1461
  have h1463 : Rel false (B [-5, -4, -3, 3, 6, 8]) (B [-5, -4, 5, 6, 7, 8]) := by
    have G := gp [-5, -4, 6, 8] (by decide) (-3) 3 5 7 (by decide)
    change (B [-5, -4, -3, 3, 6, 8]) * (-(B [-5, -4, 5, 6, 7, 8])) - (B [-5, -4, -3, 5, 6, 8]) * (-(B [-5, -4, 3, 6, 7, 8])) + (-(B [-5, -4, -3, 6, 7, 8])) * (B [-5, -4, 3, 5, 6, 8]) = 0 at G
    have z0 : (B [-5, -4, -3, 5, 6, 8]) * (B [-5, -4, 3, 6, 7, 8]) < 0 := h1439
    have z1 : (B [-5, -4, -3, 6, 7, 8]) * (B [-5, -4, 3, 5, 6, 8]) > 0 := h1462
    change (B [-5, -4, -3, 3, 6, 8]) * (B [-5, -4, 5, 6, 7, 8]) < 0
    linarith only [G, z0, z1]
  have h1464 := rel_symm h318
  have h1465 := rel_chain h319 h1464
  have h1466 := rel_chain h1465 h104
  have h1467 := rel_symm h99
  have h1468 := rel_chain h1466 h1467
  have h1469 := rel_chain h1468 h111
  have h1470 := rel_symm h114
  have h1471 := rel_chain h1469 h1470
  have h1472 := rel_chain h1471 h110
  have h1473 := rel_symm h106
  have h1474 := rel_chain h1472 h1473
  have h1475 := rel_chain h1474 h118
  have h1476 := rel_symm h121
  have h1477 := rel_chain h1475 h1476
  have h1478 := rel_chain h1477 h388
  have h1479 := rel_symm h421
  have h1480 := rel_chain h1478 h1479
  have h1481 := rel_chain h1480 h672
  have h1482 := rel_symm h673
  have h1483 := rel_chain h1481 h1482
  have h1484 := rel_chain h311 h34
  have h1485 := rel_symm h3
  have h1486 := rel_chain h1484 h1485
  have h1487 := rel_symm h142
  have h1488 := rel_chain h1486 h1487
  have h1489 := rel_chain h1488 h130
  have h1490 := rel_symm h134
  have h1491 := rel_chain h1489 h1490
  have h1492 := rel_chain h1491 h139
  have h1493 := rel_symm h135
  have h1494 := rel_chain h1492 h1493
  have h1495 := rel_chain h1494 h111
  have h1496 := rel_symm h114
  have h1497 := rel_chain h1495 h1496
  have h1498 := rel_chain h1497 h110
  have h1499 := rel_symm h109
  have h1500 := rel_chain h1498 h1499
  have h1501 := rel_chain h1500 h360
  have h1502 := rel_symm h365
  have h1503 := rel_chain h1501 h1502
  have h1504 := rel_chain h1503 h617
  have h1505 := rel_symm h618
  have h1506 := rel_chain h1504 h1505
  have h1507 : Rel true (B [-6, -5, -4, 5, 7, 8]) (B [-5, -4, -3, 3, 7, 8]) := by
    have G := gp [-5, -4, 7, 8] (by decide) (-6) (-3) 3 5 (by decide)
    change (B [-6, -5, -4, -3, 7, 8]) * (B [-5, -4, 3, 5, 7, 8]) - (B [-6, -5, -4, 3, 7, 8]) * (B [-5, -4, -3, 5, 7, 8]) + (B [-6, -5, -4, 5, 7, 8]) * (B [-5, -4, -3, 3, 7, 8]) = 0 at G
    have z0 : (B [-6, -5, -4, -3, 7, 8]) * (B [-5, -4, 3, 5, 7, 8]) < 0 := h1483
    have z1 : (B [-6, -5, -4, 3, 7, 8]) * (B [-5, -4, -3, 5, 7, 8]) > 0 := h1506
    change (B [-6, -5, -4, 5, 7, 8]) * (B [-5, -4, -3, 3, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h1508 := rel_symm h99
  have h1509 := rel_chain h100 h1508
  have h1510 := rel_chain h1509 h135
  have h1511 := rel_symm h139
  have h1512 := rel_chain h1510 h1511
  have h1513 := rel_chain h1512 h134
  have h1514 := rel_symm h130
  have h1515 := rel_chain h1513 h1514
  have h1516 := rel_chain h1515 h142
  have h1517 := rel_chain h1516 h3
  have h1518 := rel_symm h34
  have h1519 := rel_chain h1517 h1518
  have h1520 := rel_symm h307
  have h1521 := rel_chain h1519 h1520
  have h1522 := rel_chain h1521 h1408
  have h1523 := rel_chain h1522 h1507
  have h1524 := rel_symm h135
  have h1525 := rel_chain h136 h1524
  have h1526 := rel_chain h1525 h99
  have h1527 := rel_symm h104
  have h1528 := rel_chain h1526 h1527
  have h1529 := rel_chain h1528 h318
  have h1530 := rel_symm h320
  have h1531 := rel_chain h1529 h1530
  have h1532 : Rel false (B [-7, -5, -3, 3, 7, 8]) (B [-6, -5, -4, -3, 3, 8]) := by
    have G := gp [-5, -3, 3, 8] (by decide) (-7) (-6) (-4) 7 (by decide)
    change (B [-7, -6, -5, -3, 3, 8]) * (B [-5, -4, -3, 3, 7, 8]) - (-(B [-7, -5, -4, -3, 3, 8])) * (-(B [-6, -5, -3, 3, 7, 8])) + (-(B [-7, -5, -3, 3, 7, 8])) * (-(B [-6, -5, -4, -3, 3, 8])) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 3, 8]) * (B [-5, -4, -3, 3, 7, 8]) > 0 := h1523
    have z1 : (B [-7, -5, -4, -3, 3, 8]) * (B [-6, -5, -3, 3, 7, 8]) < 0 := h1531
    change (B [-7, -5, -3, 3, 7, 8]) * (B [-6, -5, -4, -3, 3, 8]) < 0
    linarith only [G, z0, z1]
  have h1533 := rel_symm h99
  have h1534 := rel_chain h102 h1533
  have h1535 := rel_chain h1534 h111
  have h1536 := rel_symm h114
  have h1537 := rel_chain h1535 h1536
  have h1538 := rel_chain h1537 h110
  have h1539 := rel_symm h109
  have h1540 := rel_chain h1538 h1539
  have h1541 := rel_chain h1540 h360
  have h1542 := rel_symm h365
  have h1543 := rel_chain h1541 h1542
  have h1544 := rel_chain h1543 h617
  have h1545 := rel_symm h618
  have h1546 := rel_chain h1544 h1545
  have h1547 := rel_symm h135
  have h1548 := rel_chain h138 h1547
  have h1549 := rel_chain h1548 h99
  have h1550 := rel_symm h104
  have h1551 := rel_chain h1549 h1550
  have h1552 := rel_chain h1551 h318
  have h1553 := rel_symm h342
  have h1554 := rel_chain h1552 h1553
  have h1555 : Rel false (B [-7, -5, -3, 5, 7, 8]) (B [-6, -5, -4, -3, 5, 8]) := by
    have G := gp [-5, -3, 5, 8] (by decide) (-7) (-6) (-4) 7 (by decide)
    change (B [-7, -6, -5, -3, 5, 8]) * (B [-5, -4, -3, 5, 7, 8]) - (-(B [-7, -5, -4, -3, 5, 8])) * (-(B [-6, -5, -3, 5, 7, 8])) + (-(B [-7, -5, -3, 5, 7, 8])) * (-(B [-6, -5, -4, -3, 5, 8])) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 5, 8]) * (B [-5, -4, -3, 5, 7, 8]) > 0 := h1546
    have z1 : (B [-7, -5, -4, -3, 5, 8]) * (B [-6, -5, -3, 5, 7, 8]) < 0 := h1554
    change (B [-7, -5, -3, 5, 7, 8]) * (B [-6, -5, -4, -3, 5, 8]) < 0
    linarith only [G, z0, z1]
  have h1556 := rel_symm h525
  have h1557 := rel_chain h529 h1556
  have h1558 := rel_chain h1557 h134
  have h1559 := rel_symm h130
  have h1560 := rel_chain h1558 h1559
  have h1561 := rel_chain h1560 h142
  have h1562 := rel_chain h1561 h3
  have h1563 := rel_symm h1
  have h1564 := rel_chain h1562 h1563
  have h1565 := rel_chain h1564 h12
  have h1566 := rel_symm h13
  have h1567 := rel_chain h1565 h1566
  have h1568 := rel_chain h1567 h7
  have h1569 := rel_symm h9
  have h1570 := rel_chain h1568 h1569
  have h1571 := rel_symm h162
  have h1572 := rel_chain h1570 h1571
  have h1573 := rel_chain h1572 h542
  have h1574 := rel_symm h552
  have h1575 := rel_chain h1573 h1574
  have h1576 := rel_symm h525
  have h1577 := rel_chain h530 h1576
  have h1578 := rel_chain h1577 h139
  have h1579 := rel_symm h135
  have h1580 := rel_chain h1578 h1579
  have h1581 := rel_chain h1580 h111
  have h1582 := rel_symm h114
  have h1583 := rel_chain h1581 h1582
  have h1584 := rel_chain h1583 h110
  have h1585 := rel_symm h107
  have h1586 := rel_chain h1584 h1585
  have h1587 := rel_chain h1586 h124
  have h1588 := rel_symm h126
  have h1589 := rel_chain h1587 h1588
  have h1590 := rel_chain h1589 h266
  have h1591 := rel_symm h305
  have h1592 := rel_chain h1590 h1591
  have h1593 := rel_chain h1592 h726
  have h1594 := rel_symm h728
  have h1595 := rel_chain h1593 h1594
  have h1596 : Rel true (B [-5, -4, -3, 4, 6, 8]) (B [-5, -3, 5, 6, 7, 8]) := by
    have G := gp [-5, -3, 6, 8] (by decide) (-4) 4 5 7 (by decide)
    change (-(B [-5, -4, -3, 4, 6, 8])) * (-(B [-5, -3, 5, 6, 7, 8])) - (-(B [-5, -4, -3, 5, 6, 8])) * (-(B [-5, -3, 4, 6, 7, 8])) + (B [-5, -4, -3, 6, 7, 8]) * (B [-5, -3, 4, 5, 6, 8]) = 0 at G
    have z0 : (B [-5, -4, -3, 5, 6, 8]) * (B [-5, -3, 4, 6, 7, 8]) > 0 := h1575
    have z1 : (B [-5, -4, -3, 6, 7, 8]) * (B [-5, -3, 4, 5, 6, 8]) < 0 := h1595
    change (B [-5, -4, -3, 4, 6, 8]) * (B [-5, -3, 5, 6, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h1597 := rel_symm h99
  have h1598 := rel_chain h104 h1597
  have h1599 := rel_chain h1598 h135
  have h1600 := rel_symm h139
  have h1601 := rel_chain h1599 h1600
  have h1602 := rel_chain h1601 h134
  have h1603 := rel_symm h130
  have h1604 := rel_chain h1602 h1603
  have h1605 := rel_chain h1604 h142
  have h1606 := rel_chain h1605 h3
  have h1607 := rel_symm h34
  have h1608 := rel_chain h1606 h1607
  have h1609 := rel_symm h307
  have h1610 := rel_chain h1608 h1609
  have h1611 := rel_chain h1610 h1408
  have h1612 := rel_chain h1611 h1507
  have h1613 := rel_symm h135
  have h1614 := rel_chain h140 h1613
  have h1615 := rel_chain h1614 h99
  have h1616 := rel_symm h104
  have h1617 := rel_chain h1615 h1616
  have h1618 := rel_chain h1617 h318
  have h1619 := rel_symm h320
  have h1620 := rel_chain h1618 h1619
  have h1621 : Rel false (B [-7, -5, -3, 3, 7, 8]) (B [-6, -5, -4, -3, 7, 8]) := by
    have G := gp [-5, -3, 7, 8] (by decide) (-7) (-6) (-4) 3 (by decide)
    change (B [-7, -6, -5, -3, 7, 8]) * (-(B [-5, -4, -3, 3, 7, 8])) - (-(B [-7, -5, -4, -3, 7, 8])) * (B [-6, -5, -3, 3, 7, 8]) + (B [-7, -5, -3, 3, 7, 8]) * (-(B [-6, -5, -4, -3, 7, 8])) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 7, 8]) * (B [-5, -4, -3, 3, 7, 8]) > 0 := h1612
    have z1 : (B [-7, -5, -4, -3, 7, 8]) * (B [-6, -5, -3, 3, 7, 8]) < 0 := h1620
    change (B [-7, -5, -3, 3, 7, 8]) * (B [-6, -5, -4, -3, 7, 8]) < 0
    linarith only [G, z0, z1]
  have h1622 := rel_symm h99
  have h1623 := rel_chain h104 h1622
  have h1624 := rel_chain h1623 h111
  have h1625 := rel_symm h114
  have h1626 := rel_chain h1624 h1625
  have h1627 := rel_chain h1626 h110
  have h1628 := rel_symm h107
  have h1629 := rel_chain h1627 h1628
  have h1630 := rel_chain h1629 h124
  have h1631 := rel_symm h127
  have h1632 := rel_chain h1630 h1631
  have h1633 := rel_chain h1632 h422
  have h1634 := rel_symm h461
  have h1635 := rel_chain h1633 h1634
  have h1636 := rel_chain h1635 h747
  have h1637 := rel_symm h748
  have h1638 := rel_chain h1636 h1637
  have h1639 := rel_symm h1428
  have h1640 := rel_chain h1555 h1639
  have h1641 := rel_chain h1640 h115
  have h1642 := rel_symm h111
  have h1643 := rel_chain h1641 h1642
  have h1644 := rel_chain h1643 h135
  have h1645 := rel_symm h139
  have h1646 := rel_chain h1644 h1645
  have h1647 := rel_chain h1646 h134
  have h1648 := rel_symm h130
  have h1649 := rel_chain h1647 h1648
  have h1650 := rel_chain h1649 h142
  have h1651 := rel_chain h1650 h3
  have h1652 := rel_symm h1
  have h1653 := rel_chain h1651 h1652
  have h1654 := rel_chain h1653 h12
  have h1655 := rel_symm h13
  have h1656 := rel_chain h1654 h1655
  have h1657 := rel_chain h1656 h7
  have h1658 := rel_symm h40
  have h1659 := rel_chain h1657 h1658
  have h1660 := rel_symm h317
  have h1661 := rel_chain h1659 h1660
  have h1662 : Rel true (B [-7, -5, -3, 4, 7, 8]) (B [-6, -5, -3, 5, 7, 8]) := by
    have G := gp [-5, -3, 7, 8] (by decide) (-7) (-6) 4 5 (by decide)
    change (B [-7, -6, -5, -3, 7, 8]) * (B [-5, -3, 4, 5, 7, 8]) - (B [-7, -5, -3, 4, 7, 8]) * (B [-6, -5, -3, 5, 7, 8]) + (B [-7, -5, -3, 5, 7, 8]) * (B [-6, -5, -3, 4, 7, 8]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 7, 8]) * (B [-5, -3, 4, 5, 7, 8]) > 0 := h1638
    have z1 : (B [-7, -5, -3, 5, 7, 8]) * (B [-6, -5, -3, 4, 7, 8]) > 0 := h1661
    change (B [-7, -5, -3, 4, 7, 8]) * (B [-6, -5, -3, 5, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h1663 := rel_symm h135
  have h1664 := rel_chain h140 h1663
  have h1665 := rel_chain h1664 h111
  have h1666 := rel_symm h114
  have h1667 := rel_chain h1665 h1666
  have h1668 := rel_chain h1667 h110
  have h1669 := rel_symm h107
  have h1670 := rel_chain h1668 h1669
  have h1671 := rel_chain h1670 h124
  have h1672 := rel_symm h127
  have h1673 := rel_chain h1671 h1672
  have h1674 := rel_chain h1673 h422
  have h1675 := rel_symm h461
  have h1676 := rel_chain h1674 h1675
  have h1677 := rel_chain h1676 h747
  have h1678 := rel_symm h748
  have h1679 := rel_chain h1677 h1678
  have h1680 := rel_chain h1662 h342
  have h1681 := rel_symm h318
  have h1682 := rel_chain h1680 h1681
  have h1683 := rel_chain h1682 h104
  have h1684 := rel_symm h99
  have h1685 := rel_chain h1683 h1684
  have h1686 := rel_chain h1685 h111
  have h1687 := rel_symm h114
  have h1688 := rel_chain h1686 h1687
  have h1689 := rel_chain h1688 h110
  have h1690 := rel_symm h109
  have h1691 := rel_chain h1689 h1690
  have h1692 := rel_chain h1691 h360
  have h1693 := rel_symm h365
  have h1694 := rel_chain h1692 h1693
  have h1695 := rel_chain h1694 h617
  have h1696 := rel_symm h618
  have h1697 := rel_chain h1695 h1696
  have h1698 : Rel false (B [-7, -5, -3, 5, 7, 8]) (B [-5, -4, -3, 4, 7, 8]) := by
    have G := gp [-5, -3, 7, 8] (by decide) (-7) (-4) 4 5 (by decide)
    change (-(B [-7, -5, -4, -3, 7, 8])) * (B [-5, -3, 4, 5, 7, 8]) - (B [-7, -5, -3, 4, 7, 8]) * (-(B [-5, -4, -3, 5, 7, 8])) + (B [-7, -5, -3, 5, 7, 8]) * (-(B [-5, -4, -3, 4, 7, 8])) = 0 at G
    have z0 : (B [-7, -5, -4, -3, 7, 8]) * (B [-5, -3, 4, 5, 7, 8]) > 0 := h1679
    have z1 : (B [-7, -5, -3, 4, 7, 8]) * (B [-5, -4, -3, 5, 7, 8]) < 0 := h1697
    change (B [-7, -5, -3, 5, 7, 8]) * (B [-5, -4, -3, 4, 7, 8]) < 0
    linarith only [G, z0, z1]
  have h1699 := rel_symm h115
  have h1700 := rel_chain h113 h1699
  have h1701 := rel_chain h1700 h1428
  have h1702 := rel_symm h1555
  have h1703 := rel_chain h1701 h1702
  have h1704 := rel_chain h1703 h1698
  have h1705 := rel_symm h135
  have h1706 := rel_chain h137 h1705
  have h1707 := rel_chain h1706 h111
  have h1708 := rel_symm h116
  have h1709 := rel_chain h1707 h1708
  have h1710 := rel_chain h1709 h366
  have h1711 := rel_symm h377
  have h1712 := rel_chain h1710 h1711
  have h1713 : Rel true (B [-7, -4, -3, 4, 7, 8]) (B [-6, -5, -4, -3, 4, 8]) := by
    have G := gp [-4, -3, 4, 8] (by decide) (-7) (-6) (-5) 7 (by decide)
    change (B [-7, -6, -4, -3, 4, 8]) * (-(B [-5, -4, -3, 4, 7, 8])) - (B [-7, -5, -4, -3, 4, 8]) * (-(B [-6, -4, -3, 4, 7, 8])) + (-(B [-7, -4, -3, 4, 7, 8])) * (B [-6, -5, -4, -3, 4, 8]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 4, 8]) * (B [-5, -4, -3, 4, 7, 8]) < 0 := h1704
    have z1 : (B [-7, -5, -4, -3, 4, 8]) * (B [-6, -4, -3, 4, 7, 8]) > 0 := h1712
    change (B [-7, -4, -3, 4, 7, 8]) * (B [-6, -5, -4, -3, 4, 8]) > 0
    linarith only [G, z0, z1]
  have h1714 := rel_symm h115
  have h1715 := rel_chain h116 h1714
  have h1716 := rel_chain h1715 h1428
  have h1717 := rel_symm h1555
  have h1718 := rel_chain h1716 h1717
  have h1719 := rel_chain h1718 h1698
  have h1720 := rel_symm h135
  have h1721 := rel_chain h140 h1720
  have h1722 := rel_chain h1721 h111
  have h1723 := rel_symm h116
  have h1724 := rel_chain h1722 h1723
  have h1725 := rel_chain h1724 h366
  have h1726 := rel_symm h377
  have h1727 := rel_chain h1725 h1726
  have h1728 : Rel true (B [-7, -4, -3, 4, 7, 8]) (B [-6, -5, -4, -3, 7, 8]) := by
    have G := gp [-4, -3, 7, 8] (by decide) (-7) (-6) (-5) 4 (by decide)
    change (B [-7, -6, -4, -3, 7, 8]) * (B [-5, -4, -3, 4, 7, 8]) - (B [-7, -5, -4, -3, 7, 8]) * (B [-6, -4, -3, 4, 7, 8]) + (B [-7, -4, -3, 4, 7, 8]) * (B [-6, -5, -4, -3, 7, 8]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 7, 8]) * (B [-5, -4, -3, 4, 7, 8]) < 0 := h1719
    have z1 : (B [-7, -5, -4, -3, 7, 8]) * (B [-6, -4, -3, 4, 7, 8]) > 0 := h1727
    change (B [-7, -4, -3, 4, 7, 8]) * (B [-6, -5, -4, -3, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h1729 := rel_symm h976
  have h1730 := rel_symm h894
  have h1731 := rel_chain h1729 h1730
  have h1732 := rel_chain h1731 h14
  have h1733 := rel_symm h12
  have h1734 := rel_chain h1732 h1733
  have h1735 := rel_chain h1734 h1
  have h1736 := rel_symm h3
  have h1737 := rel_chain h1735 h1736
  have h1738 := rel_symm h142
  have h1739 := rel_chain h1737 h1738
  have h1740 := rel_chain h1739 h130
  have h1741 := rel_symm h134
  have h1742 := rel_chain h1740 h1741
  have h1743 := rel_chain h1742 h139
  have h1744 := rel_symm h135
  have h1745 := rel_chain h1743 h1744
  have h1746 := rel_chain h1745 h111
  have h1747 := rel_symm h114
  have h1748 := rel_chain h1746 h1747
  have h1749 := rel_chain h1748 h110
  have h1750 := rel_symm h106
  have h1751 := rel_chain h1749 h1750
  have h1752 := rel_chain h1751 h118
  have h1753 := rel_symm h121
  have h1754 := rel_chain h1752 h1753
  have h1755 := rel_chain h1754 h388
  have h1756 := rel_symm h421
  have h1757 := rel_chain h1755 h1756
  have h1758 := rel_chain h1757 h672
  have h1759 := rel_symm h689
  have h1760 := rel_chain h1758 h1759
  have h1761 := rel_symm h58
  have h1762 := rel_chain h60 h1761
  have h1763 := rel_chain h1762 h56
  have h1764 := rel_symm h52
  have h1765 := rel_chain h1763 h1764
  have h1766 := rel_chain h1765 h48
  have h1767 := rel_symm h15
  have h1768 := rel_chain h1766 h1767
  have h1769 := rel_chain h1768 h18
  have h1770 := rel_symm h21
  have h1771 := rel_chain h1769 h1770
  have h1772 := rel_chain h1771 h27
  have h1773 := rel_symm h25
  have h1774 := rel_chain h1772 h1773
  have h1775 := rel_symm h265
  have h1776 := rel_chain h1774 h1775
  have h1777 := rel_chain h1776 h633
  have h1778 := rel_symm h669
  have h1779 := rel_chain h1777 h1778
  have h1780 : Rel true (B [-8, -4, 3, 4, 5, 8]) (B [-4, 3, 4, 5, 6, 7]) := by
    have G := gp [-4, 3, 4, 5] (by decide) (-8) 6 7 8 (by decide)
    change (B [-8, -4, 3, 4, 5, 6]) * (B [-4, 3, 4, 5, 7, 8]) - (B [-8, -4, 3, 4, 5, 7]) * (B [-4, 3, 4, 5, 6, 8]) + (B [-8, -4, 3, 4, 5, 8]) * (B [-4, 3, 4, 5, 6, 7]) = 0 at G
    have z0 : (B [-8, -4, 3, 4, 5, 6]) * (B [-4, 3, 4, 5, 7, 8]) < 0 := h1760
    have z1 : (B [-8, -4, 3, 4, 5, 7]) * (B [-4, 3, 4, 5, 6, 8]) > 0 := h1779
    change (B [-8, -4, 3, 4, 5, 8]) * (B [-4, 3, 4, 5, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h1781 := rel_symm h531
  have h1782 := rel_chain h1781 h145
  have h1783 := rel_chain h1782 h3
  have h1784 := rel_symm h1
  have h1785 := rel_chain h1783 h1784
  have h1786 := rel_chain h1785 h12
  have h1787 := rel_symm h15
  have h1788 := rel_chain h1786 h1787
  have h1789 := rel_chain h1788 h18
  have h1790 := rel_symm h21
  have h1791 := rel_chain h1789 h1790
  have h1792 := rel_chain h1791 h27
  have h1793 := rel_symm h25
  have h1794 := rel_chain h1792 h1793
  have h1795 := rel_symm h265
  have h1796 := rel_chain h1794 h1795
  have h1797 := rel_chain h1796 h633
  have h1798 := rel_symm h670
  have h1799 := rel_chain h1797 h1798
  have h1800 := rel_chain h82 h28
  have h1801 := rel_symm h27
  have h1802 := rel_chain h1800 h1801
  have h1803 := rel_chain h1802 h21
  have h1804 := rel_symm h18
  have h1805 := rel_chain h1803 h1804
  have h1806 := rel_chain h1805 h15
  have h1807 := rel_symm h12
  have h1808 := rel_chain h1806 h1807
  have h1809 := rel_chain h1808 h1
  have h1810 := rel_symm h3
  have h1811 := rel_chain h1809 h1810
  have h1812 := rel_symm h145
  have h1813 := rel_chain h1811 h1812
  have h1814 := rel_chain h1813 h531
  have h1815 := rel_symm h541
  have h1816 := rel_chain h1814 h1815
  have h1817 : Rel true (B [-8, -4, 3, 6, 7, 8]) (B [-5, -4, 3, 5, 6, 7]) := by
    have G := gp [-4, 3, 6, 7] (by decide) (-8) (-5) 5 8 (by decide)
    change (B [-8, -5, -4, 3, 6, 7]) * (B [-4, 3, 5, 6, 7, 8]) - (B [-8, -4, 3, 5, 6, 7]) * (B [-5, -4, 3, 6, 7, 8]) + (B [-8, -4, 3, 6, 7, 8]) * (B [-5, -4, 3, 5, 6, 7]) = 0 at G
    have z0 : (B [-8, -5, -4, 3, 6, 7]) * (B [-4, 3, 5, 6, 7, 8]) < 0 := h1799
    have z1 : (B [-8, -4, 3, 5, 6, 7]) * (B [-5, -4, 3, 6, 7, 8]) > 0 := h1816
    change (B [-8, -4, 3, 6, 7, 8]) * (B [-5, -4, 3, 5, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h1818 := rel_chain h310 h34
  have h1819 := rel_symm h1
  have h1820 := rel_chain h1818 h1819
  have h1821 := rel_chain h1820 h12
  have h1822 := rel_symm h15
  have h1823 := rel_chain h1821 h1822
  have h1824 := rel_chain h1823 h18
  have h1825 := rel_symm h21
  have h1826 := rel_chain h1824 h1825
  have h1827 := rel_chain h1826 h27
  have h1828 := rel_symm h25
  have h1829 := rel_chain h1827 h1828
  have h1830 := rel_symm h265
  have h1831 := rel_chain h1829 h1830
  have h1832 := rel_chain h1831 h633
  have h1833 := rel_symm h670
  have h1834 := rel_chain h1832 h1833
  have h1835 := rel_symm h388
  have h1836 := rel_chain h420 h1835
  have h1837 := rel_chain h1836 h121
  have h1838 := rel_symm h118
  have h1839 := rel_chain h1837 h1838
  have h1840 := rel_chain h1839 h106
  have h1841 := rel_symm h110
  have h1842 := rel_chain h1840 h1841
  have h1843 := rel_chain h1842 h114
  have h1844 := rel_symm h111
  have h1845 := rel_chain h1843 h1844
  have h1846 := rel_chain h1845 h135
  have h1847 := rel_symm h139
  have h1848 := rel_chain h1846 h1847
  have h1849 := rel_chain h1848 h134
  have h1850 := rel_symm h130
  have h1851 := rel_chain h1849 h1850
  have h1852 := rel_chain h1851 h142
  have h1853 := rel_symm h145
  have h1854 := rel_chain h1852 h1853
  have h1855 := rel_chain h1854 h531
  have h1856 := rel_symm h541
  have h1857 := rel_chain h1855 h1856
  have h1858 : Rel true (B [-6, -4, 3, 6, 7, 8]) (B [-5, -4, 3, 5, 6, 7]) := by
    have G := gp [-4, 3, 6, 7] (by decide) (-6) (-5) 5 8 (by decide)
    change (B [-6, -5, -4, 3, 6, 7]) * (B [-4, 3, 5, 6, 7, 8]) - (B [-6, -4, 3, 5, 6, 7]) * (B [-5, -4, 3, 6, 7, 8]) + (B [-6, -4, 3, 6, 7, 8]) * (B [-5, -4, 3, 5, 6, 7]) = 0 at G
    have z0 : (B [-6, -5, -4, 3, 6, 7]) * (B [-4, 3, 5, 6, 7, 8]) < 0 := h1834
    have z1 : (B [-6, -4, 3, 5, 6, 7]) * (B [-5, -4, 3, 6, 7, 8]) > 0 := h1857
    change (B [-6, -4, 3, 6, 7, 8]) * (B [-5, -4, 3, 5, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h1859 := rel_symm h531
  have h1860 := rel_chain h539 h1859
  have h1861 := rel_chain h1860 h145
  have h1862 := rel_chain h1861 h3
  have h1863 := rel_symm h1
  have h1864 := rel_chain h1862 h1863
  have h1865 := rel_chain h1864 h12
  have h1866 := rel_symm h15
  have h1867 := rel_chain h1865 h1866
  have h1868 := rel_chain h1867 h18
  have h1869 := rel_symm h21
  have h1870 := rel_chain h1868 h1869
  have h1871 := rel_chain h1870 h27
  have h1872 := rel_symm h25
  have h1873 := rel_chain h1871 h1872
  have h1874 := rel_symm h265
  have h1875 := rel_chain h1873 h1874
  have h1876 := rel_chain h1875 h633
  have h1877 := rel_symm h670
  have h1878 := rel_chain h1876 h1877
  have h1879 := rel_symm h531
  have h1880 := rel_chain h541 h1879
  have h1881 := rel_chain h1880 h145
  have h1882 := rel_chain h1881 h3
  have h1883 := rel_symm h1
  have h1884 := rel_chain h1882 h1883
  have h1885 := rel_chain h1884 h12
  have h1886 := rel_symm h15
  have h1887 := rel_chain h1885 h1886
  have h1888 := rel_chain h1887 h18
  have h1889 := rel_symm h21
  have h1890 := rel_chain h1888 h1889
  have h1891 := rel_chain h1890 h27
  have h1892 := rel_symm h28
  have h1893 := rel_chain h1891 h1892
  have h1894 := rel_symm h82
  have h1895 := rel_chain h1893 h1894
  have h1896 := rel_symm h1024
  have h1897 := rel_chain h1895 h1896
  have h1898 := rel_chain h1897 h1780
  have h1899 : Rel true (B [-5, -4, 3, 5, 6, 7]) (B [-4, 3, 4, 6, 7, 8]) := by
    have G := gp [-4, 3, 6, 7] (by decide) (-5) 4 5 8 (by decide)
    change (B [-5, -4, 3, 4, 6, 7]) * (B [-4, 3, 5, 6, 7, 8]) - (B [-5, -4, 3, 5, 6, 7]) * (B [-4, 3, 4, 6, 7, 8]) + (B [-5, -4, 3, 6, 7, 8]) * (B [-4, 3, 4, 5, 6, 7]) = 0 at G
    have z0 : (B [-5, -4, 3, 4, 6, 7]) * (B [-4, 3, 5, 6, 7, 8]) > 0 := h1878
    have z1 : (B [-5, -4, 3, 6, 7, 8]) * (B [-4, 3, 4, 5, 6, 7]) > 0 := h1898
    change (B [-5, -4, 3, 5, 6, 7]) * (B [-4, 3, 4, 6, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h1900 := rel_symm h1408
  have h1901 := rel_chain h1900 h307
  have h1902 := rel_chain h1901 h34
  have h1903 := rel_symm h3
  have h1904 := rel_chain h1902 h1903
  have h1905 := rel_symm h142
  have h1906 := rel_chain h1904 h1905
  have h1907 := rel_chain h1906 h130
  have h1908 := rel_symm h134
  have h1909 := rel_chain h1907 h1908
  have h1910 := rel_chain h1909 h139
  have h1911 := rel_symm h135
  have h1912 := rel_chain h1910 h1911
  have h1913 := rel_chain h1912 h111
  have h1914 := rel_symm h114
  have h1915 := rel_chain h1913 h1914
  have h1916 := rel_chain h1915 h110
  have h1917 := rel_symm h108
  have h1918 := rel_chain h1916 h1917
  have h1919 := rel_chain h1918 h180
  have h1920 := rel_symm h196
  have h1921 := rel_chain h1919 h1920
  have h1922 := rel_chain h1921 h596
  have h1923 := rel_symm h615
  have h1924 := rel_chain h1922 h1923
  have h1925 := rel_symm h360
  have h1926 := rel_chain h365 h1925
  have h1927 := rel_chain h1926 h109
  have h1928 := rel_symm h110
  have h1929 := rel_chain h1927 h1928
  have h1930 := rel_chain h1929 h114
  have h1931 := rel_symm h111
  have h1932 := rel_chain h1930 h1931
  have h1933 := rel_chain h1932 h135
  have h1934 := rel_symm h139
  have h1935 := rel_chain h1933 h1934
  have h1936 := rel_chain h1935 h525
  have h1937 := rel_symm h527
  have h1938 := rel_chain h1936 h1937
  have h1939 := rel_chain h1938 h1463
  have h1940 : Rel true (B [-6, -4, 5, 6, 7, 8]) (B [-5, -4, -3, 5, 7, 8]) := by
    have G := gp [-4, 5, 7, 8] (by decide) (-6) (-5) (-3) 6 (by decide)
    change (B [-6, -5, -4, 5, 7, 8]) * (-(B [-4, -3, 5, 6, 7, 8])) - (-(B [-6, -4, -3, 5, 7, 8])) * (B [-5, -4, 5, 6, 7, 8]) + (B [-6, -4, 5, 6, 7, 8]) * (-(B [-5, -4, -3, 5, 7, 8])) = 0 at G
    have z0 : (B [-6, -5, -4, 5, 7, 8]) * (B [-4, -3, 5, 6, 7, 8]) < 0 := h1924
    have z1 : (B [-6, -4, -3, 5, 7, 8]) * (B [-5, -4, 5, 6, 7, 8]) > 0 := h1939
    change (B [-6, -4, 5, 6, 7, 8]) * (B [-5, -4, -3, 5, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h1941 := rel_symm h1048
  have h1942 := rel_symm h907
  have h1943 := rel_chain h1941 h1942
  have h1944 := rel_chain h1943 h14
  have h1945 := rel_symm h12
  have h1946 := rel_chain h1944 h1945
  have h1947 := rel_chain h1946 h1
  have h1948 := rel_symm h3
  have h1949 := rel_chain h1947 h1948
  have h1950 := rel_symm h142
  have h1951 := rel_chain h1949 h1950
  have h1952 := rel_chain h1951 h130
  have h1953 := rel_symm h134
  have h1954 := rel_chain h1952 h1953
  have h1955 := rel_chain h1954 h139
  have h1956 := rel_symm h135
  have h1957 := rel_chain h1955 h1956
  have h1958 := rel_chain h1957 h111
  have h1959 := rel_symm h114
  have h1960 := rel_chain h1958 h1959
  have h1961 := rel_chain h1960 h110
  have h1962 := rel_symm h107
  have h1963 := rel_chain h1961 h1962
  have h1964 := rel_chain h1963 h124
  have h1965 := rel_symm h127
  have h1966 := rel_chain h1964 h1965
  have h1967 := rel_chain h1966 h422
  have h1968 := rel_symm h461
  have h1969 := rel_chain h1967 h1968
  have h1970 := rel_chain h1969 h747
  have h1971 := rel_symm h764
  have h1972 := rel_chain h1970 h1971
  have h1973 := rel_symm h58
  have h1974 := rel_chain h61 h1973
  have h1975 := rel_chain h1974 h56
  have h1976 := rel_symm h52
  have h1977 := rel_chain h1975 h1976
  have h1978 := rel_chain h1977 h48
  have h1979 := rel_symm h12
  have h1980 := rel_chain h1978 h1979
  have h1981 := rel_chain h1980 h1
  have h1982 := rel_symm h3
  have h1983 := rel_chain h1981 h1982
  have h1984 := rel_symm h142
  have h1985 := rel_chain h1983 h1984
  have h1986 := rel_chain h1985 h130
  have h1987 := rel_symm h134
  have h1988 := rel_chain h1986 h1987
  have h1989 := rel_chain h1988 h139
  have h1990 := rel_symm h135
  have h1991 := rel_chain h1989 h1990
  have h1992 := rel_chain h1991 h111
  have h1993 := rel_symm h114
  have h1994 := rel_chain h1992 h1993
  have h1995 := rel_chain h1994 h110
  have h1996 := rel_symm h107
  have h1997 := rel_chain h1995 h1996
  have h1998 := rel_chain h1997 h124
  have h1999 := rel_symm h126
  have h2000 := rel_chain h1998 h1999
  have h2001 := rel_chain h2000 h266
  have h2002 := rel_symm h305
  have h2003 := rel_chain h2001 h2002
  have h2004 := rel_chain h2003 h726
  have h2005 := rel_symm h744
  have h2006 := rel_chain h2004 h2005
  have h2007 : Rel true (B [-8, -3, 3, 4, 5, 8]) (B [-3, 3, 4, 5, 6, 7]) := by
    have G := gp [-3, 3, 4, 5] (by decide) (-8) 6 7 8 (by decide)
    change (B [-8, -3, 3, 4, 5, 6]) * (B [-3, 3, 4, 5, 7, 8]) - (B [-8, -3, 3, 4, 5, 7]) * (B [-3, 3, 4, 5, 6, 8]) + (B [-8, -3, 3, 4, 5, 8]) * (B [-3, 3, 4, 5, 6, 7]) = 0 at G
    have z0 : (B [-8, -3, 3, 4, 5, 6]) * (B [-3, 3, 4, 5, 7, 8]) < 0 := h1972
    have z1 : (B [-8, -3, 3, 4, 5, 7]) * (B [-3, 3, 4, 5, 6, 8]) > 0 := h2006
    change (B [-8, -3, 3, 4, 5, 8]) * (B [-3, 3, 4, 5, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h2008 := rel_symm h542
  have h2009 := rel_chain h2008 h162
  have h2010 := rel_chain h2009 h9
  have h2011 := rel_symm h7
  have h2012 := rel_chain h2010 h2011
  have h2013 := rel_chain h2012 h13
  have h2014 := rel_symm h12
  have h2015 := rel_chain h2013 h2014
  have h2016 := rel_chain h2015 h1
  have h2017 := rel_symm h3
  have h2018 := rel_chain h2016 h2017
  have h2019 := rel_symm h142
  have h2020 := rel_chain h2018 h2019
  have h2021 := rel_chain h2020 h130
  have h2022 := rel_symm h134
  have h2023 := rel_chain h2021 h2022
  have h2024 := rel_chain h2023 h139
  have h2025 := rel_symm h135
  have h2026 := rel_chain h2024 h2025
  have h2027 := rel_chain h2026 h111
  have h2028 := rel_symm h114
  have h2029 := rel_chain h2027 h2028
  have h2030 := rel_chain h2029 h110
  have h2031 := rel_symm h107
  have h2032 := rel_chain h2030 h2031
  have h2033 := rel_chain h2032 h124
  have h2034 := rel_symm h126
  have h2035 := rel_chain h2033 h2034
  have h2036 := rel_chain h2035 h266
  have h2037 := rel_symm h305
  have h2038 := rel_chain h2036 h2037
  have h2039 := rel_chain h2038 h726
  have h2040 := rel_symm h745
  have h2041 := rel_chain h2039 h2040
  have h2042 := rel_symm h1142
  have h2043 := rel_chain h2042 h1370
  have h2044 := rel_chain h2043 h127
  have h2045 := rel_symm h124
  have h2046 := rel_chain h2044 h2045
  have h2047 := rel_chain h2046 h107
  have h2048 := rel_symm h110
  have h2049 := rel_chain h2047 h2048
  have h2050 := rel_chain h2049 h114
  have h2051 := rel_symm h111
  have h2052 := rel_chain h2050 h2051
  have h2053 := rel_chain h2052 h135
  have h2054 := rel_symm h139
  have h2055 := rel_chain h2053 h2054
  have h2056 := rel_chain h2055 h134
  have h2057 := rel_symm h130
  have h2058 := rel_chain h2056 h2057
  have h2059 := rel_chain h2058 h142
  have h2060 := rel_chain h2059 h3
  have h2061 := rel_symm h1
  have h2062 := rel_chain h2060 h2061
  have h2063 := rel_chain h2062 h12
  have h2064 := rel_symm h13
  have h2065 := rel_chain h2063 h2064
  have h2066 := rel_chain h2065 h7
  have h2067 := rel_symm h9
  have h2068 := rel_chain h2066 h2067
  have h2069 := rel_symm h162
  have h2070 := rel_chain h2068 h2069
  have h2071 := rel_chain h2070 h542
  have h2072 := rel_symm h552
  have h2073 := rel_chain h2071 h2072
  have h2074 : Rel true (B [-8, -3, 4, 6, 7, 8]) (B [-5, -3, 4, 5, 6, 7]) := by
    have G := gp [-3, 4, 6, 7] (by decide) (-8) (-5) 5 8 (by decide)
    change (B [-8, -5, -3, 4, 6, 7]) * (B [-3, 4, 5, 6, 7, 8]) - (B [-8, -3, 4, 5, 6, 7]) * (B [-5, -3, 4, 6, 7, 8]) + (B [-8, -3, 4, 6, 7, 8]) * (B [-5, -3, 4, 5, 6, 7]) = 0 at G
    have z0 : (B [-8, -5, -3, 4, 6, 7]) * (B [-3, 4, 5, 6, 7, 8]) < 0 := h2041
    have z1 : (B [-8, -3, 4, 5, 6, 7]) * (B [-5, -3, 4, 6, 7, 8]) > 0 := h2073
    change (B [-8, -3, 4, 6, 7, 8]) * (B [-5, -3, 4, 5, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h2075 := rel_chain h316 h40
  have h2076 := rel_symm h7
  have h2077 := rel_chain h2075 h2076
  have h2078 := rel_chain h2077 h13
  have h2079 := rel_symm h12
  have h2080 := rel_chain h2078 h2079
  have h2081 := rel_chain h2080 h1
  have h2082 := rel_symm h3
  have h2083 := rel_chain h2081 h2082
  have h2084 := rel_symm h142
  have h2085 := rel_chain h2083 h2084
  have h2086 := rel_chain h2085 h130
  have h2087 := rel_symm h134
  have h2088 := rel_chain h2086 h2087
  have h2089 := rel_chain h2088 h139
  have h2090 := rel_symm h135
  have h2091 := rel_chain h2089 h2090
  have h2092 := rel_chain h2091 h111
  have h2093 := rel_symm h114
  have h2094 := rel_chain h2092 h2093
  have h2095 := rel_chain h2094 h110
  have h2096 := rel_symm h107
  have h2097 := rel_chain h2095 h2096
  have h2098 := rel_chain h2097 h124
  have h2099 := rel_symm h126
  have h2100 := rel_chain h2098 h2099
  have h2101 := rel_chain h2100 h266
  have h2102 := rel_symm h305
  have h2103 := rel_chain h2101 h2102
  have h2104 := rel_chain h2103 h726
  have h2105 := rel_symm h745
  have h2106 := rel_chain h2104 h2105
  have h2107 := rel_symm h422
  have h2108 := rel_chain h460 h2107
  have h2109 := rel_chain h2108 h127
  have h2110 := rel_symm h124
  have h2111 := rel_chain h2109 h2110
  have h2112 := rel_chain h2111 h107
  have h2113 := rel_symm h110
  have h2114 := rel_chain h2112 h2113
  have h2115 := rel_chain h2114 h114
  have h2116 := rel_symm h111
  have h2117 := rel_chain h2115 h2116
  have h2118 := rel_chain h2117 h135
  have h2119 := rel_symm h139
  have h2120 := rel_chain h2118 h2119
  have h2121 := rel_chain h2120 h134
  have h2122 := rel_symm h130
  have h2123 := rel_chain h2121 h2122
  have h2124 := rel_chain h2123 h142
  have h2125 := rel_chain h2124 h3
  have h2126 := rel_symm h1
  have h2127 := rel_chain h2125 h2126
  have h2128 := rel_chain h2127 h12
  have h2129 := rel_symm h13
  have h2130 := rel_chain h2128 h2129
  have h2131 := rel_chain h2130 h7
  have h2132 := rel_symm h9
  have h2133 := rel_chain h2131 h2132
  have h2134 := rel_symm h162
  have h2135 := rel_chain h2133 h2134
  have h2136 := rel_chain h2135 h542
  have h2137 := rel_symm h552
  have h2138 := rel_chain h2136 h2137
  have h2139 : Rel true (B [-6, -3, 4, 6, 7, 8]) (B [-5, -3, 4, 5, 6, 7]) := by
    have G := gp [-3, 4, 6, 7] (by decide) (-6) (-5) 5 8 (by decide)
    change (B [-6, -5, -3, 4, 6, 7]) * (B [-3, 4, 5, 6, 7, 8]) - (B [-6, -3, 4, 5, 6, 7]) * (B [-5, -3, 4, 6, 7, 8]) + (B [-6, -3, 4, 6, 7, 8]) * (B [-5, -3, 4, 5, 6, 7]) = 0 at G
    have z0 : (B [-6, -5, -3, 4, 6, 7]) * (B [-3, 4, 5, 6, 7, 8]) < 0 := h2106
    have z1 : (B [-6, -3, 4, 5, 6, 7]) * (B [-5, -3, 4, 6, 7, 8]) > 0 := h2138
    change (B [-6, -3, 4, 6, 7, 8]) * (B [-5, -3, 4, 5, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h2140 := rel_symm h542
  have h2141 := rel_chain h550 h2140
  have h2142 := rel_chain h2141 h162
  have h2143 := rel_chain h2142 h9
  have h2144 := rel_symm h7
  have h2145 := rel_chain h2143 h2144
  have h2146 := rel_chain h2145 h13
  have h2147 := rel_symm h12
  have h2148 := rel_chain h2146 h2147
  have h2149 := rel_chain h2148 h1
  have h2150 := rel_symm h3
  have h2151 := rel_chain h2149 h2150
  have h2152 := rel_symm h142
  have h2153 := rel_chain h2151 h2152
  have h2154 := rel_chain h2153 h130
  have h2155 := rel_symm h134
  have h2156 := rel_chain h2154 h2155
  have h2157 := rel_chain h2156 h139
  have h2158 := rel_symm h135
  have h2159 := rel_chain h2157 h2158
  have h2160 := rel_chain h2159 h111
  have h2161 := rel_symm h114
  have h2162 := rel_chain h2160 h2161
  have h2163 := rel_chain h2162 h110
  have h2164 := rel_symm h107
  have h2165 := rel_chain h2163 h2164
  have h2166 := rel_chain h2165 h124
  have h2167 := rel_symm h126
  have h2168 := rel_chain h2166 h2167
  have h2169 := rel_chain h2168 h266
  have h2170 := rel_symm h305
  have h2171 := rel_chain h2169 h2170
  have h2172 := rel_chain h2171 h726
  have h2173 := rel_symm h745
  have h2174 := rel_chain h2172 h2173
  have h2175 := rel_symm h542
  have h2176 := rel_chain h552 h2175
  have h2177 := rel_chain h2176 h162
  have h2178 := rel_chain h2177 h9
  have h2179 := rel_symm h7
  have h2180 := rel_chain h2178 h2179
  have h2181 := rel_chain h2180 h13
  have h2182 := rel_symm h12
  have h2183 := rel_chain h2181 h2182
  have h2184 := rel_chain h2183 h1
  have h2185 := rel_symm h3
  have h2186 := rel_chain h2184 h2185
  have h2187 := rel_symm h142
  have h2188 := rel_chain h2186 h2187
  have h2189 := rel_chain h2188 h130
  have h2190 := rel_symm h134
  have h2191 := rel_chain h2189 h2190
  have h2192 := rel_chain h2191 h139
  have h2193 := rel_symm h135
  have h2194 := rel_chain h2192 h2193
  have h2195 := rel_chain h2194 h111
  have h2196 := rel_symm h114
  have h2197 := rel_chain h2195 h2196
  have h2198 := rel_chain h2197 h110
  have h2199 := rel_symm h107
  have h2200 := rel_chain h2198 h2199
  have h2201 := rel_chain h2200 h124
  have h2202 := rel_symm h127
  have h2203 := rel_chain h2201 h2202
  have h2204 := rel_symm h1370
  have h2205 := rel_chain h2203 h2204
  have h2206 := rel_chain h2205 h1142
  have h2207 := rel_symm h1205
  have h2208 := rel_chain h2206 h2207
  have h2209 := rel_chain h2208 h2007
  have h2210 : Rel false (B [-5, -3, 4, 5, 6, 7]) (B [-3, 3, 4, 6, 7, 8]) := by
    have G := gp [-3, 4, 6, 7] (by decide) (-5) 3 5 8 (by decide)
    change (-(B [-5, -3, 3, 4, 6, 7])) * (B [-3, 4, 5, 6, 7, 8]) - (B [-5, -3, 4, 5, 6, 7]) * (-(B [-3, 3, 4, 6, 7, 8])) + (B [-5, -3, 4, 6, 7, 8]) * (-(B [-3, 3, 4, 5, 6, 7])) = 0 at G
    have z0 : (B [-5, -3, 3, 4, 6, 7]) * (B [-3, 4, 5, 6, 7, 8]) < 0 := h2174
    have z1 : (B [-5, -3, 4, 6, 7, 8]) * (B [-3, 3, 4, 5, 6, 7]) < 0 := h2209
    change (B [-5, -3, 4, 5, 6, 7]) * (B [-3, 3, 4, 6, 7, 8]) < 0
    linarith only [G, z0, z1]
  have h2211 := rel_symm h525
  have h2212 := rel_chain h528 h2211
  have h2213 := rel_chain h2212 h139
  have h2214 := rel_symm h135
  have h2215 := rel_chain h2213 h2214
  have h2216 := rel_chain h2215 h111
  have h2217 := rel_symm h114
  have h2218 := rel_chain h2216 h2217
  have h2219 := rel_chain h2218 h110
  have h2220 := rel_symm h107
  have h2221 := rel_chain h2219 h2220
  have h2222 := rel_chain h2221 h124
  have h2223 := rel_symm h126
  have h2224 := rel_chain h2222 h2223
  have h2225 := rel_chain h2224 h266
  have h2226 := rel_symm h305
  have h2227 := rel_chain h2225 h2226
  have h2228 := rel_chain h2227 h726
  have h2229 := rel_symm h745
  have h2230 := rel_chain h2228 h2229
  have h2231 := rel_symm h542
  have h2232 := rel_chain h552 h2231
  have h2233 := rel_chain h2232 h162
  have h2234 := rel_chain h2233 h9
  have h2235 := rel_symm h7
  have h2236 := rel_chain h2234 h2235
  have h2237 := rel_chain h2236 h13
  have h2238 := rel_symm h12
  have h2239 := rel_chain h2237 h2238
  have h2240 := rel_chain h2239 h1
  have h2241 := rel_symm h3
  have h2242 := rel_chain h2240 h2241
  have h2243 := rel_symm h142
  have h2244 := rel_chain h2242 h2243
  have h2245 := rel_chain h2244 h130
  have h2246 := rel_symm h134
  have h2247 := rel_chain h2245 h2246
  have h2248 := rel_chain h2247 h139
  have h2249 := rel_symm h135
  have h2250 := rel_chain h2248 h2249
  have h2251 := rel_chain h2250 h111
  have h2252 := rel_symm h114
  have h2253 := rel_chain h2251 h2252
  have h2254 := rel_chain h2253 h110
  have h2255 := rel_symm h108
  have h2256 := rel_chain h2254 h2255
  have h2257 := rel_chain h2256 h180
  have h2258 := rel_symm h196
  have h2259 := rel_chain h2257 h2258
  have h2260 := rel_chain h2259 h596
  have h2261 := rel_symm h614
  have h2262 := rel_chain h2260 h2261
  have h2263 : Rel true (B [-5, -3, 4, 5, 6, 8]) (B [-4, -3, 4, 6, 7, 8]) := by
    have G := gp [-3, 4, 6, 8] (by decide) (-5) (-4) 5 7 (by decide)
    change (B [-5, -4, -3, 4, 6, 8]) * (-(B [-3, 4, 5, 6, 7, 8])) - (B [-5, -3, 4, 5, 6, 8]) * (-(B [-4, -3, 4, 6, 7, 8])) + (-(B [-5, -3, 4, 6, 7, 8])) * (B [-4, -3, 4, 5, 6, 8]) = 0 at G
    have z0 : (B [-5, -4, -3, 4, 6, 8]) * (B [-3, 4, 5, 6, 7, 8]) > 0 := h2230
    have z1 : (B [-5, -3, 4, 6, 7, 8]) * (B [-4, -3, 4, 5, 6, 8]) > 0 := h2262
    change (B [-5, -3, 4, 5, 6, 8]) * (B [-4, -3, 4, 6, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h2264 := rel_symm h318
  have h2265 := rel_chain h342 h2264
  have h2266 := rel_chain h2265 h104
  have h2267 := rel_symm h99
  have h2268 := rel_chain h2266 h2267
  have h2269 := rel_chain h2268 h111
  have h2270 := rel_symm h114
  have h2271 := rel_chain h2269 h2270
  have h2272 := rel_chain h2271 h110
  have h2273 := rel_symm h108
  have h2274 := rel_chain h2272 h2273
  have h2275 := rel_chain h2274 h180
  have h2276 := rel_symm h196
  have h2277 := rel_chain h2275 h2276
  have h2278 := rel_chain h2277 h596
  have h2279 := rel_symm h615
  have h2280 := rel_chain h2278 h2279
  have h2281 := rel_symm h360
  have h2282 := rel_chain h365 h2281
  have h2283 := rel_chain h2282 h109
  have h2284 := rel_symm h110
  have h2285 := rel_chain h2283 h2284
  have h2286 := rel_chain h2285 h114
  have h2287 := rel_symm h111
  have h2288 := rel_chain h2286 h2287
  have h2289 := rel_chain h2288 h135
  have h2290 := rel_symm h139
  have h2291 := rel_chain h2289 h2290
  have h2292 := rel_chain h2291 h525
  have h2293 := rel_symm h528
  have h2294 := rel_chain h2292 h2293
  have h2295 := rel_chain h2294 h1596
  have h2296 : Rel false (B [-6, -3, 5, 6, 7, 8]) (B [-5, -4, -3, 5, 7, 8]) := by
    have G := gp [-3, 5, 7, 8] (by decide) (-6) (-5) (-4) 6 (by decide)
    change (B [-6, -5, -3, 5, 7, 8]) * (B [-4, -3, 5, 6, 7, 8]) - (B [-6, -4, -3, 5, 7, 8]) * (B [-5, -3, 5, 6, 7, 8]) + (B [-6, -3, 5, 6, 7, 8]) * (B [-5, -4, -3, 5, 7, 8]) = 0 at G
    have z0 : (B [-6, -5, -3, 5, 7, 8]) * (B [-4, -3, 5, 6, 7, 8]) > 0 := h2280
    have z1 : (B [-6, -4, -3, 5, 7, 8]) * (B [-5, -3, 5, 6, 7, 8]) < 0 := h2295
    change (B [-6, -3, 5, 6, 7, 8]) * (B [-5, -4, -3, 5, 7, 8]) < 0
    linarith only [G, z0, z1]
  have h2297 := rel_chain h2074 h551
  have h2298 := rel_symm h542
  have h2299 := rel_chain h2297 h2298
  have h2300 := rel_chain h2299 h162
  have h2301 := rel_chain h2300 h9
  have h2302 := rel_symm h7
  have h2303 := rel_chain h2301 h2302
  have h2304 := rel_chain h2303 h13
  have h2305 := rel_symm h12
  have h2306 := rel_chain h2304 h2305
  have h2307 := rel_chain h2306 h1
  have h2308 := rel_symm h3
  have h2309 := rel_chain h2307 h2308
  have h2310 := rel_symm h145
  have h2311 := rel_chain h2309 h2310
  have h2312 := rel_chain h2311 h531
  have h2313 := rel_symm h540
  have h2314 := rel_chain h2312 h2313
  have h2315 := rel_chain h2314 h1899
  have h2316 := rel_chain h79 h22
  have h2317 := rel_symm h18
  have h2318 := rel_chain h2316 h2317
  have h2319 := rel_chain h2318 h15
  have h2320 := rel_symm h12
  have h2321 := rel_chain h2319 h2320
  have h2322 := rel_chain h2321 h1
  have h2323 := rel_symm h3
  have h2324 := rel_chain h2322 h2323
  have h2325 := rel_symm h142
  have h2326 := rel_chain h2324 h2325
  have h2327 := rel_chain h2326 h130
  have h2328 := rel_symm h134
  have h2329 := rel_chain h2327 h2328
  have h2330 := rel_chain h2329 h139
  have h2331 := rel_symm h135
  have h2332 := rel_chain h2330 h2331
  have h2333 := rel_chain h2332 h111
  have h2334 := rel_symm h114
  have h2335 := rel_chain h2333 h2334
  have h2336 := rel_chain h2335 h110
  have h2337 := rel_symm h107
  have h2338 := rel_chain h2336 h2337
  have h2339 := rel_chain h2338 h124
  have h2340 := rel_symm h126
  have h2341 := rel_chain h2339 h2340
  have h2342 := rel_chain h2341 h266
  have h2343 := rel_symm h305
  have h2344 := rel_chain h2342 h2343
  have h2345 := rel_chain h2344 h726
  have h2346 := rel_symm h728
  have h2347 := rel_chain h2345 h2346
  have h2348 := rel_chain h2347 h2263
  have h2349 : Rel false (B [-8, -4, 4, 6, 7, 8]) (B [-3, 3, 4, 6, 7, 8]) := by
    have G := gp [4, 6, 7, 8] (by decide) (-8) (-4) (-3) 3 (by decide)
    change (B [-8, -4, 4, 6, 7, 8]) * (B [-3, 3, 4, 6, 7, 8]) - (B [-8, -3, 4, 6, 7, 8]) * (B [-4, 3, 4, 6, 7, 8]) + (B [-8, 3, 4, 6, 7, 8]) * (B [-4, -3, 4, 6, 7, 8]) = 0 at G
    have z0 : (B [-8, -3, 4, 6, 7, 8]) * (B [-4, 3, 4, 6, 7, 8]) < 0 := h2315
    have z1 : (B [-8, 3, 4, 6, 7, 8]) * (B [-4, -3, 4, 6, 7, 8]) > 0 := h2348
    change (B [-8, -4, 4, 6, 7, 8]) * (B [-3, 3, 4, 6, 7, 8]) < 0
    linarith only [G, z0, z1]
  have h2350 := rel_chain h832 h11
  have h2351 := rel_symm h7
  have h2352 := rel_chain h2350 h2351
  have h2353 := rel_chain h2352 h13
  have h2354 := rel_symm h12
  have h2355 := rel_chain h2353 h2354
  have h2356 := rel_chain h2355 h1
  have h2357 := rel_symm h3
  have h2358 := rel_chain h2356 h2357
  have h2359 := rel_chain h2358 h849
  have h2360 := rel_symm h935
  have h2361 := rel_chain h2359 h2360
  have h2362 := rel_chain h2361 h801
  have h2363 := rel_symm h3
  have h2364 := rel_symm h142
  have h2365 := rel_chain h2363 h2364
  have h2366 := rel_chain h2365 h130
  have h2367 := rel_symm h134
  have h2368 := rel_chain h2366 h2367
  have h2369 := rel_chain h2368 h139
  have h2370 := rel_symm h135
  have h2371 := rel_chain h2369 h2370
  have h2372 := rel_chain h2371 h111
  have h2373 := rel_symm h114
  have h2374 := rel_chain h2372 h2373
  have h2375 := rel_chain h2374 h110
  have h2376 := rel_symm h107
  have h2377 := rel_chain h2375 h2376
  have h2378 := rel_chain h2377 h124
  have h2379 := rel_symm h123
  have h2380 := rel_chain h2378 h2379
  have h2381 := rel_symm h1317
  have h2382 := rel_chain h2380 h2381
  have h2383 : Rel false (B [-8, -7, -6, -5, -4, 4]) (B [-8, -7, -6, -4, -3, 3]) := by
    have G := gp [-8, -7, -6, -4] (by decide) (-5) (-3) 3 4 (by decide)
    change (-(B [-8, -7, -6, -5, -4, -3])) * (B [-8, -7, -6, -4, 3, 4]) - (-(B [-8, -7, -6, -5, -4, 3])) * (B [-8, -7, -6, -4, -3, 4]) + (-(B [-8, -7, -6, -5, -4, 4])) * (B [-8, -7, -6, -4, -3, 3]) = 0 at G
    have z0 : (B [-8, -7, -6, -5, -4, -3]) * (B [-8, -7, -6, -4, 3, 4]) > 0 := h2362
    have z1 : (B [-8, -7, -6, -5, -4, 3]) * (B [-8, -7, -6, -4, -3, 4]) < 0 := h2382
    change (B [-8, -7, -6, -5, -4, 4]) * (B [-8, -7, -6, -4, -3, 3]) < 0
    linarith only [G, z0, z1]
  have h2384 := rel_symm h976
  have h2385 := rel_symm h894
  have h2386 := rel_chain h2384 h2385
  have h2387 := rel_chain h2386 h14
  have h2388 := rel_symm h12
  have h2389 := rel_chain h2387 h2388
  have h2390 := rel_chain h2389 h1
  have h2391 := rel_symm h3
  have h2392 := rel_chain h2390 h2391
  have h2393 := rel_symm h145
  have h2394 := rel_chain h2392 h2393
  have h2395 := rel_chain h2394 h531
  have h2396 := rel_symm h540
  have h2397 := rel_chain h2395 h2396
  have h2398 := rel_symm h1817
  have h2399 := rel_chain h2397 h2398
  have h2400 := rel_chain h66 h22
  have h2401 := rel_symm h21
  have h2402 := rel_chain h2400 h2401
  have h2403 := rel_chain h2402 h27
  have h2404 := rel_symm h25
  have h2405 := rel_chain h2403 h2404
  have h2406 := rel_symm h265
  have h2407 := rel_chain h2405 h2406
  have h2408 := rel_chain h2407 h633
  have h2409 : Rel false (B [-8, -4, 3, 4, 6, 8]) (B [-8, -4, 3, 5, 6, 7]) := by
    have G := gp [-8, -4, 3, 6] (by decide) 4 5 7 8 (by decide)
    change (B [-8, -4, 3, 4, 5, 6]) * (B [-8, -4, 3, 6, 7, 8]) - (-(B [-8, -4, 3, 4, 6, 7])) * (-(B [-8, -4, 3, 5, 6, 8])) + (-(B [-8, -4, 3, 4, 6, 8])) * (-(B [-8, -4, 3, 5, 6, 7])) = 0 at G
    have z0 : (B [-8, -4, 3, 4, 5, 6]) * (B [-8, -4, 3, 6, 7, 8]) > 0 := h2399
    have z1 : (B [-8, -4, 3, 4, 6, 7]) * (B [-8, -4, 3, 5, 6, 8]) < 0 := h2408
    change (B [-8, -4, 3, 4, 6, 8]) * (B [-8, -4, 3, 5, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h2410 := rel_symm h2383
  have h2411 := rel_chain h2410 h952
  have h2412 := rel_chain h2411 h30
  have h2413 := rel_symm h3
  have h2414 := rel_chain h2412 h2413
  have h2415 := rel_symm h142
  have h2416 := rel_chain h2414 h2415
  have h2417 := rel_chain h2416 h130
  have h2418 := rel_symm h134
  have h2419 := rel_chain h2417 h2418
  have h2420 := rel_chain h2419 h139
  have h2421 := rel_symm h135
  have h2422 := rel_chain h2420 h2421
  have h2423 := rel_chain h2422 h99
  have h2424 := rel_symm h104
  have h2425 := rel_chain h2423 h2424
  have h2426 := rel_chain h2425 h318
  have h2427 := rel_symm h319
  have h2428 := rel_chain h2426 h2427
  have h2429 := rel_symm h1621
  have h2430 := rel_chain h2428 h2429
  have h2431 := rel_chain h2430 h1532
  have h2432 := rel_symm h3
  have h2433 := rel_chain h30 h2432
  have h2434 := rel_symm h142
  have h2435 := rel_chain h2433 h2434
  have h2436 := rel_chain h2435 h130
  have h2437 := rel_symm h134
  have h2438 := rel_chain h2436 h2437
  have h2439 := rel_chain h2438 h139
  have h2440 := rel_symm h135
  have h2441 := rel_chain h2439 h2440
  have h2442 := rel_chain h2441 h111
  have h2443 := rel_symm h112
  have h2444 := rel_chain h2442 h2443
  have h2445 : Rel false (B [-8, -6, -4, -3, 3, 8]) (B [-7, -6, -5, -4, -3, 3]) := by
    have G := gp [-6, -4, -3, 3] (by decide) (-8) (-7) (-5) 8 (by decide)
    change (B [-8, -7, -6, -4, -3, 3]) * (-(B [-6, -5, -4, -3, 3, 8])) - (-(B [-8, -6, -5, -4, -3, 3])) * (B [-7, -6, -4, -3, 3, 8]) + (B [-8, -6, -4, -3, 3, 8]) * (-(B [-7, -6, -5, -4, -3, 3])) = 0 at G
    have z0 : (B [-8, -7, -6, -4, -3, 3]) * (B [-6, -5, -4, -3, 3, 8]) > 0 := h2431
    have z1 : (B [-8, -6, -5, -4, -3, 3]) * (B [-7, -6, -4, -3, 3, 8]) < 0 := h2444
    change (B [-8, -6, -4, -3, 3, 8]) * (B [-7, -6, -5, -4, -3, 3]) < 0
    linarith only [G, z0, z1]
  have h2446 := rel_chain h1317 h123
  have h2447 := rel_symm h124
  have h2448 := rel_chain h2446 h2447
  have h2449 := rel_chain h2448 h107
  have h2450 := rel_symm h110
  have h2451 := rel_chain h2449 h2450
  have h2452 := rel_chain h2451 h114
  have h2453 := rel_symm h111
  have h2454 := rel_chain h2452 h2453
  have h2455 := rel_chain h2454 h99
  have h2456 := rel_symm h104
  have h2457 := rel_chain h2455 h2456
  have h2458 := rel_chain h2457 h318
  have h2459 := rel_symm h319
  have h2460 := rel_chain h2458 h2459
  have h2461 := rel_symm h1728
  have h2462 := rel_chain h2460 h2461
  have h2463 := rel_chain h2462 h1713
  have h2464 := rel_symm h7
  have h2465 := rel_chain h36 h2464
  have h2466 := rel_chain h2465 h13
  have h2467 := rel_symm h12
  have h2468 := rel_chain h2466 h2467
  have h2469 := rel_chain h2468 h1
  have h2470 := rel_symm h3
  have h2471 := rel_chain h2469 h2470
  have h2472 := rel_symm h142
  have h2473 := rel_chain h2471 h2472
  have h2474 := rel_chain h2473 h130
  have h2475 := rel_symm h134
  have h2476 := rel_chain h2474 h2475
  have h2477 := rel_chain h2476 h139
  have h2478 := rel_symm h135
  have h2479 := rel_chain h2477 h2478
  have h2480 := rel_chain h2479 h111
  have h2481 := rel_symm h113
  have h2482 := rel_chain h2480 h2481
  have h2483 : Rel false (B [-8, -6, -4, -3, 4, 8]) (B [-7, -6, -5, -4, -3, 4]) := by
    have G := gp [-6, -4, -3, 4] (by decide) (-8) (-7) (-5) 8 (by decide)
    change (B [-8, -7, -6, -4, -3, 4]) * (-(B [-6, -5, -4, -3, 4, 8])) - (-(B [-8, -6, -5, -4, -3, 4])) * (B [-7, -6, -4, -3, 4, 8]) + (B [-8, -6, -4, -3, 4, 8]) * (-(B [-7, -6, -5, -4, -3, 4])) = 0 at G
    have z0 : (B [-8, -7, -6, -4, -3, 4]) * (B [-6, -5, -4, -3, 4, 8]) > 0 := h2463
    have z1 : (B [-8, -6, -5, -4, -3, 4]) * (B [-7, -6, -4, -3, 4, 8]) < 0 := h2482
    change (B [-8, -6, -4, -3, 4, 8]) * (B [-7, -6, -5, -4, -3, 4]) < 0
    linarith only [G, z0, z1]
  have h2484 := rel_symm h596
  have h2485 := rel_chain h597 h2484
  have h2486 := rel_chain h2485 h196
  have h2487 := rel_symm h180
  have h2488 := rel_chain h2486 h2487
  have h2489 := rel_chain h2488 h108
  have h2490 := rel_symm h110
  have h2491 := rel_chain h2489 h2490
  have h2492 := rel_chain h2491 h114
  have h2493 := rel_symm h111
  have h2494 := rel_chain h2492 h2493
  have h2495 := rel_chain h2494 h135
  have h2496 := rel_symm h139
  have h2497 := rel_chain h2495 h2496
  have h2498 := rel_chain h2497 h134
  have h2499 := rel_symm h130
  have h2500 := rel_chain h2498 h2499
  have h2501 := rel_chain h2500 h142
  have h2502 := rel_symm h145
  have h2503 := rel_chain h2501 h2502
  have h2504 := rel_chain h2503 h531
  have h2505 := rel_symm h540
  have h2506 := rel_chain h2504 h2505
  have h2507 := rel_symm h1858
  have h2508 := rel_chain h2506 h2507
  have h2509 := rel_symm h366
  have h2510 := rel_chain h387 h2509
  have h2511 := rel_chain h2510 h116
  have h2512 := rel_symm h111
  have h2513 := rel_chain h2511 h2512
  have h2514 := rel_chain h2513 h135
  have h2515 := rel_symm h139
  have h2516 := rel_chain h2514 h2515
  have h2517 := rel_chain h2516 h134
  have h2518 := rel_symm h130
  have h2519 := rel_chain h2517 h2518
  have h2520 := rel_chain h2519 h142
  have h2521 := rel_chain h2520 h3
  have h2522 := rel_symm h1
  have h2523 := rel_chain h2521 h2522
  have h2524 := rel_chain h2523 h12
  have h2525 := rel_symm h15
  have h2526 := rel_chain h2524 h2525
  have h2527 := rel_chain h2526 h18
  have h2528 := rel_symm h21
  have h2529 := rel_chain h2527 h2528
  have h2530 := rel_chain h2529 h27
  have h2531 := rel_symm h25
  have h2532 := rel_chain h2530 h2531
  have h2533 := rel_symm h265
  have h2534 := rel_chain h2532 h2533
  have h2535 := rel_chain h2534 h633
  have h2536 := rel_symm h634
  have h2537 := rel_chain h2535 h2536
  have h2538 : Rel false (B [-6, -4, -3, 3, 6, 8]) (B [-6, -4, 5, 6, 7, 8]) := by
    have G := gp [-6, -4, 6, 8] (by decide) (-3) 3 5 7 (by decide)
    change (B [-6, -4, -3, 3, 6, 8]) * (-(B [-6, -4, 5, 6, 7, 8])) - (B [-6, -4, -3, 5, 6, 8]) * (-(B [-6, -4, 3, 6, 7, 8])) + (-(B [-6, -4, -3, 6, 7, 8])) * (B [-6, -4, 3, 5, 6, 8]) = 0 at G
    have z0 : (B [-6, -4, -3, 5, 6, 8]) * (B [-6, -4, 3, 6, 7, 8]) < 0 := h2508
    have z1 : (B [-6, -4, -3, 6, 7, 8]) * (B [-6, -4, 3, 5, 6, 8]) > 0 := h2537
    change (B [-6, -4, -3, 3, 6, 8]) * (B [-6, -4, 5, 6, 7, 8]) < 0
    linarith only [G, z0, z1]
  have h2539 := rel_symm h596
  have h2540 := rel_chain h597 h2539
  have h2541 := rel_chain h2540 h196
  have h2542 := rel_symm h180
  have h2543 := rel_chain h2541 h2542
  have h2544 := rel_chain h2543 h108
  have h2545 := rel_symm h110
  have h2546 := rel_chain h2544 h2545
  have h2547 := rel_chain h2546 h114
  have h2548 := rel_symm h111
  have h2549 := rel_chain h2547 h2548
  have h2550 := rel_chain h2549 h135
  have h2551 := rel_symm h139
  have h2552 := rel_chain h2550 h2551
  have h2553 := rel_chain h2552 h134
  have h2554 := rel_symm h130
  have h2555 := rel_chain h2553 h2554
  have h2556 := rel_chain h2555 h142
  have h2557 := rel_chain h2556 h3
  have h2558 := rel_symm h1
  have h2559 := rel_chain h2557 h2558
  have h2560 := rel_chain h2559 h12
  have h2561 := rel_symm h13
  have h2562 := rel_chain h2560 h2561
  have h2563 := rel_chain h2562 h7
  have h2564 := rel_symm h9
  have h2565 := rel_chain h2563 h2564
  have h2566 := rel_symm h162
  have h2567 := rel_chain h2565 h2566
  have h2568 := rel_chain h2567 h542
  have h2569 := rel_symm h551
  have h2570 := rel_chain h2568 h2569
  have h2571 := rel_symm h2139
  have h2572 := rel_chain h2570 h2571
  have h2573 := rel_symm h366
  have h2574 := rel_chain h387 h2573
  have h2575 := rel_chain h2574 h116
  have h2576 := rel_symm h114
  have h2577 := rel_chain h2575 h2576
  have h2578 := rel_chain h2577 h110
  have h2579 := rel_symm h107
  have h2580 := rel_chain h2578 h2579
  have h2581 := rel_chain h2580 h124
  have h2582 := rel_symm h126
  have h2583 := rel_chain h2581 h2582
  have h2584 := rel_chain h2583 h266
  have h2585 := rel_symm h305
  have h2586 := rel_chain h2584 h2585
  have h2587 := rel_chain h2586 h726
  have h2588 := rel_symm h727
  have h2589 := rel_chain h2587 h2588
  have h2590 : Rel true (B [-6, -4, -3, 4, 6, 8]) (B [-6, -3, 5, 6, 7, 8]) := by
    have G := gp [-6, -3, 6, 8] (by decide) (-4) 4 5 7 (by decide)
    change (-(B [-6, -4, -3, 4, 6, 8])) * (-(B [-6, -3, 5, 6, 7, 8])) - (-(B [-6, -4, -3, 5, 6, 8])) * (-(B [-6, -3, 4, 6, 7, 8])) + (B [-6, -4, -3, 6, 7, 8]) * (B [-6, -3, 4, 5, 6, 8]) = 0 at G
    have z0 : (B [-6, -4, -3, 5, 6, 8]) * (B [-6, -3, 4, 6, 7, 8]) > 0 := h2572
    have z1 : (B [-6, -4, -3, 6, 7, 8]) * (B [-6, -3, 4, 5, 6, 8]) < 0 := h2589
    change (B [-6, -4, -3, 4, 6, 8]) * (B [-6, -3, 5, 6, 7, 8]) > 0
    linarith only [G, z0, z1]
  have h2591 := rel_symm h3
  have h2592 := rel_chain h0 h2591
  have h2593 := rel_symm h142
  have h2594 := rel_chain h2592 h2593
  have h2595 := rel_chain h2594 h130
  have h2596 := rel_symm h134
  have h2597 := rel_chain h2595 h2596
  have h2598 := rel_chain h2597 h139
  have h2599 := rel_symm h135
  have h2600 := rel_chain h2598 h2599
  have h2601 := rel_chain h2600 h99
  have h2602 := rel_symm h104
  have h2603 := rel_chain h2601 h2602
  have h2604 := rel_chain h2603 h318
  have h2605 := rel_symm h319
  have h2606 := rel_chain h2604 h2605
  have h2607 := rel_symm h1621
  have h2608 := rel_chain h2606 h2607
  have h2609 := rel_chain h2608 h1532
  have h2610 := rel_symm h3
  have h2611 := rel_chain h30 h2610
  have h2612 := rel_symm h142
  have h2613 := rel_chain h2611 h2612
  have h2614 := rel_chain h2613 h130
  have h2615 := rel_symm h134
  have h2616 := rel_chain h2614 h2615
  have h2617 := rel_chain h2616 h139
  have h2618 := rel_symm h136
  have h2619 := rel_chain h2617 h2618
  have h2620 : Rel true (B [-8, -5, -4, -3, 3, 8]) (B [-7, -6, -5, -4, -3, 3]) := by
    have G := gp [-5, -4, -3, 3] (by decide) (-8) (-7) (-6) 8 (by decide)
    change (B [-8, -7, -5, -4, -3, 3]) * (B [-6, -5, -4, -3, 3, 8]) - (B [-8, -6, -5, -4, -3, 3]) * (B [-7, -5, -4, -3, 3, 8]) + (B [-8, -5, -4, -3, 3, 8]) * (B [-7, -6, -5, -4, -3, 3]) = 0 at G
    have z0 : (B [-8, -7, -5, -4, -3, 3]) * (B [-6, -5, -4, -3, 3, 8]) < 0 := h2609
    have z1 : (B [-8, -6, -5, -4, -3, 3]) * (B [-7, -5, -4, -3, 3, 8]) > 0 := h2619
    change (B [-8, -5, -4, -3, 3, 8]) * (B [-7, -6, -5, -4, -3, 3]) > 0
    linarith only [G, z0, z1]
  have h2621 := rel_symm h7
  have h2622 := rel_chain h6 h2621
  have h2623 := rel_chain h2622 h13
  have h2624 := rel_symm h12
  have h2625 := rel_chain h2623 h2624
  have h2626 := rel_chain h2625 h1
  have h2627 := rel_symm h3
  have h2628 := rel_chain h2626 h2627
  have h2629 := rel_symm h142
  have h2630 := rel_chain h2628 h2629
  have h2631 := rel_chain h2630 h130
  have h2632 := rel_symm h134
  have h2633 := rel_chain h2631 h2632
  have h2634 := rel_chain h2633 h139
  have h2635 := rel_symm h135
  have h2636 := rel_chain h2634 h2635
  have h2637 := rel_chain h2636 h99
  have h2638 := rel_symm h104
  have h2639 := rel_chain h2637 h2638
  have h2640 := rel_chain h2639 h318
  have h2641 := rel_symm h319
  have h2642 := rel_chain h2640 h2641
  have h2643 := rel_symm h1728
  have h2644 := rel_chain h2642 h2643
  have h2645 := rel_chain h2644 h1713
  have h2646 := rel_symm h7
  have h2647 := rel_chain h36 h2646
  have h2648 := rel_chain h2647 h13
  have h2649 := rel_symm h12
  have h2650 := rel_chain h2648 h2649
  have h2651 := rel_chain h2650 h1
  have h2652 := rel_symm h3
  have h2653 := rel_chain h2651 h2652
  have h2654 := rel_symm h142
  have h2655 := rel_chain h2653 h2654
  have h2656 := rel_chain h2655 h130
  have h2657 := rel_symm h134
  have h2658 := rel_chain h2656 h2657
  have h2659 := rel_chain h2658 h139
  have h2660 := rel_symm h137
  have h2661 := rel_chain h2659 h2660
  have h2662 : Rel true (B [-8, -5, -4, -3, 4, 8]) (B [-7, -6, -5, -4, -3, 4]) := by
    have G := gp [-5, -4, -3, 4] (by decide) (-8) (-7) (-6) 8 (by decide)
    change (B [-8, -7, -5, -4, -3, 4]) * (B [-6, -5, -4, -3, 4, 8]) - (B [-8, -6, -5, -4, -3, 4]) * (B [-7, -5, -4, -3, 4, 8]) + (B [-8, -5, -4, -3, 4, 8]) * (B [-7, -6, -5, -4, -3, 4]) = 0 at G
    have z0 : (B [-8, -7, -5, -4, -3, 4]) * (B [-6, -5, -4, -3, 4, 8]) < 0 := h2645
    have z1 : (B [-8, -6, -5, -4, -3, 4]) * (B [-7, -5, -4, -3, 4, 8]) > 0 := h2661
    change (B [-8, -5, -4, -3, 4, 8]) * (B [-7, -6, -5, -4, -3, 4]) > 0
    linarith only [G, z0, z1]
  have h2663 := rel_symm h1336
  have h2664 := rel_chain h2445 h2663
  have h2665 := rel_symm h134
  have h2666 := rel_chain h2664 h2665
  have h2667 := rel_chain h2666 h525
  have h2668 := rel_symm h527
  have h2669 := rel_chain h2667 h2668
  have h2670 := rel_symm h1336
  have h2671 := rel_chain h2620 h2670
  have h2672 := rel_symm h134
  have h2673 := rel_chain h2671 h2672
  have h2674 := rel_chain h2673 h139
  have h2675 := rel_symm h135
  have h2676 := rel_chain h2674 h2675
  have h2677 := rel_chain h2676 h111
  have h2678 := rel_symm h114
  have h2679 := rel_chain h2677 h2678
  have h2680 := rel_chain h2679 h110
  have h2681 := rel_symm h109
  have h2682 := rel_chain h2680 h2681
  have h2683 := rel_chain h2682 h360
  have h2684 := rel_symm h365
  have h2685 := rel_chain h2683 h2684
  have h2686 := rel_chain h2685 h617
  have h2687 := rel_symm h618
  have h2688 := rel_chain h2686 h2687
  have h2689 := rel_symm h1940
  have h2690 := rel_chain h2688 h2689
  have h2691 := rel_symm h2538
  have h2692 := rel_chain h2690 h2691
  have h2693 : Rel false (B [-8, -4, -3, 3, 6, 8]) (B [-6, -5, -4, -3, 3, 8]) := by
    have G := gp [-4, -3, 3, 8] (by decide) (-8) (-6) (-5) 6 (by decide)
    change (B [-8, -6, -4, -3, 3, 8]) * (-(B [-5, -4, -3, 3, 6, 8])) - (B [-8, -5, -4, -3, 3, 8]) * (-(B [-6, -4, -3, 3, 6, 8])) + (-(B [-8, -4, -3, 3, 6, 8])) * (B [-6, -5, -4, -3, 3, 8]) = 0 at G
    have z0 : (B [-8, -6, -4, -3, 3, 8]) * (B [-5, -4, -3, 3, 6, 8]) > 0 := h2669
    have z1 : (B [-8, -5, -4, -3, 3, 8]) * (B [-6, -4, -3, 3, 6, 8]) < 0 := h2692
    change (B [-8, -4, -3, 3, 6, 8]) * (B [-6, -5, -4, -3, 3, 8]) < 0
    linarith only [G, z0, z1]
  have h2694 := rel_symm h1253
  have h2695 := rel_chain h2483 h2694
  have h2696 := rel_chain h2695 h1282
  have h2697 := rel_chain h2696 h101
  have h2698 := rel_symm h99
  have h2699 := rel_chain h2697 h2698
  have h2700 := rel_chain h2699 h135
  have h2701 := rel_symm h139
  have h2702 := rel_chain h2700 h2701
  have h2703 := rel_chain h2702 h525
  have h2704 := rel_symm h528
  have h2705 := rel_chain h2703 h2704
  have h2706 := rel_symm h1253
  have h2707 := rel_chain h2662 h2706
  have h2708 := rel_chain h2707 h1282
  have h2709 := rel_chain h2708 h101
  have h2710 := rel_symm h99
  have h2711 := rel_chain h2709 h2710
  have h2712 := rel_chain h2711 h111
  have h2713 := rel_symm h114
  have h2714 := rel_chain h2712 h2713
  have h2715 := rel_chain h2714 h110
  have h2716 := rel_symm h109
  have h2717 := rel_chain h2715 h2716
  have h2718 := rel_chain h2717 h360
  have h2719 := rel_symm h365
  have h2720 := rel_chain h2718 h2719
  have h2721 := rel_chain h2720 h617
  have h2722 := rel_symm h618
  have h2723 := rel_chain h2721 h2722
  have h2724 := rel_symm h2296
  have h2725 := rel_chain h2723 h2724
  have h2726 := rel_symm h2590
  have h2727 := rel_chain h2725 h2726
  have h2728 : Rel false (B [-8, -4, -3, 4, 6, 8]) (B [-6, -5, -4, -3, 4, 8]) := by
    have G := gp [-4, -3, 4, 8] (by decide) (-8) (-6) (-5) 6 (by decide)
    change (B [-8, -6, -4, -3, 4, 8]) * (-(B [-5, -4, -3, 4, 6, 8])) - (B [-8, -5, -4, -3, 4, 8]) * (-(B [-6, -4, -3, 4, 6, 8])) + (-(B [-8, -4, -3, 4, 6, 8])) * (B [-6, -5, -4, -3, 4, 8]) = 0 at G
    have z0 : (B [-8, -6, -4, -3, 4, 8]) * (B [-5, -4, -3, 4, 6, 8]) > 0 := h2705
    have z1 : (B [-8, -5, -4, -3, 4, 8]) * (B [-6, -4, -3, 4, 6, 8]) < 0 := h2727
    change (B [-8, -4, -3, 4, 6, 8]) * (B [-6, -5, -4, -3, 4, 8]) < 0
    linarith only [G, z0, z1]
  have h2729 := rel_symm h1532
  have h2730 := rel_chain h2693 h2729
  have h2731 := rel_chain h2730 h1621
  have h2732 := rel_chain h2731 h319
  have h2733 := rel_symm h318
  have h2734 := rel_chain h2732 h2733
  have h2735 := rel_chain h2734 h104
  have h2736 := rel_symm h99
  have h2737 := rel_chain h2735 h2736
  have h2738 := rel_chain h2737 h135
  have h2739 := rel_symm h139
  have h2740 := rel_chain h2738 h2739
  have h2741 := rel_chain h2740 h134
  have h2742 := rel_symm h130
  have h2743 := rel_chain h2741 h2742
  have h2744 := rel_chain h2743 h142
  have h2745 := rel_chain h2744 h3
  have h2746 := rel_symm h1
  have h2747 := rel_chain h2745 h2746
  have h2748 := rel_chain h2747 h12
  have h2749 := rel_symm h15
  have h2750 := rel_chain h2748 h2749
  have h2751 := rel_chain h2750 h18
  have h2752 := rel_symm h21
  have h2753 := rel_chain h2751 h2752
  have h2754 := rel_chain h2753 h27
  have h2755 := rel_symm h25
  have h2756 := rel_chain h2754 h2755
  have h2757 := rel_symm h265
  have h2758 := rel_chain h2756 h2757
  have h2759 := rel_chain h2758 h633
  have h2760 := rel_symm h669
  have h2761 := rel_chain h2759 h2760
  have h2762 := rel_chain h2409 h82
  have h2763 := rel_chain h2762 h28
  have h2764 := rel_symm h27
  have h2765 := rel_chain h2763 h2764
  have h2766 := rel_chain h2765 h21
  have h2767 := rel_symm h18
  have h2768 := rel_chain h2766 h2767
  have h2769 := rel_chain h2768 h15
  have h2770 := rel_symm h12
  have h2771 := rel_chain h2769 h2770
  have h2772 := rel_chain h2771 h1
  have h2773 := rel_symm h3
  have h2774 := rel_chain h2772 h2773
  have h2775 := rel_symm h142
  have h2776 := rel_chain h2774 h2775
  have h2777 := rel_chain h2776 h130
  have h2778 := rel_symm h134
  have h2779 := rel_chain h2777 h2778
  have h2780 := rel_chain h2779 h139
  have h2781 := rel_symm h135
  have h2782 := rel_chain h2780 h2781
  have h2783 := rel_chain h2782 h111
  have h2784 := rel_symm h114
  have h2785 := rel_chain h2783 h2784
  have h2786 := rel_chain h2785 h110
  have h2787 := rel_symm h108
  have h2788 := rel_chain h2786 h2787
  have h2789 := rel_chain h2788 h180
  have h2790 := rel_symm h196
  have h2791 := rel_chain h2789 h2790
  have h2792 := rel_chain h2791 h596
  have h2793 := rel_symm h613
  have h2794 := rel_chain h2792 h2793
  have h2795 : Rel true (B [-8, -4, 3, 5, 6, 8]) (B [-4, -3, 3, 4, 6, 8]) := by
    have G := gp [-4, 3, 6, 8] (by decide) (-8) (-3) 4 5 (by decide)
    change (-(B [-8, -4, -3, 3, 6, 8])) * (B [-4, 3, 4, 5, 6, 8]) - (B [-8, -4, 3, 4, 6, 8]) * (-(B [-4, -3, 3, 5, 6, 8])) + (B [-8, -4, 3, 5, 6, 8]) * (-(B [-4, -3, 3, 4, 6, 8])) = 0 at G
    have z0 : (B [-8, -4, -3, 3, 6, 8]) * (B [-4, 3, 4, 5, 6, 8]) < 0 := h2761
    have z1 : (B [-8, -4, 3, 4, 6, 8]) * (B [-4, -3, 3, 5, 6, 8]) > 0 := h2794
    change (B [-8, -4, 3, 5, 6, 8]) * (B [-4, -3, 3, 4, 6, 8]) > 0
    linarith only [G, z0, z1]
  have h2796 := rel_symm h1713
  have h2797 := rel_chain h2728 h2796
  have h2798 := rel_chain h2797 h1728
  have h2799 := rel_chain h2798 h319
  have h2800 := rel_symm h318
  have h2801 := rel_chain h2799 h2800
  have h2802 := rel_chain h2801 h104
  have h2803 := rel_symm h99
  have h2804 := rel_chain h2802 h2803
  have h2805 := rel_chain h2804 h135
  have h2806 := rel_symm h139
  have h2807 := rel_chain h2805 h2806
  have h2808 := rel_chain h2807 h134
  have h2809 := rel_symm h130
  have h2810 := rel_chain h2808 h2809
  have h2811 := rel_chain h2810 h142
  have h2812 := rel_symm h145
  have h2813 := rel_chain h2811 h2812
  have h2814 := rel_chain h2813 h531
  have h2815 := rel_symm h540
  have h2816 := rel_chain h2814 h2815
  have h2817 := rel_chain h2816 h1899
  have h2818 := rel_chain h2409 h82
  have h2819 := rel_chain h2818 h28
  have h2820 := rel_symm h27
  have h2821 := rel_chain h2819 h2820
  have h2822 := rel_chain h2821 h21
  have h2823 := rel_symm h18
  have h2824 := rel_chain h2822 h2823
  have h2825 := rel_chain h2824 h15
  have h2826 := rel_symm h12
  have h2827 := rel_chain h2825 h2826
  have h2828 := rel_chain h2827 h1
  have h2829 := rel_symm h3
  have h2830 := rel_chain h2828 h2829
  have h2831 := rel_symm h142
  have h2832 := rel_chain h2830 h2831
  have h2833 := rel_chain h2832 h130
  have h2834 := rel_symm h134
  have h2835 := rel_chain h2833 h2834
  have h2836 := rel_chain h2835 h139
  have h2837 := rel_symm h135
  have h2838 := rel_chain h2836 h2837
  have h2839 := rel_chain h2838 h111
  have h2840 := rel_symm h114
  have h2841 := rel_chain h2839 h2840
  have h2842 := rel_chain h2841 h110
  have h2843 := rel_symm h107
  have h2844 := rel_chain h2842 h2843
  have h2845 := rel_chain h2844 h124
  have h2846 := rel_symm h126
  have h2847 := rel_chain h2845 h2846
  have h2848 := rel_chain h2847 h266
  have h2849 := rel_symm h305
  have h2850 := rel_chain h2848 h2849
  have h2851 := rel_chain h2850 h726
  have h2852 := rel_symm h728
  have h2853 := rel_chain h2851 h2852
  have h2854 := rel_chain h2853 h2263
  have h2855 := rel_symm h2210
  have h2856 := rel_chain h2349 h2855
  have h2857 := rel_chain h2856 h551
  have h2858 := rel_symm h542
  have h2859 := rel_chain h2857 h2858
  have h2860 := rel_chain h2859 h162
  have h2861 := rel_chain h2860 h9
  have h2862 := rel_symm h7
  have h2863 := rel_chain h2861 h2862
  have h2864 := rel_chain h2863 h13
  have h2865 := rel_symm h15
  have h2866 := rel_chain h2864 h2865
  have h2867 := rel_chain h2866 h18
  have h2868 := rel_symm h21
  have h2869 := rel_chain h2867 h2868
  have h2870 := rel_chain h2869 h27
  have h2871 := rel_symm h25
  have h2872 := rel_chain h2870 h2871
  have h2873 := rel_symm h265
  have h2874 := rel_chain h2872 h2873
  have h2875 := rel_chain h2874 h633
  have h2876 := rel_chain h2875 h2795
  have h2877 : False := by
    have G := gp [-4, 4, 6, 8] (by decide) (-8) (-3) 3 7 (by decide)
    change (-(B [-8, -4, -3, 4, 6, 8])) * (B [-4, 3, 4, 6, 7, 8]) - (-(B [-8, -4, 3, 4, 6, 8])) * (B [-4, -3, 4, 6, 7, 8]) + (-(B [-8, -4, 4, 6, 7, 8])) * (B [-4, -3, 3, 4, 6, 8]) = 0 at G
    have z0 : (B [-8, -4, -3, 4, 6, 8]) * (B [-4, 3, 4, 6, 7, 8]) < 0 := h2817
    have z1 : (B [-8, -4, 3, 4, 6, 8]) * (B [-4, -3, 4, 6, 7, 8]) > 0 := h2854
    have z2 : (B [-8, -4, 4, 6, 7, 8]) * (B [-4, -3, 3, 4, 6, 8]) < 0 := h2876
    linarith only [G, z0, z1, z2]
  exact h2877

theorem no_brackets_4 (B : List ℤ → ℝ) (gp : ThreeTerm 4 B)
    (sides : FacetSides B retained4 vertices4) : False := by
  exact certificate4Case0 B gp sides

#print axioms no_brackets_4
end KiwiLean.Wave14_4
