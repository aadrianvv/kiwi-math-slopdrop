module
public import KiwiLean.Wave14_4Sign
import all Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

@[expose] public section
namespace KiwiLean.Wave14_4
set_option maxHeartbeats 0
set_option maxRecDepth 12000
def retained3 : List (List ℤ) := [[-7, -5, -4, 3],
  [-7, -5, -3, 4],
  [-7, -5, 3, 4],
  [-7, 3, 4, 6],
  [-7, 3, 5, 6],
  [-6, -5, -3, 7],
  [-6, -4, -3, 5],
  [-6, -4, -3, 7],
  [-6, -4, 3, 5],
  [-6, -3, 4, 5],
  [-5, -4, 3, 6],
  [-5, -3, 4, 6],
  [-5, 3, 4, 6],
  [-4, -3, 5, 7],
  [-4, 3, 5, 7],
  [-3, 4, 5, 7]]
def vertices3 : List ℤ := [-7, -6, -5, -4, -3, 3, 4, 5, 6, 7]

private theorem certificate3Case0 (B : List ℤ → ℝ) (gp : ThreeTerm 3 B)
    (sides : FacetSides B retained3 vertices3) (bridge : Rel false (B [-7, -5, -4, -3, 3]) (B [-6, -5, -4, -3, 7])) : False := by
  have h0 : Rel true (B [-7, -5, -4, -3, 3]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h1 : Rel false (B [-7, -5, -4, 3, 4]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 4 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 : Rel false (B [-7, -5, -4, 3, 5]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 : Rel false (B [-7, -5, -4, 3, 6]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 : Rel false (B [-7, -5, -4, 3, 7]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h6 : Rel true (B [-7, -5, -3, 3, 4]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 3 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : Rel false (B [-7, -5, -3, 4, 5]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h8 : Rel false (B [-7, -5, -3, 4, 6]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h9 : Rel false (B [-7, -5, -3, 4, 7]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h10 : Rel false (B [-7, -5, -4, 3, 4]) (B [-7, -6, -5, 3, 4]) :=
    checked_facet sides [-7, -5, 3, 4] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h11 : Rel false (B [-7, -5, -3, 3, 4]) (B [-7, -6, -5, 3, 4]) :=
    checked_facet sides [-7, -5, 3, 4] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h12 : Rel false (B [-7, -5, 3, 4, 5]) (B [-7, -6, -5, 3, 4]) :=
    checked_facet sides [-7, -5, 3, 4] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h13 : Rel false (B [-7, -5, 3, 4, 6]) (B [-7, -6, -5, 3, 4]) :=
    checked_facet sides [-7, -5, 3, 4] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h15 : Rel true (B [-7, -5, 3, 4, 6]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] (-5) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h16 : Rel true (B [-7, -4, 3, 4, 6]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : Rel true (B [-7, -3, 3, 4, 6]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h18 : Rel true (B [-7, 3, 4, 5, 6]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h19 : Rel false (B [-7, 3, 4, 6, 7]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h20 : Rel true (B [-7, -5, 3, 5, 6]) (B [-7, -6, 3, 5, 6]) :=
    checked_facet sides [-7, 3, 5, 6] (-5) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h21 : Rel true (B [-7, -4, 3, 5, 6]) (B [-7, -6, 3, 5, 6]) :=
    checked_facet sides [-7, 3, 5, 6] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h23 : Rel false (B [-7, 3, 4, 5, 6]) (B [-7, -6, 3, 5, 6]) :=
    checked_facet sides [-7, 3, 5, 6] 4 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h25 : Rel true (B [-6, -5, -4, -3, 7]) (B [-7, -6, -5, -3, 7]) :=
    checked_facet sides [-6, -5, -3, 7] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h27 : Rel false (B [-6, -5, -3, 4, 7]) (B [-7, -6, -5, -3, 7]) :=
    checked_facet sides [-6, -5, -3, 7] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h28 : Rel false (B [-6, -5, -3, 5, 7]) (B [-7, -6, -5, -3, 7]) :=
    checked_facet sides [-6, -5, -3, 7] 5 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h30 : Rel false (B [-6, -5, -4, -3, 5]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h31 : Rel false (B [-6, -4, -3, 3, 5]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h32 : Rel false (B [-6, -4, -3, 4, 5]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h34 : Rel true (B [-6, -4, -3, 5, 7]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h35 : Rel false (B [-6, -5, -4, -3, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h36 : Rel false (B [-6, -4, -3, 3, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h38 : Rel false (B [-6, -4, -3, 5, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] 5 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h39 : Rel false (B [-6, -4, -3, 6, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] 6 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h41 : Rel true (B [-6, -4, -3, 3, 5]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] (-3) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h42 : Rel false (B [-6, -4, 3, 4, 5]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h43 : Rel true (B [-6, -4, 3, 5, 6]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] 6 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h44 : Rel true (B [-6, -4, 3, 5, 7]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h45 : Rel false (B [-6, -5, -3, 4, 5]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h46 : Rel false (B [-6, -4, -3, 4, 5]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h47 : Rel true (B [-6, -3, 3, 4, 5]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h48 : Rel true (B [-6, -3, 4, 5, 6]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] 6 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h49 : Rel true (B [-6, -3, 4, 5, 7]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h50 : Rel true (B [-6, -5, -4, 3, 6]) (B [-7, -5, -4, 3, 6]) :=
    checked_facet sides [-5, -4, 3, 6] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h52 : Rel false (B [-5, -4, 3, 4, 6]) (B [-7, -5, -4, 3, 6]) :=
    checked_facet sides [-5, -4, 3, 6] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h53 : Rel false (B [-5, -4, 3, 5, 6]) (B [-7, -5, -4, 3, 6]) :=
    checked_facet sides [-5, -4, 3, 6] 5 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h54 : Rel true (B [-5, -4, 3, 6, 7]) (B [-7, -5, -4, 3, 6]) :=
    checked_facet sides [-5, -4, 3, 6] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h55 : Rel true (B [-6, -5, -3, 4, 6]) (B [-7, -5, -3, 4, 6]) :=
    checked_facet sides [-5, -3, 4, 6] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h57 : Rel true (B [-5, -3, 3, 4, 6]) (B [-7, -5, -3, 4, 6]) :=
    checked_facet sides [-5, -3, 4, 6] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h58 : Rel false (B [-5, -3, 4, 5, 6]) (B [-7, -5, -3, 4, 6]) :=
    checked_facet sides [-5, -3, 4, 6] 5 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h59 : Rel true (B [-5, -3, 4, 6, 7]) (B [-7, -5, -3, 4, 6]) :=
    checked_facet sides [-5, -3, 4, 6] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h60 : Rel true (B [-6, -5, 3, 4, 6]) (B [-7, -5, 3, 4, 6]) :=
    checked_facet sides [-5, 3, 4, 6] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h75 : Rel true (B [-6, -4, -3, 5, 7]) (B [-7, -4, -3, 5, 7]) :=
    checked_facet sides [-4, -3, 5, 7] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h77 : Rel true (B [-4, -3, 3, 5, 7]) (B [-7, -4, -3, 5, 7]) :=
    checked_facet sides [-4, -3, 5, 7] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h78 : Rel true (B [-4, -3, 4, 5, 7]) (B [-7, -4, -3, 5, 7]) :=
    checked_facet sides [-4, -3, 5, 7] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h80 : Rel true (B [-6, -4, 3, 5, 7]) (B [-7, -4, 3, 5, 7]) :=
    checked_facet sides [-4, 3, 5, 7] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h92 : Rel false (B [-4, 3, 5, 6, 7]) (B [-7, -4, 3, 5, 7]) :=
    checked_facet sides [-4, 3, 5, 7] 6 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h93 : Rel true (B [-6, -3, 4, 5, 7]) (B [-7, -3, 4, 5, 7]) :=
    checked_facet sides [-3, 4, 5, 7] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h105 : Rel false (B [-3, 4, 5, 6, 7]) (B [-7, -3, 4, 5, 7]) :=
    checked_facet sides [-3, 4, 5, 7] 6 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h106 := bridge
  have h107 := rel_symm h0
  have h108 := rel_chain h107 h106
  have h109 := rel_chain h108 h35
  have h110 := rel_symm h38
  have h111 := rel_chain h109 h110
  have h112 := rel_chain h111 h34
  have h113 := rel_symm h31
  have h114 := rel_chain h112 h113
  have h115 := rel_chain h114 h41
  have h116 := rel_symm h44
  have h117 := rel_chain h115 h116
  have h118 := rel_chain h117 h80
  have h119 := rel_symm h41
  have h120 := rel_chain h119 h31
  have h121 := rel_symm h34
  have h122 := rel_chain h120 h121
  have h123 := rel_chain h122 h38
  have h124 := rel_symm h35
  have h125 := rel_chain h123 h124
  have h126 := rel_symm h106
  have h127 := rel_chain h125 h126
  have h128 := rel_chain h127 h0
  have h129 := rel_symm h4
  have h130 := rel_chain h128 h129
  have h131 : Rel false (B [-7, -6, -4, 3, 7]) (B [-7, -5, -4, 3, 5]) := by
    have G := gp [-7, -4, 3] (by decide) (-6) (-5) 5 7 (by decide)
    change (B [-7, -6, -5, -4, 3]) * (B [-7, -4, 3, 5, 7]) - (B [-7, -6, -4, 3, 5]) * (B [-7, -5, -4, 3, 7]) + (B [-7, -6, -4, 3, 7]) * (B [-7, -5, -4, 3, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -4, 3]) * (B [-7, -4, 3, 5, 7]) > 0 := h118
    have z1 : (B [-7, -6, -4, 3, 5]) * (B [-7, -5, -4, 3, 7]) < 0 := h130
    change (B [-7, -6, -4, 3, 7]) * (B [-7, -5, -4, 3, 5]) < 0
    linarith only [G, z0, z1]
  have h132 := rel_symm h38
  have h133 := rel_chain h132 h34
  have h134 := rel_symm h31
  have h135 := rel_chain h133 h134
  have h136 := rel_chain h135 h41
  have h137 := rel_symm h44
  have h138 := rel_chain h136 h137
  have h139 := rel_chain h138 h80
  have h140 := rel_chain h131 h2
  have h141 := rel_symm h0
  have h142 := rel_chain h140 h141
  have h143 := rel_chain h142 h106
  have h144 := rel_chain h143 h35
  have h145 := rel_symm h38
  have h146 := rel_chain h144 h145
  have h147 := rel_chain h146 h75
  have h148 : Rel false (B [-7, -6, -4, 5, 7]) (B [-7, -4, -3, 3, 7]) := by
    have G := gp [-7, -4, 7] (by decide) (-6) (-3) 3 5 (by decide)
    change (-(B [-7, -6, -4, -3, 7])) * (B [-7, -4, 3, 5, 7]) - (-(B [-7, -6, -4, 3, 7])) * (B [-7, -4, -3, 5, 7]) + (-(B [-7, -6, -4, 5, 7])) * (B [-7, -4, -3, 3, 7]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 7]) * (B [-7, -4, 3, 5, 7]) > 0 := h139
    have z1 : (B [-7, -6, -4, 3, 7]) * (B [-7, -4, -3, 5, 7]) < 0 := h147
    change (B [-7, -6, -4, 5, 7]) * (B [-7, -4, -3, 3, 7]) < 0
    linarith only [G, z0, z1]
  have h149 := rel_symm h6
  have h150 := rel_chain h149 h11
  have h151 := rel_symm h10
  have h152 := rel_chain h150 h151
  have h153 := rel_chain h152 h1
  have h154 := rel_symm h0
  have h155 := rel_chain h153 h154
  have h156 := rel_chain h155 h106
  have h157 := rel_chain h156 h35
  have h158 := rel_symm h38
  have h159 := rel_chain h157 h158
  have h160 := rel_chain h159 h34
  have h161 := rel_symm h32
  have h162 := rel_chain h160 h161
  have h163 := rel_chain h162 h46
  have h164 := rel_symm h49
  have h165 := rel_chain h163 h164
  have h166 := rel_chain h165 h93
  have h167 := rel_symm h46
  have h168 := rel_chain h167 h32
  have h169 := rel_symm h34
  have h170 := rel_chain h168 h169
  have h171 := rel_chain h170 h38
  have h172 := rel_symm h35
  have h173 := rel_chain h171 h172
  have h174 := rel_symm h106
  have h175 := rel_chain h173 h174
  have h176 := rel_chain h175 h0
  have h177 := rel_symm h1
  have h178 := rel_chain h176 h177
  have h179 := rel_chain h178 h10
  have h180 := rel_symm h11
  have h181 := rel_chain h179 h180
  have h182 := rel_chain h181 h6
  have h183 := rel_symm h9
  have h184 := rel_chain h182 h183
  have h185 : Rel false (B [-7, -6, -3, 4, 7]) (B [-7, -5, -3, 4, 5]) := by
    have G := gp [-7, -3, 4] (by decide) (-6) (-5) 5 7 (by decide)
    change (B [-7, -6, -5, -3, 4]) * (B [-7, -3, 4, 5, 7]) - (B [-7, -6, -3, 4, 5]) * (B [-7, -5, -3, 4, 7]) + (B [-7, -6, -3, 4, 7]) * (B [-7, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-7, -3, 4, 5, 7]) > 0 := h166
    have z1 : (B [-7, -6, -3, 4, 5]) * (B [-7, -5, -3, 4, 7]) < 0 := h184
    change (B [-7, -6, -3, 4, 7]) * (B [-7, -5, -3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h186 := rel_symm h38
  have h187 := rel_chain h186 h34
  have h188 := rel_symm h32
  have h189 := rel_chain h187 h188
  have h190 := rel_chain h189 h46
  have h191 := rel_symm h49
  have h192 := rel_chain h190 h191
  have h193 := rel_chain h192 h93
  have h194 := rel_chain h185 h7
  have h195 := rel_symm h6
  have h196 := rel_chain h194 h195
  have h197 := rel_chain h196 h11
  have h198 := rel_symm h10
  have h199 := rel_chain h197 h198
  have h200 := rel_chain h199 h1
  have h201 := rel_symm h0
  have h202 := rel_chain h200 h201
  have h203 := rel_chain h202 h106
  have h204 := rel_chain h203 h35
  have h205 := rel_symm h38
  have h206 := rel_chain h204 h205
  have h207 := rel_chain h206 h75
  have h208 : Rel true (B [-7, -6, -3, 5, 7]) (B [-7, -4, -3, 4, 7]) := by
    have G := gp [-7, -3, 7] (by decide) (-6) (-4) 4 5 (by decide)
    change (B [-7, -6, -4, -3, 7]) * (B [-7, -3, 4, 5, 7]) - (-(B [-7, -6, -3, 4, 7])) * (-(B [-7, -4, -3, 5, 7])) + (-(B [-7, -6, -3, 5, 7])) * (-(B [-7, -4, -3, 4, 7])) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 7]) * (B [-7, -3, 4, 5, 7]) < 0 := h193
    have z1 : (B [-7, -6, -3, 4, 7]) * (B [-7, -4, -3, 5, 7]) > 0 := h207
    change (B [-7, -6, -3, 5, 7]) * (B [-7, -4, -3, 4, 7]) > 0
    linarith only [G, z0, z1]
  have h209 := rel_symm h41
  have h210 := rel_chain h209 h31
  have h211 := rel_symm h34
  have h212 := rel_chain h210 h211
  have h213 := rel_chain h212 h38
  have h214 := rel_symm h35
  have h215 := rel_chain h213 h214
  have h216 := rel_symm h106
  have h217 := rel_chain h215 h216
  have h218 := rel_chain h217 h0
  have h219 := rel_symm h1
  have h220 := rel_chain h218 h219
  have h221 := rel_chain h220 h10
  have h222 := rel_symm h13
  have h223 := rel_chain h221 h222
  have h224 := rel_chain h223 h15
  have h225 := rel_symm h18
  have h226 := rel_chain h224 h225
  have h227 := rel_chain h226 h23
  have h228 := rel_symm h20
  have h229 := rel_chain h227 h228
  have h230 := rel_symm h23
  have h231 := rel_chain h230 h18
  have h232 := rel_symm h15
  have h233 := rel_chain h231 h232
  have h234 := rel_chain h233 h13
  have h235 := rel_symm h10
  have h236 := rel_chain h234 h235
  have h237 := rel_chain h236 h1
  have h238 := rel_symm h2
  have h239 := rel_chain h237 h238
  have h240 : Rel true (B [-7, -6, -5, 3, 5]) (B [-7, -4, 3, 5, 6]) := by
    have G := gp [-7, 3, 5] (by decide) (-6) (-5) (-4) 6 (by decide)
    change (B [-7, -6, -5, 3, 5]) * (B [-7, -4, 3, 5, 6]) - (B [-7, -6, -4, 3, 5]) * (B [-7, -5, 3, 5, 6]) + (B [-7, -6, 3, 5, 6]) * (B [-7, -5, -4, 3, 5]) = 0 at G
    have z0 : (B [-7, -6, -4, 3, 5]) * (B [-7, -5, 3, 5, 6]) > 0 := h229
    have z1 : (B [-7, -6, 3, 5, 6]) * (B [-7, -5, -4, 3, 5]) < 0 := h239
    change (B [-7, -6, -5, 3, 5]) * (B [-7, -4, 3, 5, 6]) > 0
    linarith only [G, z0, z1]
  have h241 := rel_chain h240 h21
  have h242 := rel_symm h23
  have h243 := rel_chain h241 h242
  have h244 := rel_symm h23
  have h245 := rel_chain h244 h18
  have h246 := rel_symm h15
  have h247 := rel_chain h245 h246
  have h248 := rel_chain h247 h13
  have h249 := rel_symm h12
  have h250 := rel_chain h248 h249
  have h251 : Rel false (B [-7, -6, 3, 4, 5]) (B [-7, -5, 3, 5, 6]) := by
    have G := gp [-7, 3, 5] (by decide) (-6) (-5) 4 6 (by decide)
    change (B [-7, -6, -5, 3, 5]) * (-(B [-7, 3, 4, 5, 6])) - (-(B [-7, -6, 3, 4, 5])) * (B [-7, -5, 3, 5, 6]) + (B [-7, -6, 3, 5, 6]) * (-(B [-7, -5, 3, 4, 5])) = 0 at G
    have z0 : (B [-7, -6, -5, 3, 5]) * (B [-7, 3, 4, 5, 6]) < 0 := h243
    have z1 : (B [-7, -6, 3, 5, 6]) * (B [-7, -5, 3, 4, 5]) < 0 := h250
    change (B [-7, -6, 3, 4, 5]) * (B [-7, -5, 3, 5, 6]) < 0
    linarith only [G, z0, z1]
  have h252 := rel_symm h6
  have h253 := rel_chain h252 h11
  have h254 := rel_symm h10
  have h255 := rel_chain h253 h254
  have h256 := rel_chain h255 h1
  have h257 := rel_symm h0
  have h258 := rel_chain h256 h257
  have h259 := rel_chain h258 h106
  have h260 := rel_chain h259 h25
  have h261 := rel_symm h28
  have h262 := rel_chain h260 h261
  have h263 := rel_symm h25
  have h264 := rel_chain h263 h35
  have h265 := rel_symm h38
  have h266 := rel_chain h264 h265
  have h267 := rel_chain h266 h34
  have h268 := rel_symm h32
  have h269 := rel_chain h267 h268
  have h270 := rel_chain h269 h46
  have h271 := rel_symm h45
  have h272 := rel_chain h270 h271
  have h273 : Rel false (B [-7, -6, -5, -3, 5]) (B [-6, -5, -3, 4, 7]) := by
    have G := gp [-6, -5, -3] (by decide) (-7) 4 5 7 (by decide)
    change (-(B [-7, -6, -5, -3, 4])) * (B [-6, -5, -3, 5, 7]) - (-(B [-7, -6, -5, -3, 5])) * (B [-6, -5, -3, 4, 7]) + (-(B [-7, -6, -5, -3, 7])) * (B [-6, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-6, -5, -3, 5, 7]) < 0 := h262
    have z1 : (B [-7, -6, -5, -3, 7]) * (B [-6, -5, -3, 4, 5]) < 0 := h272
    change (B [-7, -6, -5, -3, 5]) * (B [-6, -5, -3, 4, 7]) < 0
    linarith only [G, z0, z1]
  have h274 := rel_symm h34
  have h275 := rel_chain h30 h274
  have h276 := rel_chain h275 h38
  have h277 := rel_symm h35
  have h278 := rel_chain h276 h277
  have h279 := rel_chain h278 h25
  have h280 := rel_symm h27
  have h281 := rel_chain h279 h280
  have h282 := rel_symm h38
  have h283 := rel_chain h35 h282
  have h284 := rel_chain h283 h34
  have h285 := rel_symm h32
  have h286 := rel_chain h284 h285
  have h287 := rel_chain h286 h46
  have h288 := rel_symm h45
  have h289 := rel_chain h287 h288
  have h290 : Rel true (B [-6, -5, -4, -3, 4]) (B [-6, -5, -3, 5, 7]) := by
    have G := gp [-6, -5, -3] (by decide) (-4) 4 5 7 (by decide)
    change (-(B [-6, -5, -4, -3, 4])) * (B [-6, -5, -3, 5, 7]) - (-(B [-6, -5, -4, -3, 5])) * (B [-6, -5, -3, 4, 7]) + (-(B [-6, -5, -4, -3, 7])) * (B [-6, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-6, -5, -4, -3, 5]) * (B [-6, -5, -3, 4, 7]) > 0 := h281
    have z1 : (B [-6, -5, -4, -3, 7]) * (B [-6, -5, -3, 4, 5]) < 0 := h289
    change (B [-6, -5, -4, -3, 4]) * (B [-6, -5, -3, 5, 7]) > 0
    linarith only [G, z0, z1]
  have h291 := rel_symm h41
  have h292 := rel_chain h291 h31
  have h293 := rel_symm h34
  have h294 := rel_chain h292 h293
  have h295 := rel_chain h294 h38
  have h296 := rel_symm h36
  have h297 := rel_chain h295 h296
  have h298 := rel_chain h131 h2
  have h299 := rel_symm h0
  have h300 := rel_chain h298 h299
  have h301 := rel_chain h300 h106
  have h302 := rel_chain h301 h35
  have h303 := rel_symm h38
  have h304 := rel_chain h302 h303
  have h305 := rel_chain h304 h34
  have h306 := rel_symm h31
  have h307 := rel_chain h305 h306
  have h308 : Rel false (B [-7, -6, -4, -3, 3]) (B [-6, -4, 3, 5, 7]) := by
    have G := gp [-6, -4, 3] (by decide) (-7) (-3) 5 7 (by decide)
    change (B [-7, -6, -4, -3, 3]) * (B [-6, -4, 3, 5, 7]) - (-(B [-7, -6, -4, 3, 5])) * (-(B [-6, -4, -3, 3, 7])) + (-(B [-7, -6, -4, 3, 7])) * (-(B [-6, -4, -3, 3, 5])) = 0 at G
    have z0 : (B [-7, -6, -4, 3, 5]) * (B [-6, -4, -3, 3, 7]) < 0 := h297
    have z1 : (B [-7, -6, -4, 3, 7]) * (B [-6, -4, -3, 3, 5]) > 0 := h307
    change (B [-7, -6, -4, -3, 3]) * (B [-6, -4, 3, 5, 7]) < 0
    linarith only [G, z0, z1]
  have h309 := rel_symm h38
  have h310 := rel_chain h309 h34
  have h311 := rel_symm h31
  have h312 := rel_chain h310 h311
  have h313 := rel_chain h312 h41
  have h314 := rel_symm h44
  have h315 := rel_chain h313 h314
  have h316 := rel_chain h131 h2
  have h317 := rel_symm h0
  have h318 := rel_chain h316 h317
  have h319 := rel_chain h318 h106
  have h320 := rel_chain h319 h35
  have h321 := rel_symm h38
  have h322 := rel_chain h320 h321
  have h323 : Rel false (B [-7, -6, -4, 5, 7]) (B [-6, -4, -3, 3, 7]) := by
    have G := gp [-6, -4, 7] (by decide) (-7) (-3) 3 5 (by decide)
    change (B [-7, -6, -4, -3, 7]) * (B [-6, -4, 3, 5, 7]) - (B [-7, -6, -4, 3, 7]) * (B [-6, -4, -3, 5, 7]) + (B [-7, -6, -4, 5, 7]) * (B [-6, -4, -3, 3, 7]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 7]) * (B [-6, -4, 3, 5, 7]) > 0 := h315
    have z1 : (B [-7, -6, -4, 3, 7]) * (B [-6, -4, -3, 5, 7]) < 0 := h322
    change (B [-7, -6, -4, 5, 7]) * (B [-6, -4, -3, 3, 7]) < 0
    linarith only [G, z0, z1]
  have h324 := rel_symm h6
  have h325 := rel_chain h324 h11
  have h326 := rel_symm h10
  have h327 := rel_chain h325 h326
  have h328 := rel_chain h327 h1
  have h329 := rel_symm h0
  have h330 := rel_chain h328 h329
  have h331 := rel_chain h330 h106
  have h332 := rel_chain h331 h35
  have h333 := rel_symm h38
  have h334 := rel_chain h332 h333
  have h335 := rel_chain h334 h34
  have h336 := rel_symm h32
  have h337 := rel_chain h335 h336
  have h338 := rel_symm h46
  have h339 := rel_chain h338 h32
  have h340 := rel_symm h34
  have h341 := rel_chain h339 h340
  have h342 := rel_chain h341 h38
  have h343 := rel_symm h35
  have h344 := rel_chain h342 h343
  have h345 := rel_chain h344 h25
  have h346 := rel_symm h28
  have h347 := rel_chain h345 h346
  have h348 := rel_symm h290
  have h349 := rel_chain h347 h348
  have h350 : Rel false (B [-7, -6, -4, -3, 4]) (B [-6, -5, -3, 4, 5]) := by
    have G := gp [-6, -3, 4] (by decide) (-7) (-5) (-4) 5 (by decide)
    change (-(B [-7, -6, -5, -3, 4])) * (B [-6, -4, -3, 4, 5]) - (-(B [-7, -6, -4, -3, 4])) * (B [-6, -5, -3, 4, 5]) + (-(B [-7, -6, -3, 4, 5])) * (B [-6, -5, -4, -3, 4]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-6, -4, -3, 4, 5]) < 0 := h337
    have z1 : (B [-7, -6, -3, 4, 5]) * (B [-6, -5, -4, -3, 4]) < 0 := h349
    change (B [-7, -6, -4, -3, 4]) * (B [-6, -5, -3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h351 := rel_symm h6
  have h352 := rel_chain h351 h11
  have h353 := rel_symm h10
  have h354 := rel_chain h352 h353
  have h355 := rel_chain h354 h1
  have h356 := rel_symm h0
  have h357 := rel_chain h355 h356
  have h358 := rel_chain h357 h106
  have h359 := rel_chain h358 h35
  have h360 := rel_symm h38
  have h361 := rel_chain h359 h360
  have h362 := rel_chain h361 h34
  have h363 := rel_symm h32
  have h364 := rel_chain h362 h363
  have h365 := rel_chain h364 h46
  have h366 := rel_symm h48
  have h367 := rel_chain h365 h366
  have h368 := rel_symm h46
  have h369 := rel_chain h368 h32
  have h370 := rel_symm h34
  have h371 := rel_chain h369 h370
  have h372 := rel_chain h371 h38
  have h373 := rel_symm h35
  have h374 := rel_chain h372 h373
  have h375 := rel_symm h106
  have h376 := rel_chain h374 h375
  have h377 := rel_chain h376 h0
  have h378 := rel_symm h1
  have h379 := rel_chain h377 h378
  have h380 := rel_chain h379 h10
  have h381 := rel_symm h11
  have h382 := rel_chain h380 h381
  have h383 := rel_chain h382 h6
  have h384 := rel_symm h8
  have h385 := rel_chain h383 h384
  have h386 := rel_symm h55
  have h387 := rel_chain h385 h386
  have h388 : Rel false (B [-7, -6, -3, 4, 6]) (B [-6, -5, -3, 4, 5]) := by
    have G := gp [-6, -3, 4] (by decide) (-7) (-5) 5 6 (by decide)
    change (-(B [-7, -6, -5, -3, 4])) * (B [-6, -3, 4, 5, 6]) - (-(B [-7, -6, -3, 4, 5])) * (B [-6, -5, -3, 4, 6]) + (-(B [-7, -6, -3, 4, 6])) * (B [-6, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-6, -3, 4, 5, 6]) > 0 := h367
    have z1 : (B [-7, -6, -3, 4, 5]) * (B [-6, -5, -3, 4, 6]) < 0 := h387
    change (B [-7, -6, -3, 4, 6]) * (B [-6, -5, -3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h389 := rel_chain h273 h27
  have h390 := rel_symm h25
  have h391 := rel_chain h389 h390
  have h392 := rel_chain h391 h35
  have h393 := rel_symm h38
  have h394 := rel_chain h392 h393
  have h395 := rel_symm h34
  have h396 := rel_chain h395 h38
  have h397 := rel_symm h35
  have h398 := rel_chain h396 h397
  have h399 := rel_chain h398 h25
  have h400 := rel_symm h28
  have h401 := rel_chain h399 h400
  have h402 : Rel false (B [-7, -6, -3, 5, 7]) (B [-6, -5, -4, -3, 5]) := by
    have G := gp [-6, -3, 5] (by decide) (-7) (-5) (-4) 7 (by decide)
    change (-(B [-7, -6, -5, -3, 5])) * (B [-6, -4, -3, 5, 7]) - (-(B [-7, -6, -4, -3, 5])) * (B [-6, -5, -3, 5, 7]) + (-(B [-7, -6, -3, 5, 7])) * (B [-6, -5, -4, -3, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 5]) * (B [-6, -4, -3, 5, 7]) > 0 := h394
    have z1 : (B [-7, -6, -4, -3, 5]) * (B [-6, -5, -3, 5, 7]) < 0 := h401
    change (B [-7, -6, -3, 5, 7]) * (B [-6, -5, -4, -3, 5]) < 0
    linarith only [G, z0, z1]
  have h403 := rel_symm h41
  have h404 := rel_chain h403 h31
  have h405 := rel_symm h32
  have h406 := rel_chain h404 h405
  have h407 := rel_chain h406 h46
  have h408 := rel_symm h47
  have h409 := rel_chain h407 h408
  have h410 := rel_chain h251 h20
  have h411 := rel_symm h23
  have h412 := rel_chain h410 h411
  have h413 := rel_chain h412 h18
  have h414 := rel_symm h15
  have h415 := rel_chain h413 h414
  have h416 := rel_chain h415 h13
  have h417 := rel_symm h10
  have h418 := rel_chain h416 h417
  have h419 := rel_chain h418 h1
  have h420 := rel_symm h0
  have h421 := rel_chain h419 h420
  have h422 := rel_chain h421 h106
  have h423 := rel_chain h422 h35
  have h424 := rel_symm h38
  have h425 := rel_chain h423 h424
  have h426 := rel_chain h425 h34
  have h427 := rel_symm h31
  have h428 := rel_chain h426 h427
  have h429 : Rel false (B [-7, -6, -3, 3, 5]) (B [-6, -4, 3, 4, 5]) := by
    have G := gp [-6, 3, 5] (by decide) (-7) (-4) (-3) 4 (by decide)
    change (-(B [-7, -6, -4, 3, 5])) * (-(B [-6, -3, 3, 4, 5])) - (-(B [-7, -6, -3, 3, 5])) * (-(B [-6, -4, 3, 4, 5])) + (B [-7, -6, 3, 4, 5]) * (B [-6, -4, -3, 3, 5]) = 0 at G
    have z0 : (B [-7, -6, -4, 3, 5]) * (B [-6, -3, 3, 4, 5]) < 0 := h409
    have z1 : (B [-7, -6, 3, 4, 5]) * (B [-6, -4, -3, 3, 5]) < 0 := h428
    change (B [-7, -6, -3, 3, 5]) * (B [-6, -4, 3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h430 := rel_symm h46
  have h431 := rel_chain h430 h32
  have h432 := rel_symm h31
  have h433 := rel_chain h431 h432
  have h434 := rel_chain h433 h41
  have h435 := rel_symm h42
  have h436 := rel_chain h434 h435
  have h437 := rel_chain h251 h20
  have h438 := rel_symm h23
  have h439 := rel_chain h437 h438
  have h440 := rel_chain h439 h18
  have h441 := rel_symm h15
  have h442 := rel_chain h440 h441
  have h443 := rel_chain h442 h13
  have h444 := rel_symm h10
  have h445 := rel_chain h443 h444
  have h446 := rel_chain h445 h1
  have h447 := rel_symm h0
  have h448 := rel_chain h446 h447
  have h449 := rel_chain h448 h106
  have h450 := rel_chain h449 h35
  have h451 := rel_symm h38
  have h452 := rel_chain h450 h451
  have h453 := rel_chain h452 h34
  have h454 := rel_symm h32
  have h455 := rel_chain h453 h454
  have h456 : Rel true (B [-7, -6, -4, 4, 5]) (B [-6, -3, 3, 4, 5]) := by
    have G := gp [-6, 4, 5] (by decide) (-7) (-4) (-3) 3 (by decide)
    change (-(B [-7, -6, -4, 4, 5])) * (B [-6, -3, 3, 4, 5]) - (-(B [-7, -6, -3, 4, 5])) * (B [-6, -4, 3, 4, 5]) + (-(B [-7, -6, 3, 4, 5])) * (B [-6, -4, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -3, 4, 5]) * (B [-6, -4, 3, 4, 5]) > 0 := h436
    have z1 : (B [-7, -6, 3, 4, 5]) * (B [-6, -4, -3, 4, 5]) < 0 := h455
    change (B [-7, -6, -4, 4, 5]) * (B [-6, -3, 3, 4, 5]) > 0
    linarith only [G, z0, z1]
  have h457 := rel_chain h388 h45
  have h458 := rel_symm h46
  have h459 := rel_chain h457 h458
  have h460 := rel_chain h459 h32
  have h461 := rel_symm h34
  have h462 := rel_chain h460 h461
  have h463 := rel_chain h462 h38
  have h464 := rel_symm h35
  have h465 := rel_chain h463 h464
  have h466 := rel_symm h106
  have h467 := rel_chain h465 h466
  have h468 := rel_chain h467 h0
  have h469 := rel_symm h1
  have h470 := rel_chain h468 h469
  have h471 := rel_chain h470 h10
  have h472 := rel_symm h13
  have h473 := rel_chain h471 h472
  have h474 := rel_symm h60
  have h475 := rel_chain h473 h474
  have h476 := rel_symm h15
  have h477 := rel_chain h476 h13
  have h478 := rel_symm h11
  have h479 := rel_chain h477 h478
  have h480 := rel_chain h479 h6
  have h481 := rel_symm h8
  have h482 := rel_chain h480 h481
  have h483 := rel_symm h55
  have h484 := rel_chain h482 h483
  have h485 : Rel true (B [-7, -6, -5, 4, 6]) (B [-6, -3, 3, 4, 6]) := by
    have G := gp [-6, 4, 6] (by decide) (-7) (-5) (-3) 3 (by decide)
    change (-(B [-7, -6, -5, 4, 6])) * (B [-6, -3, 3, 4, 6]) - (-(B [-7, -6, -3, 4, 6])) * (B [-6, -5, 3, 4, 6]) + (-(B [-7, -6, 3, 4, 6])) * (B [-6, -5, -3, 4, 6]) = 0 at G
    have z0 : (B [-7, -6, -3, 4, 6]) * (B [-6, -5, 3, 4, 6]) > 0 := h475
    have z1 : (B [-7, -6, 3, 4, 6]) * (B [-6, -5, -3, 4, 6]) < 0 := h484
    change (B [-7, -6, -5, 4, 6]) * (B [-6, -3, 3, 4, 6]) > 0
    linarith only [G, z0, z1]
  have h486 := rel_symm h15
  have h487 := rel_chain h16 h486
  have h488 := rel_chain h487 h13
  have h489 := rel_symm h10
  have h490 := rel_chain h488 h489
  have h491 := rel_chain h490 h1
  have h492 := rel_symm h3
  have h493 := rel_chain h491 h492
  have h494 := rel_symm h53
  have h495 := rel_chain h493 h494
  have h496 := rel_symm h23
  have h497 := rel_chain h21 h496
  have h498 := rel_chain h497 h18
  have h499 := rel_symm h15
  have h500 := rel_chain h498 h499
  have h501 := rel_chain h500 h13
  have h502 := rel_symm h10
  have h503 := rel_chain h501 h502
  have h504 := rel_chain h503 h1
  have h505 := rel_symm h3
  have h506 := rel_chain h504 h505
  have h507 := rel_symm h52
  have h508 := rel_chain h506 h507
  have h509 : Rel false (B [-7, -5, -4, 3, 6]) (B [-4, 3, 4, 5, 6]) := by
    have G := gp [-4, 3, 6] (by decide) (-7) (-5) 4 5 (by decide)
    change (B [-7, -5, -4, 3, 6]) * (B [-4, 3, 4, 5, 6]) - (B [-7, -4, 3, 4, 6]) * (B [-5, -4, 3, 5, 6]) + (B [-7, -4, 3, 5, 6]) * (B [-5, -4, 3, 4, 6]) = 0 at G
    have z0 : (B [-7, -4, 3, 4, 6]) * (B [-5, -4, 3, 5, 6]) < 0 := h495
    have z1 : (B [-7, -4, 3, 5, 6]) * (B [-5, -4, 3, 4, 6]) > 0 := h508
    change (B [-7, -5, -4, 3, 6]) * (B [-4, 3, 4, 5, 6]) < 0
    linarith only [G, z0, z1]
  have h510 := rel_symm h0
  have h511 := rel_chain h3 h510
  have h512 := rel_chain h511 h106
  have h513 := rel_chain h512 h35
  have h514 := rel_symm h38
  have h515 := rel_chain h513 h514
  have h516 := rel_chain h515 h34
  have h517 := rel_symm h31
  have h518 := rel_chain h516 h517
  have h519 := rel_chain h518 h41
  have h520 := rel_symm h44
  have h521 := rel_chain h519 h520
  have h522 := rel_chain h521 h80
  have h523 := rel_symm h92
  have h524 := rel_chain h522 h523
  have h525 := rel_symm h23
  have h526 := rel_chain h21 h525
  have h527 := rel_chain h526 h18
  have h528 := rel_symm h15
  have h529 := rel_chain h527 h528
  have h530 := rel_chain h529 h13
  have h531 := rel_symm h10
  have h532 := rel_chain h530 h531
  have h533 := rel_chain h532 h1
  have h534 := rel_symm h3
  have h535 := rel_chain h533 h534
  have h536 := rel_symm h54
  have h537 := rel_chain h535 h536
  have h538 : Rel false (B [-7, -4, 3, 6, 7]) (B [-5, -4, 3, 5, 6]) := by
    have G := gp [-4, 3, 6] (by decide) (-7) (-5) 5 7 (by decide)
    change (B [-7, -5, -4, 3, 6]) * (-(B [-4, 3, 5, 6, 7])) - (B [-7, -4, 3, 5, 6]) * (-(B [-5, -4, 3, 6, 7])) + (-(B [-7, -4, 3, 6, 7])) * (B [-5, -4, 3, 5, 6]) = 0 at G
    have z0 : (B [-7, -5, -4, 3, 6]) * (B [-4, 3, 5, 6, 7]) > 0 := h524
    have z1 : (B [-7, -4, 3, 5, 6]) * (B [-5, -4, 3, 6, 7]) < 0 := h537
    change (B [-7, -4, 3, 6, 7]) * (B [-5, -4, 3, 5, 6]) < 0
    linarith only [G, z0, z1]
  have h539 := rel_chain h50 h3
  have h540 := rel_symm h0
  have h541 := rel_chain h539 h540
  have h542 := rel_chain h541 h106
  have h543 := rel_chain h542 h35
  have h544 := rel_symm h38
  have h545 := rel_chain h543 h544
  have h546 := rel_chain h545 h34
  have h547 := rel_symm h31
  have h548 := rel_chain h546 h547
  have h549 := rel_chain h548 h41
  have h550 := rel_symm h44
  have h551 := rel_chain h549 h550
  have h552 := rel_chain h551 h80
  have h553 := rel_symm h92
  have h554 := rel_chain h552 h553
  have h555 := rel_symm h41
  have h556 := rel_chain h43 h555
  have h557 := rel_chain h556 h31
  have h558 := rel_symm h34
  have h559 := rel_chain h557 h558
  have h560 := rel_chain h559 h38
  have h561 := rel_symm h35
  have h562 := rel_chain h560 h561
  have h563 := rel_symm h106
  have h564 := rel_chain h562 h563
  have h565 := rel_chain h564 h0
  have h566 := rel_symm h3
  have h567 := rel_chain h565 h566
  have h568 := rel_symm h54
  have h569 := rel_chain h567 h568
  have h570 : Rel false (B [-6, -4, 3, 6, 7]) (B [-5, -4, 3, 5, 6]) := by
    have G := gp [-4, 3, 6] (by decide) (-6) (-5) 5 7 (by decide)
    change (B [-6, -5, -4, 3, 6]) * (-(B [-4, 3, 5, 6, 7])) - (B [-6, -4, 3, 5, 6]) * (-(B [-5, -4, 3, 6, 7])) + (-(B [-6, -4, 3, 6, 7])) * (B [-5, -4, 3, 5, 6]) = 0 at G
    have z0 : (B [-6, -5, -4, 3, 6]) * (B [-4, 3, 5, 6, 7]) > 0 := h554
    have z1 : (B [-6, -4, 3, 5, 6]) * (B [-5, -4, 3, 6, 7]) < 0 := h569
    change (B [-6, -4, 3, 6, 7]) * (B [-5, -4, 3, 5, 6]) < 0
    linarith only [G, z0, z1]
  have h571 := rel_chain h52 h3
  have h572 := rel_symm h0
  have h573 := rel_chain h571 h572
  have h574 := rel_chain h573 h106
  have h575 := rel_chain h574 h35
  have h576 := rel_symm h38
  have h577 := rel_chain h575 h576
  have h578 := rel_chain h577 h34
  have h579 := rel_symm h31
  have h580 := rel_chain h578 h579
  have h581 := rel_chain h580 h41
  have h582 := rel_symm h44
  have h583 := rel_chain h581 h582
  have h584 := rel_chain h583 h80
  have h585 := rel_symm h92
  have h586 := rel_chain h584 h585
  have h587 := rel_chain h54 h509
  have h588 : Rel false (B [-5, -4, 3, 5, 6]) (B [-4, 3, 4, 6, 7]) := by
    have G := gp [-4, 3, 6] (by decide) (-5) 4 5 7 (by decide)
    change (B [-5, -4, 3, 4, 6]) * (-(B [-4, 3, 5, 6, 7])) - (B [-5, -4, 3, 5, 6]) * (-(B [-4, 3, 4, 6, 7])) + (-(B [-5, -4, 3, 6, 7])) * (B [-4, 3, 4, 5, 6]) = 0 at G
    have z0 : (B [-5, -4, 3, 4, 6]) * (B [-4, 3, 5, 6, 7]) < 0 := h586
    have z1 : (B [-5, -4, 3, 6, 7]) * (B [-4, 3, 4, 5, 6]) < 0 := h587
    change (B [-5, -4, 3, 5, 6]) * (B [-4, 3, 4, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h589 := rel_symm h148
  have h590 := rel_chain h589 h323
  have h591 := rel_chain h590 h36
  have h592 := rel_symm h38
  have h593 := rel_chain h591 h592
  have h594 := rel_chain h593 h34
  have h595 := rel_symm h31
  have h596 := rel_chain h594 h595
  have h597 := rel_chain h596 h41
  have h598 := rel_symm h44
  have h599 := rel_chain h597 h598
  have h600 := rel_chain h599 h80
  have h601 := rel_symm h92
  have h602 := rel_chain h600 h601
  have h603 := rel_chain h538 h53
  have h604 := rel_chain h603 h3
  have h605 := rel_symm h0
  have h606 := rel_chain h604 h605
  have h607 := rel_chain h606 h106
  have h608 := rel_chain h607 h35
  have h609 := rel_symm h38
  have h610 := rel_chain h608 h609
  have h611 := rel_chain h610 h75
  have h612 := rel_symm h77
  have h613 := rel_chain h611 h612
  have h614 : Rel true (B [-7, -4, 3, 5, 7]) (B [-4, -3, 3, 6, 7]) := by
    have G := gp [-4, 3, 7] (by decide) (-7) (-3) 5 6 (by decide)
    change (-(B [-7, -4, -3, 3, 7])) * (B [-4, 3, 5, 6, 7]) - (B [-7, -4, 3, 5, 7]) * (-(B [-4, -3, 3, 6, 7])) + (B [-7, -4, 3, 6, 7]) * (-(B [-4, -3, 3, 5, 7])) = 0 at G
    have z0 : (B [-7, -4, -3, 3, 7]) * (B [-4, 3, 5, 6, 7]) > 0 := h602
    have z1 : (B [-7, -4, 3, 6, 7]) * (B [-4, -3, 3, 5, 7]) > 0 := h613
    change (B [-7, -4, 3, 5, 7]) * (B [-4, -3, 3, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h615 := rel_symm h46
  have h616 := rel_chain h615 h32
  have h617 := rel_symm h34
  have h618 := rel_chain h616 h617
  have h619 := rel_chain h618 h38
  have h620 := rel_symm h35
  have h621 := rel_chain h619 h620
  have h622 := rel_symm h106
  have h623 := rel_chain h621 h622
  have h624 := rel_chain h623 h0
  have h625 := rel_symm h1
  have h626 := rel_chain h624 h625
  have h627 := rel_chain h626 h10
  have h628 := rel_symm h11
  have h629 := rel_chain h627 h628
  have h630 := rel_chain h629 h6
  have h631 := rel_symm h8
  have h632 := rel_chain h630 h631
  have h633 := rel_symm h58
  have h634 := rel_chain h632 h633
  have h635 := rel_symm h6
  have h636 := rel_chain h7 h635
  have h637 := rel_chain h636 h11
  have h638 := rel_symm h10
  have h639 := rel_chain h637 h638
  have h640 := rel_chain h639 h1
  have h641 := rel_symm h0
  have h642 := rel_chain h640 h641
  have h643 := rel_chain h642 h106
  have h644 := rel_chain h643 h35
  have h645 := rel_symm h38
  have h646 := rel_chain h644 h645
  have h647 := rel_chain h646 h34
  have h648 := rel_symm h32
  have h649 := rel_chain h647 h648
  have h650 := rel_chain h649 h46
  have h651 := rel_symm h48
  have h652 := rel_chain h650 h651
  have h653 : Rel false (B [-7, -3, 4, 5, 6]) (B [-6, -5, -3, 4, 5]) := by
    have G := gp [-3, 4, 5] (by decide) (-7) (-6) (-5) 6 (by decide)
    change (B [-7, -6, -3, 4, 5]) * (-(B [-5, -3, 4, 5, 6])) - (B [-7, -5, -3, 4, 5]) * (-(B [-6, -3, 4, 5, 6])) + (-(B [-7, -3, 4, 5, 6])) * (B [-6, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -3, 4, 5]) * (B [-5, -3, 4, 5, 6]) > 0 := h634
    have z1 : (B [-7, -5, -3, 4, 5]) * (B [-6, -3, 4, 5, 6]) < 0 := h652
    change (B [-7, -3, 4, 5, 6]) * (B [-6, -5, -3, 4, 5]) < 0
    linarith only [G, z0, z1]
  have h654 := rel_chain h388 h45
  have h655 := rel_symm h46
  have h656 := rel_chain h654 h655
  have h657 := rel_chain h656 h32
  have h658 := rel_symm h34
  have h659 := rel_chain h657 h658
  have h660 := rel_chain h659 h38
  have h661 := rel_symm h35
  have h662 := rel_chain h660 h661
  have h663 := rel_symm h106
  have h664 := rel_chain h662 h663
  have h665 := rel_chain h664 h0
  have h666 := rel_symm h1
  have h667 := rel_chain h665 h666
  have h668 := rel_chain h667 h10
  have h669 := rel_symm h11
  have h670 := rel_chain h668 h669
  have h671 := rel_chain h670 h6
  have h672 := rel_symm h8
  have h673 := rel_chain h671 h672
  have h674 := rel_symm h57
  have h675 := rel_chain h673 h674
  have h676 := rel_symm h15
  have h677 := rel_chain h17 h676
  have h678 := rel_chain h677 h13
  have h679 := rel_symm h11
  have h680 := rel_chain h678 h679
  have h681 := rel_chain h680 h6
  have h682 := rel_symm h8
  have h683 := rel_chain h681 h682
  have h684 := rel_symm h55
  have h685 := rel_chain h683 h684
  have h686 : Rel false (B [-7, -5, -3, 4, 6]) (B [-6, -3, 3, 4, 6]) := by
    have G := gp [-3, 4, 6] (by decide) (-7) (-6) (-5) 3 (by decide)
    change (B [-7, -6, -3, 4, 6]) * (-(B [-5, -3, 3, 4, 6])) - (B [-7, -5, -3, 4, 6]) * (-(B [-6, -3, 3, 4, 6])) + (-(B [-7, -3, 3, 4, 6])) * (B [-6, -5, -3, 4, 6]) = 0 at G
    have z0 : (B [-7, -6, -3, 4, 6]) * (B [-5, -3, 3, 4, 6]) < 0 := h675
    have z1 : (B [-7, -3, 3, 4, 6]) * (B [-6, -5, -3, 4, 6]) < 0 := h685
    change (B [-7, -5, -3, 4, 6]) * (B [-6, -3, 3, 4, 6]) < 0
    linarith only [G, z0, z1]
  have h687 := rel_symm h15
  have h688 := rel_chain h17 h687
  have h689 := rel_chain h688 h13
  have h690 := rel_symm h11
  have h691 := rel_chain h689 h690
  have h692 := rel_chain h691 h6
  have h693 := rel_symm h8
  have h694 := rel_chain h692 h693
  have h695 := rel_symm h58
  have h696 := rel_chain h694 h695
  have h697 := rel_chain h653 h45
  have h698 := rel_symm h46
  have h699 := rel_chain h697 h698
  have h700 := rel_chain h699 h32
  have h701 := rel_symm h34
  have h702 := rel_chain h700 h701
  have h703 := rel_chain h702 h38
  have h704 := rel_symm h35
  have h705 := rel_chain h703 h704
  have h706 := rel_symm h106
  have h707 := rel_chain h705 h706
  have h708 := rel_chain h707 h0
  have h709 := rel_symm h1
  have h710 := rel_chain h708 h709
  have h711 := rel_chain h710 h10
  have h712 := rel_symm h11
  have h713 := rel_chain h711 h712
  have h714 := rel_chain h713 h6
  have h715 := rel_symm h8
  have h716 := rel_chain h714 h715
  have h717 := rel_symm h57
  have h718 := rel_chain h716 h717
  have h719 : Rel true (B [-7, -5, -3, 4, 6]) (B [-3, 3, 4, 5, 6]) := by
    have G := gp [-3, 4, 6] (by decide) (-7) (-5) 3 5 (by decide)
    change (B [-7, -5, -3, 4, 6]) * (-(B [-3, 3, 4, 5, 6])) - (-(B [-7, -3, 3, 4, 6])) * (B [-5, -3, 4, 5, 6]) + (B [-7, -3, 4, 5, 6]) * (-(B [-5, -3, 3, 4, 6])) = 0 at G
    have z0 : (B [-7, -3, 3, 4, 6]) * (B [-5, -3, 4, 5, 6]) > 0 := h696
    have z1 : (B [-7, -3, 4, 5, 6]) * (B [-5, -3, 3, 4, 6]) < 0 := h718
    change (B [-7, -5, -3, 4, 6]) * (B [-3, 3, 4, 5, 6]) > 0
    linarith only [G, z0, z1]
  have h720 := rel_symm h6
  have h721 := rel_chain h8 h720
  have h722 := rel_chain h721 h11
  have h723 := rel_symm h10
  have h724 := rel_chain h722 h723
  have h725 := rel_chain h724 h1
  have h726 := rel_symm h0
  have h727 := rel_chain h725 h726
  have h728 := rel_chain h727 h106
  have h729 := rel_chain h728 h35
  have h730 := rel_symm h38
  have h731 := rel_chain h729 h730
  have h732 := rel_chain h731 h34
  have h733 := rel_symm h32
  have h734 := rel_chain h732 h733
  have h735 := rel_chain h734 h46
  have h736 := rel_symm h49
  have h737 := rel_chain h735 h736
  have h738 := rel_chain h737 h93
  have h739 := rel_symm h105
  have h740 := rel_chain h738 h739
  have h741 := rel_chain h653 h45
  have h742 := rel_symm h46
  have h743 := rel_chain h741 h742
  have h744 := rel_chain h743 h32
  have h745 := rel_symm h34
  have h746 := rel_chain h744 h745
  have h747 := rel_chain h746 h38
  have h748 := rel_symm h35
  have h749 := rel_chain h747 h748
  have h750 := rel_symm h106
  have h751 := rel_chain h749 h750
  have h752 := rel_chain h751 h0
  have h753 := rel_symm h1
  have h754 := rel_chain h752 h753
  have h755 := rel_chain h754 h10
  have h756 := rel_symm h11
  have h757 := rel_chain h755 h756
  have h758 := rel_chain h757 h6
  have h759 := rel_symm h8
  have h760 := rel_chain h758 h759
  have h761 := rel_symm h59
  have h762 := rel_chain h760 h761
  have h763 : Rel false (B [-7, -3, 4, 6, 7]) (B [-5, -3, 4, 5, 6]) := by
    have G := gp [-3, 4, 6] (by decide) (-7) (-5) 5 7 (by decide)
    change (B [-7, -5, -3, 4, 6]) * (-(B [-3, 4, 5, 6, 7])) - (B [-7, -3, 4, 5, 6]) * (-(B [-5, -3, 4, 6, 7])) + (-(B [-7, -3, 4, 6, 7])) * (B [-5, -3, 4, 5, 6]) = 0 at G
    have z0 : (B [-7, -5, -3, 4, 6]) * (B [-3, 4, 5, 6, 7]) > 0 := h740
    have z1 : (B [-7, -3, 4, 5, 6]) * (B [-5, -3, 4, 6, 7]) < 0 := h762
    change (B [-7, -3, 4, 6, 7]) * (B [-5, -3, 4, 5, 6]) < 0
    linarith only [G, z0, z1]
  have h764 := rel_chain h55 h8
  have h765 := rel_symm h6
  have h766 := rel_chain h764 h765
  have h767 := rel_chain h766 h11
  have h768 := rel_symm h10
  have h769 := rel_chain h767 h768
  have h770 := rel_chain h769 h1
  have h771 := rel_symm h0
  have h772 := rel_chain h770 h771
  have h773 := rel_chain h772 h106
  have h774 := rel_chain h773 h35
  have h775 := rel_symm h38
  have h776 := rel_chain h774 h775
  have h777 := rel_chain h776 h34
  have h778 := rel_symm h32
  have h779 := rel_chain h777 h778
  have h780 := rel_chain h779 h46
  have h781 := rel_symm h49
  have h782 := rel_chain h780 h781
  have h783 := rel_chain h782 h93
  have h784 := rel_symm h105
  have h785 := rel_chain h783 h784
  have h786 := rel_symm h46
  have h787 := rel_chain h48 h786
  have h788 := rel_chain h787 h32
  have h789 := rel_symm h34
  have h790 := rel_chain h788 h789
  have h791 := rel_chain h790 h38
  have h792 := rel_symm h35
  have h793 := rel_chain h791 h792
  have h794 := rel_symm h106
  have h795 := rel_chain h793 h794
  have h796 := rel_chain h795 h0
  have h797 := rel_symm h1
  have h798 := rel_chain h796 h797
  have h799 := rel_chain h798 h10
  have h800 := rel_symm h11
  have h801 := rel_chain h799 h800
  have h802 := rel_chain h801 h6
  have h803 := rel_symm h8
  have h804 := rel_chain h802 h803
  have h805 := rel_symm h59
  have h806 := rel_chain h804 h805
  have h807 : Rel false (B [-6, -3, 4, 6, 7]) (B [-5, -3, 4, 5, 6]) := by
    have G := gp [-3, 4, 6] (by decide) (-6) (-5) 5 7 (by decide)
    change (B [-6, -5, -3, 4, 6]) * (-(B [-3, 4, 5, 6, 7])) - (B [-6, -3, 4, 5, 6]) * (-(B [-5, -3, 4, 6, 7])) + (-(B [-6, -3, 4, 6, 7])) * (B [-5, -3, 4, 5, 6]) = 0 at G
    have z0 : (B [-6, -5, -3, 4, 6]) * (B [-3, 4, 5, 6, 7]) > 0 := h785
    have z1 : (B [-6, -3, 4, 5, 6]) * (B [-5, -3, 4, 6, 7]) < 0 := h806
    change (B [-6, -3, 4, 6, 7]) * (B [-5, -3, 4, 5, 6]) < 0
    linarith only [G, z0, z1]
  have h808 := rel_chain h57 h8
  have h809 := rel_symm h6
  have h810 := rel_chain h808 h809
  have h811 := rel_chain h810 h11
  have h812 := rel_symm h10
  have h813 := rel_chain h811 h812
  have h814 := rel_chain h813 h1
  have h815 := rel_symm h0
  have h816 := rel_chain h814 h815
  have h817 := rel_chain h816 h106
  have h818 := rel_chain h817 h35
  have h819 := rel_symm h38
  have h820 := rel_chain h818 h819
  have h821 := rel_chain h820 h34
  have h822 := rel_symm h32
  have h823 := rel_chain h821 h822
  have h824 := rel_chain h823 h46
  have h825 := rel_symm h49
  have h826 := rel_chain h824 h825
  have h827 := rel_chain h826 h93
  have h828 := rel_symm h105
  have h829 := rel_chain h827 h828
  have h830 := rel_chain h59 h719
  have h831 : Rel true (B [-5, -3, 4, 5, 6]) (B [-3, 3, 4, 6, 7]) := by
    have G := gp [-3, 4, 6] (by decide) (-5) 3 5 7 (by decide)
    change (-(B [-5, -3, 3, 4, 6])) * (-(B [-3, 4, 5, 6, 7])) - (B [-5, -3, 4, 5, 6]) * (B [-3, 3, 4, 6, 7]) + (-(B [-5, -3, 4, 6, 7])) * (-(B [-3, 3, 4, 5, 6])) = 0 at G
    have z0 : (B [-5, -3, 3, 4, 6]) * (B [-3, 4, 5, 6, 7]) > 0 := h829
    have z1 : (B [-5, -3, 4, 6, 7]) * (B [-3, 3, 4, 5, 6]) > 0 := h830
    change (B [-5, -3, 4, 5, 6]) * (B [-3, 3, 4, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h832 := rel_symm h208
  have h833 := rel_chain h832 h402
  have h834 := rel_chain h833 h30
  have h835 := rel_symm h32
  have h836 := rel_chain h834 h835
  have h837 := rel_chain h836 h46
  have h838 := rel_symm h49
  have h839 := rel_chain h837 h838
  have h840 := rel_chain h839 h93
  have h841 := rel_symm h105
  have h842 := rel_chain h840 h841
  have h843 := rel_chain h763 h58
  have h844 := rel_chain h843 h8
  have h845 := rel_symm h6
  have h846 := rel_chain h844 h845
  have h847 := rel_chain h846 h11
  have h848 := rel_symm h10
  have h849 := rel_chain h847 h848
  have h850 := rel_chain h849 h1
  have h851 := rel_symm h0
  have h852 := rel_chain h850 h851
  have h853 := rel_chain h852 h106
  have h854 := rel_chain h853 h35
  have h855 := rel_symm h38
  have h856 := rel_chain h854 h855
  have h857 := rel_chain h856 h75
  have h858 := rel_symm h78
  have h859 := rel_chain h857 h858
  have h860 : Rel false (B [-7, -3, 4, 5, 7]) (B [-4, -3, 4, 6, 7]) := by
    have G := gp [-3, 4, 7] (by decide) (-7) (-4) 5 6 (by decide)
    change (B [-7, -4, -3, 4, 7]) * (B [-3, 4, 5, 6, 7]) - (B [-7, -3, 4, 5, 7]) * (B [-4, -3, 4, 6, 7]) + (B [-7, -3, 4, 6, 7]) * (B [-4, -3, 4, 5, 7]) = 0 at G
    have z0 : (B [-7, -4, -3, 4, 7]) * (B [-3, 4, 5, 6, 7]) < 0 := h842
    have z1 : (B [-7, -3, 4, 6, 7]) * (B [-4, -3, 4, 5, 7]) < 0 := h859
    change (B [-7, -3, 4, 5, 7]) * (B [-4, -3, 4, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h861 := rel_symm h35
  have h862 := rel_chain h39 h861
  have h863 := rel_symm h106
  have h864 := rel_chain h862 h863
  have h865 := rel_chain h864 h0
  have h866 := rel_symm h1
  have h867 := rel_chain h865 h866
  have h868 := rel_chain h867 h10
  have h869 := rel_symm h11
  have h870 := rel_chain h868 h869
  have h871 := rel_chain h870 h6
  have h872 := rel_symm h8
  have h873 := rel_chain h871 h872
  have h874 := rel_symm h58
  have h875 := rel_chain h873 h874
  have h876 := rel_chain h875 h831
  have h877 := rel_chain h807 h58
  have h878 := rel_chain h877 h8
  have h879 := rel_symm h6
  have h880 := rel_chain h878 h879
  have h881 := rel_chain h880 h11
  have h882 := rel_symm h10
  have h883 := rel_chain h881 h882
  have h884 := rel_chain h883 h1
  have h885 := rel_symm h0
  have h886 := rel_chain h884 h885
  have h887 := rel_chain h886 h106
  have h888 := rel_chain h887 h35
  have h889 := rel_symm h38
  have h890 := rel_chain h888 h889
  have h891 := rel_chain h890 h34
  have h892 := rel_symm h31
  have h893 := rel_chain h891 h892
  have h894 := rel_chain h893 h41
  have h895 := rel_symm h44
  have h896 := rel_chain h894 h895
  have h897 := rel_chain h896 h80
  have h898 := rel_chain h897 h614
  have h899 : Rel true (B [-6, -3, 3, 6, 7]) (B [-4, -3, 4, 6, 7]) := by
    have G := gp [-3, 6, 7] (by decide) (-6) (-4) 3 4 (by decide)
    change (B [-6, -4, -3, 6, 7]) * (B [-3, 3, 4, 6, 7]) - (-(B [-6, -3, 3, 6, 7])) * (-(B [-4, -3, 4, 6, 7])) + (-(B [-6, -3, 4, 6, 7])) * (-(B [-4, -3, 3, 6, 7])) = 0 at G
    have z0 : (B [-6, -4, -3, 6, 7]) * (B [-3, 3, 4, 6, 7]) > 0 := h876
    have z1 : (B [-6, -3, 4, 6, 7]) * (B [-4, -3, 3, 6, 7]) > 0 := h898
    change (B [-6, -3, 3, 6, 7]) * (B [-4, -3, 4, 6, 7]) > 0
    linarith only [G, z0, z1]
  have h900 := rel_chain h570 h53
  have h901 := rel_chain h900 h3
  have h902 := rel_symm h1
  have h903 := rel_chain h901 h902
  have h904 := rel_chain h903 h10
  have h905 := rel_symm h11
  have h906 := rel_chain h904 h905
  have h907 := rel_chain h906 h6
  have h908 := rel_symm h8
  have h909 := rel_chain h907 h908
  have h910 := rel_symm h58
  have h911 := rel_chain h909 h910
  have h912 := rel_chain h911 h831
  have h913 := rel_symm h860
  have h914 := rel_chain h899 h913
  have h915 := rel_symm h93
  have h916 := rel_chain h914 h915
  have h917 := rel_chain h916 h49
  have h918 := rel_symm h46
  have h919 := rel_chain h917 h918
  have h920 := rel_chain h919 h32
  have h921 := rel_symm h34
  have h922 := rel_chain h920 h921
  have h923 := rel_chain h922 h38
  have h924 := rel_symm h35
  have h925 := rel_chain h923 h924
  have h926 := rel_symm h106
  have h927 := rel_chain h925 h926
  have h928 := rel_chain h927 h0
  have h929 := rel_symm h3
  have h930 := rel_chain h928 h929
  have h931 := rel_symm h53
  have h932 := rel_chain h930 h931
  have h933 := rel_chain h932 h588
  have h934 : Rel false (B [-6, 3, 4, 6, 7]) (B [-4, -3, 3, 6, 7]) := by
    have G := gp [3, 6, 7] (by decide) (-6) (-4) (-3) 4 (by decide)
    change (B [-6, -4, 3, 6, 7]) * (-(B [-3, 3, 4, 6, 7])) - (B [-6, -3, 3, 6, 7]) * (-(B [-4, 3, 4, 6, 7])) + (-(B [-6, 3, 4, 6, 7])) * (B [-4, -3, 3, 6, 7]) = 0 at G
    have z0 : (B [-6, -4, 3, 6, 7]) * (B [-3, 3, 4, 6, 7]) > 0 := h912
    have z1 : (B [-6, -3, 3, 6, 7]) * (B [-4, 3, 4, 6, 7]) < 0 := h933
    change (B [-6, 3, 4, 6, 7]) * (B [-4, -3, 3, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h935 := rel_chain h763 h58
  have h936 := rel_chain h935 h8
  have h937 := rel_symm h6
  have h938 := rel_chain h936 h937
  have h939 := rel_chain h938 h11
  have h940 := rel_symm h10
  have h941 := rel_chain h939 h940
  have h942 := rel_chain h941 h1
  have h943 := rel_symm h0
  have h944 := rel_chain h942 h943
  have h945 := rel_chain h944 h106
  have h946 := rel_chain h945 h35
  have h947 := rel_symm h38
  have h948 := rel_chain h946 h947
  have h949 := rel_chain h948 h34
  have h950 := rel_symm h31
  have h951 := rel_chain h949 h950
  have h952 := rel_chain h951 h41
  have h953 := rel_symm h44
  have h954 := rel_chain h952 h953
  have h955 := rel_chain h954 h80
  have h956 := rel_chain h955 h614
  have h957 := rel_symm h934
  have h958 := rel_chain h956 h957
  have h959 := rel_symm h15
  have h960 := rel_chain h19 h959
  have h961 := rel_chain h960 h13
  have h962 := rel_symm h11
  have h963 := rel_chain h961 h962
  have h964 := rel_chain h963 h6
  have h965 := rel_symm h8
  have h966 := rel_chain h964 h965
  have h967 := rel_symm h58
  have h968 := rel_chain h966 h967
  have h969 := rel_symm h807
  have h970 := rel_chain h968 h969
  have h971 : Rel false (B [-7, -6, 4, 6, 7]) (B [-3, 3, 4, 6, 7]) := by
    have G := gp [4, 6, 7] (by decide) (-7) (-6) (-3) 3 (by decide)
    change (B [-7, -6, 4, 6, 7]) * (B [-3, 3, 4, 6, 7]) - (B [-7, -3, 4, 6, 7]) * (B [-6, 3, 4, 6, 7]) + (B [-7, 3, 4, 6, 7]) * (B [-6, -3, 4, 6, 7]) = 0 at G
    have z0 : (B [-7, -3, 4, 6, 7]) * (B [-6, 3, 4, 6, 7]) < 0 := h958
    have z1 : (B [-7, 3, 4, 6, 7]) * (B [-6, -3, 4, 6, 7]) > 0 := h970
    change (B [-7, -6, 4, 6, 7]) * (B [-3, 3, 4, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h972 := rel_chain h308 h44
  have h973 := rel_symm h41
  have h974 := rel_chain h972 h973
  have h975 := rel_chain h974 h31
  have h976 := rel_symm h32
  have h977 := rel_chain h975 h976
  have h978 := rel_chain h977 h46
  have h979 := rel_symm h47
  have h980 := rel_chain h978 h979
  have h981 := rel_symm h456
  have h982 := rel_chain h980 h981
  have h983 := rel_chain h350 h45
  have h984 := rel_symm h46
  have h985 := rel_chain h983 h984
  have h986 := rel_chain h985 h32
  have h987 := rel_symm h31
  have h988 := rel_chain h986 h987
  have h989 := rel_chain h988 h41
  have h990 : Rel false (B [-7, -6, -4, -3, 5]) (B [-7, -6, -4, 3, 4]) := by
    have G := gp [-7, -6, -4] (by decide) (-3) 3 4 5 (by decide)
    change (B [-7, -6, -4, -3, 3]) * (B [-7, -6, -4, 4, 5]) - (B [-7, -6, -4, -3, 4]) * (B [-7, -6, -4, 3, 5]) + (B [-7, -6, -4, -3, 5]) * (B [-7, -6, -4, 3, 4]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 3]) * (B [-7, -6, -4, 4, 5]) > 0 := h982
    have z1 : (B [-7, -6, -4, -3, 4]) * (B [-7, -6, -4, 3, 5]) < 0 := h989
    change (B [-7, -6, -4, -3, 5]) * (B [-7, -6, -4, 3, 4]) < 0
    linarith only [G, z0, z1]
  have h991 := rel_chain h308 h44
  have h992 := rel_symm h41
  have h993 := rel_chain h991 h992
  have h994 := rel_chain h993 h31
  have h995 := rel_symm h32
  have h996 := rel_chain h994 h995
  have h997 := rel_chain h996 h46
  have h998 := rel_chain h350 h45
  have h999 := rel_symm h46
  have h1000 := rel_chain h998 h999
  have h1001 := rel_chain h1000 h32
  have h1002 := rel_symm h31
  have h1003 := rel_chain h1001 h1002
  have h1004 := rel_chain h1003 h41
  have h1005 := rel_symm h42
  have h1006 := rel_chain h1004 h1005
  have h1007 := rel_symm h429
  have h1008 := rel_chain h1006 h1007
  have h1009 : Rel false (B [-7, -6, -4, -3, 5]) (B [-7, -6, -3, 3, 4]) := by
    have G := gp [-7, -6, -3] (by decide) (-4) 3 4 5 (by decide)
    change (-(B [-7, -6, -4, -3, 3])) * (B [-7, -6, -3, 4, 5]) - (-(B [-7, -6, -4, -3, 4])) * (B [-7, -6, -3, 3, 5]) + (-(B [-7, -6, -4, -3, 5])) * (B [-7, -6, -3, 3, 4]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 3]) * (B [-7, -6, -3, 4, 5]) > 0 := h997
    have z1 : (B [-7, -6, -4, -3, 4]) * (B [-7, -6, -3, 3, 5]) < 0 := h1008
    change (B [-7, -6, -4, -3, 5]) * (B [-7, -6, -3, 3, 4]) < 0
    linarith only [G, z0, z1]
  have h1010 := rel_chain h308 h44
  have h1011 := rel_symm h41
  have h1012 := rel_chain h1010 h1011
  have h1013 := rel_chain h1012 h31
  have h1014 := rel_symm h34
  have h1015 := rel_chain h1013 h1014
  have h1016 := rel_chain h1015 h38
  have h1017 := rel_symm h35
  have h1018 := rel_chain h1016 h1017
  have h1019 := rel_symm h106
  have h1020 := rel_chain h1018 h1019
  have h1021 := rel_chain h1020 h0
  have h1022 := rel_symm h1
  have h1023 := rel_chain h1021 h1022
  have h1024 := rel_chain h1023 h10
  have h1025 := rel_symm h11
  have h1026 := rel_chain h1024 h1025
  have h1027 := rel_chain h1026 h6
  have h1028 := rel_symm h7
  have h1029 := rel_chain h1027 h1028
  have h1030 := rel_symm h185
  have h1031 := rel_chain h1029 h1030
  have h1032 := rel_symm h38
  have h1033 := rel_chain h1032 h34
  have h1034 := rel_chain h1033 h1009
  have h1035 : Rel true (B [-7, -6, -4, -3, 4]) (B [-7, -6, -3, 3, 7]) := by
    have G := gp [-7, -6, -3] (by decide) (-4) 3 4 7 (by decide)
    change (-(B [-7, -6, -4, -3, 3])) * (B [-7, -6, -3, 4, 7]) - (-(B [-7, -6, -4, -3, 4])) * (B [-7, -6, -3, 3, 7]) + (-(B [-7, -6, -4, -3, 7])) * (B [-7, -6, -3, 3, 4]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 3]) * (B [-7, -6, -3, 4, 7]) > 0 := h1031
    have z1 : (B [-7, -6, -4, -3, 7]) * (B [-7, -6, -3, 3, 4]) > 0 := h1034
    change (B [-7, -6, -4, -3, 4]) * (B [-7, -6, -3, 3, 7]) > 0
    linarith only [G, z0, z1]
  have h1036 := rel_symm h990
  have h1037 := rel_symm h32
  have h1038 := rel_chain h1036 h1037
  have h1039 := rel_chain h1038 h46
  have h1040 := rel_symm h45
  have h1041 := rel_chain h1039 h1040
  have h1042 := rel_symm h350
  have h1043 := rel_chain h1041 h1042
  have h1044 := rel_chain h1043 h1035
  have h1045 := rel_chain h131 h2
  have h1046 := rel_symm h0
  have h1047 := rel_chain h1045 h1046
  have h1048 := rel_chain h1047 h106
  have h1049 := rel_chain h1048 h35
  have h1050 := rel_symm h38
  have h1051 := rel_chain h1049 h1050
  have h1052 := rel_chain h1051 h34
  have h1053 := rel_chain h1052 h1009
  have h1054 : Rel false (B [-7, -6, -4, -3, 3]) (B [-7, -6, 3, 4, 7]) := by
    have G := gp [-7, -6, 3] (by decide) (-4) (-3) 4 7 (by decide)
    change (B [-7, -6, -4, -3, 3]) * (B [-7, -6, 3, 4, 7]) - (-(B [-7, -6, -4, 3, 4])) * (-(B [-7, -6, -3, 3, 7])) + (-(B [-7, -6, -4, 3, 7])) * (-(B [-7, -6, -3, 3, 4])) = 0 at G
    have z0 : (B [-7, -6, -4, 3, 4]) * (B [-7, -6, -3, 3, 7]) < 0 := h1044
    have z1 : (B [-7, -6, -4, 3, 7]) * (B [-7, -6, -3, 3, 4]) > 0 := h1053
    change (B [-7, -6, -4, -3, 3]) * (B [-7, -6, 3, 4, 7]) < 0
    linarith only [G, z0, z1]
  have h1055 := rel_symm h8
  have h1056 := rel_symm h58
  have h1057 := rel_chain h1055 h1056
  have h1058 := rel_chain h1057 h831
  have h1059 := rel_symm h971
  have h1060 := rel_chain h1058 h1059
  have h1061 := rel_symm h686
  have h1062 := rel_chain h485 h1061
  have h1063 := rel_chain h1062 h8
  have h1064 := rel_symm h7
  have h1065 := rel_chain h1063 h1064
  have h1066 := rel_symm h185
  have h1067 := rel_chain h1065 h1066
  have h1068 : Rel true (B [-7, -6, -5, 4, 7]) (B [-7, -6, -3, 4, 6]) := by
    have G := gp [-7, -6, 4] (by decide) (-5) (-3) 6 7 (by decide)
    change (B [-7, -6, -5, -3, 4]) * (B [-7, -6, 4, 6, 7]) - (-(B [-7, -6, -5, 4, 6])) * (-(B [-7, -6, -3, 4, 7])) + (-(B [-7, -6, -5, 4, 7])) * (-(B [-7, -6, -3, 4, 6])) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-7, -6, 4, 6, 7]) < 0 := h1060
    have z1 : (B [-7, -6, -5, 4, 6]) * (B [-7, -6, -3, 4, 7]) > 0 := h1067
    change (B [-7, -6, -5, 4, 7]) * (B [-7, -6, -3, 4, 6]) > 0
    linarith only [G, z0, z1]
  have h1069 := rel_symm h11
  have h1070 := rel_chain h1069 h6
  have h1071 := rel_symm h8
  have h1072 := rel_chain h1070 h1071
  have h1073 := rel_symm h58
  have h1074 := rel_chain h1072 h1073
  have h1075 := rel_chain h1074 h831
  have h1076 := rel_symm h971
  have h1077 := rel_chain h1075 h1076
  have h1078 := rel_symm h686
  have h1079 := rel_chain h485 h1078
  have h1080 := rel_chain h1079 h8
  have h1081 := rel_symm h6
  have h1082 := rel_chain h1080 h1081
  have h1083 := rel_chain h1082 h11
  have h1084 := rel_symm h10
  have h1085 := rel_chain h1083 h1084
  have h1086 := rel_chain h1085 h1
  have h1087 := rel_symm h0
  have h1088 := rel_chain h1086 h1087
  have h1089 := rel_chain h1088 h106
  have h1090 := rel_chain h1089 h35
  have h1091 := rel_symm h38
  have h1092 := rel_chain h1090 h1091
  have h1093 := rel_chain h1092 h34
  have h1094 := rel_symm h31
  have h1095 := rel_chain h1093 h1094
  have h1096 := rel_chain h1095 h41
  have h1097 := rel_symm h44
  have h1098 := rel_chain h1096 h1097
  have h1099 := rel_symm h308
  have h1100 := rel_chain h1098 h1099
  have h1101 := rel_chain h1100 h1054
  have h1102 := rel_chain h1068 h388
  have h1103 := rel_chain h1102 h45
  have h1104 := rel_symm h46
  have h1105 := rel_chain h1103 h1104
  have h1106 := rel_chain h1105 h32
  have h1107 := rel_symm h34
  have h1108 := rel_chain h1106 h1107
  have h1109 := rel_chain h1108 h38
  have h1110 := rel_symm h35
  have h1111 := rel_chain h1109 h1110
  have h1112 := rel_symm h106
  have h1113 := rel_chain h1111 h1112
  have h1114 := rel_chain h1113 h0
  have h1115 := rel_symm h1
  have h1116 := rel_chain h1114 h1115
  have h1117 := rel_chain h1116 h10
  have h1118 := rel_symm h13
  have h1119 := rel_chain h1117 h1118
  have h1120 := rel_chain h1119 h15
  have h1121 : False := by
    have G := gp [-7, -6, 4] (by decide) (-5) 3 6 7 (by decide)
    change (B [-7, -6, -5, 3, 4]) * (B [-7, -6, 4, 6, 7]) - (-(B [-7, -6, -5, 4, 6])) * (-(B [-7, -6, 3, 4, 7])) + (-(B [-7, -6, -5, 4, 7])) * (-(B [-7, -6, 3, 4, 6])) = 0 at G
    have z0 : (B [-7, -6, -5, 3, 4]) * (B [-7, -6, 4, 6, 7]) > 0 := h1077
    have z1 : (B [-7, -6, -5, 4, 6]) * (B [-7, -6, 3, 4, 7]) < 0 := h1101
    have z2 : (B [-7, -6, -5, 4, 7]) * (B [-7, -6, 3, 4, 6]) > 0 := h1120
    linarith only [G, z0, z1, z2]
  exact h1121

private theorem certificate3Case1 (B : List ℤ → ℝ) (gp : ThreeTerm 3 B)
    (sides : FacetSides B retained3 vertices3) (bridge : Rel true (B [-7, -5, -4, -3, 3]) (B [-6, -5, -4, -3, 7])) : False := by
  have h0 : Rel true (B [-7, -5, -4, -3, 3]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h1 : Rel false (B [-7, -5, -4, 3, 4]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 4 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h2 : Rel false (B [-7, -5, -4, 3, 5]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h3 : Rel false (B [-7, -5, -4, 3, 6]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h4 : Rel false (B [-7, -5, -4, 3, 7]) (B [-7, -6, -5, -4, 3]) :=
    checked_facet sides [-7, -5, -4, 3] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h5 : Rel false (B [-7, -5, -4, -3, 4]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h6 : Rel true (B [-7, -5, -3, 3, 4]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 3 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h7 : Rel false (B [-7, -5, -3, 4, 5]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 5 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h8 : Rel false (B [-7, -5, -3, 4, 6]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h9 : Rel false (B [-7, -5, -3, 4, 7]) (B [-7, -6, -5, -3, 4]) :=
    checked_facet sides [-7, -5, -3, 4] 7 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h10 : Rel false (B [-7, -5, -4, 3, 4]) (B [-7, -6, -5, 3, 4]) :=
    checked_facet sides [-7, -5, 3, 4] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h11 : Rel false (B [-7, -5, -3, 3, 4]) (B [-7, -6, -5, 3, 4]) :=
    checked_facet sides [-7, -5, 3, 4] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h13 : Rel false (B [-7, -5, 3, 4, 6]) (B [-7, -6, -5, 3, 4]) :=
    checked_facet sides [-7, -5, 3, 4] 6 (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h15 : Rel true (B [-7, -5, 3, 4, 6]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] (-5) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h16 : Rel true (B [-7, -4, 3, 4, 6]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] (-4) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h17 : Rel true (B [-7, -3, 3, 4, 6]) (B [-7, -6, 3, 4, 6]) :=
    checked_facet sides [-7, 3, 4, 6] (-3) (-6) (by decide) (by decide) (by decide) (by decide +kernel)
  have h25 : Rel true (B [-6, -5, -4, -3, 7]) (B [-7, -6, -5, -3, 7]) :=
    checked_facet sides [-6, -5, -3, 7] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h27 : Rel false (B [-6, -5, -3, 4, 7]) (B [-7, -6, -5, -3, 7]) :=
    checked_facet sides [-6, -5, -3, 7] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h28 : Rel false (B [-6, -5, -3, 5, 7]) (B [-7, -6, -5, -3, 7]) :=
    checked_facet sides [-6, -5, -3, 7] 5 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h30 : Rel false (B [-6, -5, -4, -3, 5]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h31 : Rel false (B [-6, -4, -3, 3, 5]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h32 : Rel false (B [-6, -4, -3, 4, 5]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h34 : Rel true (B [-6, -4, -3, 5, 7]) (B [-7, -6, -4, -3, 5]) :=
    checked_facet sides [-6, -4, -3, 5] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h35 : Rel false (B [-6, -5, -4, -3, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h36 : Rel false (B [-6, -4, -3, 3, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h37 : Rel false (B [-6, -4, -3, 4, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h38 : Rel false (B [-6, -4, -3, 5, 7]) (B [-7, -6, -4, -3, 7]) :=
    checked_facet sides [-6, -4, -3, 7] 5 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h40 : Rel false (B [-6, -5, -4, 3, 5]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h41 : Rel true (B [-6, -4, -3, 3, 5]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] (-3) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h43 : Rel true (B [-6, -4, 3, 5, 6]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] 6 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h44 : Rel true (B [-6, -4, 3, 5, 7]) (B [-7, -6, -4, 3, 5]) :=
    checked_facet sides [-6, -4, 3, 5] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h45 : Rel false (B [-6, -5, -3, 4, 5]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] (-5) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h46 : Rel false (B [-6, -4, -3, 4, 5]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h48 : Rel true (B [-6, -3, 4, 5, 6]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] 6 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h49 : Rel true (B [-6, -3, 4, 5, 7]) (B [-7, -6, -3, 4, 5]) :=
    checked_facet sides [-6, -3, 4, 5] 7 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h50 : Rel true (B [-6, -5, -4, 3, 6]) (B [-7, -5, -4, 3, 6]) :=
    checked_facet sides [-5, -4, 3, 6] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h51 : Rel true (B [-5, -4, -3, 3, 6]) (B [-7, -5, -4, 3, 6]) :=
    checked_facet sides [-5, -4, 3, 6] (-3) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h52 : Rel false (B [-5, -4, 3, 4, 6]) (B [-7, -5, -4, 3, 6]) :=
    checked_facet sides [-5, -4, 3, 6] 4 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h55 : Rel true (B [-6, -5, -3, 4, 6]) (B [-7, -5, -3, 4, 6]) :=
    checked_facet sides [-5, -3, 4, 6] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h56 : Rel false (B [-5, -4, -3, 4, 6]) (B [-7, -5, -3, 4, 6]) :=
    checked_facet sides [-5, -3, 4, 6] (-4) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h57 : Rel true (B [-5, -3, 3, 4, 6]) (B [-7, -5, -3, 4, 6]) :=
    checked_facet sides [-5, -3, 4, 6] 3 (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h80 : Rel true (B [-6, -4, 3, 5, 7]) (B [-7, -4, 3, 5, 7]) :=
    checked_facet sides [-4, 3, 5, 7] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h93 : Rel true (B [-6, -3, 4, 5, 7]) (B [-7, -3, 4, 5, 7]) :=
    checked_facet sides [-3, 4, 5, 7] (-6) (-7) (by decide) (by decide) (by decide) (by decide +kernel)
  have h106 := bridge
  have h107 := rel_symm h0
  have h108 := rel_chain h107 h106
  have h109 := rel_chain h108 h35
  have h110 := rel_symm h38
  have h111 := rel_chain h109 h110
  have h112 := rel_chain h111 h34
  have h113 := rel_symm h31
  have h114 := rel_chain h112 h113
  have h115 := rel_chain h114 h41
  have h116 := rel_symm h44
  have h117 := rel_chain h115 h116
  have h118 := rel_chain h117 h80
  have h119 := rel_symm h41
  have h120 := rel_chain h119 h31
  have h121 := rel_symm h34
  have h122 := rel_chain h120 h121
  have h123 := rel_chain h122 h38
  have h124 := rel_symm h35
  have h125 := rel_chain h123 h124
  have h126 := rel_symm h106
  have h127 := rel_chain h125 h126
  have h128 := rel_chain h127 h0
  have h129 := rel_symm h4
  have h130 := rel_chain h128 h129
  have h131 : Rel true (B [-7, -6, -4, 3, 7]) (B [-7, -5, -4, 3, 5]) := by
    have G := gp [-7, -4, 3] (by decide) (-6) (-5) 5 7 (by decide)
    change (B [-7, -6, -5, -4, 3]) * (B [-7, -4, 3, 5, 7]) - (B [-7, -6, -4, 3, 5]) * (B [-7, -5, -4, 3, 7]) + (B [-7, -6, -4, 3, 7]) * (B [-7, -5, -4, 3, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -4, 3]) * (B [-7, -4, 3, 5, 7]) < 0 := h118
    have z1 : (B [-7, -6, -4, 3, 5]) * (B [-7, -5, -4, 3, 7]) > 0 := h130
    change (B [-7, -6, -4, 3, 7]) * (B [-7, -5, -4, 3, 5]) > 0
    linarith only [G, z0, z1]
  have h208 := rel_symm h6
  have h209 := rel_chain h208 h11
  have h210 := rel_symm h10
  have h211 := rel_chain h209 h210
  have h212 := rel_chain h211 h1
  have h213 := rel_symm h0
  have h214 := rel_chain h212 h213
  have h215 := rel_chain h214 h106
  have h216 := rel_chain h215 h35
  have h217 := rel_symm h38
  have h218 := rel_chain h216 h217
  have h219 := rel_chain h218 h34
  have h220 := rel_symm h32
  have h221 := rel_chain h219 h220
  have h222 := rel_chain h221 h46
  have h223 := rel_symm h49
  have h224 := rel_chain h222 h223
  have h225 := rel_chain h224 h93
  have h226 := rel_symm h46
  have h227 := rel_chain h226 h32
  have h228 := rel_symm h34
  have h229 := rel_chain h227 h228
  have h230 := rel_chain h229 h38
  have h231 := rel_symm h35
  have h232 := rel_chain h230 h231
  have h233 := rel_symm h106
  have h234 := rel_chain h232 h233
  have h235 := rel_chain h234 h0
  have h236 := rel_symm h1
  have h237 := rel_chain h235 h236
  have h238 := rel_chain h237 h10
  have h239 := rel_symm h11
  have h240 := rel_chain h238 h239
  have h241 := rel_chain h240 h6
  have h242 := rel_symm h9
  have h243 := rel_chain h241 h242
  have h244 : Rel true (B [-7, -6, -3, 4, 7]) (B [-7, -5, -3, 4, 5]) := by
    have G := gp [-7, -3, 4] (by decide) (-6) (-5) 5 7 (by decide)
    change (B [-7, -6, -5, -3, 4]) * (B [-7, -3, 4, 5, 7]) - (B [-7, -6, -3, 4, 5]) * (B [-7, -5, -3, 4, 7]) + (B [-7, -6, -3, 4, 7]) * (B [-7, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-7, -3, 4, 5, 7]) < 0 := h225
    have z1 : (B [-7, -6, -3, 4, 5]) * (B [-7, -5, -3, 4, 7]) > 0 := h243
    change (B [-7, -6, -3, 4, 7]) * (B [-7, -5, -3, 4, 5]) > 0
    linarith only [G, z0, z1]
  have h487 := rel_symm h34
  have h488 := rel_chain h30 h487
  have h489 := rel_chain h488 h38
  have h490 := rel_symm h35
  have h491 := rel_chain h489 h490
  have h492 := rel_chain h491 h25
  have h493 := rel_symm h27
  have h494 := rel_chain h492 h493
  have h495 := rel_symm h38
  have h496 := rel_chain h35 h495
  have h497 := rel_chain h496 h34
  have h498 := rel_symm h32
  have h499 := rel_chain h497 h498
  have h500 := rel_chain h499 h46
  have h501 := rel_symm h45
  have h502 := rel_chain h500 h501
  have h503 : Rel true (B [-6, -5, -4, -3, 4]) (B [-6, -5, -3, 5, 7]) := by
    have G := gp [-6, -5, -3] (by decide) (-4) 4 5 7 (by decide)
    change (-(B [-6, -5, -4, -3, 4])) * (B [-6, -5, -3, 5, 7]) - (-(B [-6, -5, -4, -3, 5])) * (B [-6, -5, -3, 4, 7]) + (-(B [-6, -5, -4, -3, 7])) * (B [-6, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-6, -5, -4, -3, 5]) * (B [-6, -5, -3, 4, 7]) > 0 := h494
    have z1 : (B [-6, -5, -4, -3, 7]) * (B [-6, -5, -3, 4, 5]) < 0 := h502
    change (B [-6, -5, -4, -3, 4]) * (B [-6, -5, -3, 5, 7]) > 0
    linarith only [G, z0, z1]
  have h570 := rel_symm h0
  have h571 := rel_chain h570 h106
  have h572 := rel_chain h571 h35
  have h573 := rel_symm h38
  have h574 := rel_chain h572 h573
  have h575 := rel_chain h574 h34
  have h576 := rel_symm h31
  have h577 := rel_chain h575 h576
  have h578 := rel_chain h577 h41
  have h579 := rel_symm h43
  have h580 := rel_chain h578 h579
  have h581 := rel_symm h41
  have h582 := rel_chain h581 h31
  have h583 := rel_symm h34
  have h584 := rel_chain h582 h583
  have h585 := rel_chain h584 h38
  have h586 := rel_symm h35
  have h587 := rel_chain h585 h586
  have h588 := rel_symm h106
  have h589 := rel_chain h587 h588
  have h590 := rel_chain h589 h0
  have h591 := rel_symm h3
  have h592 := rel_chain h590 h591
  have h593 := rel_symm h50
  have h594 := rel_chain h592 h593
  have h595 : Rel true (B [-7, -6, -4, 3, 6]) (B [-6, -5, -4, 3, 5]) := by
    have G := gp [-6, -4, 3] (by decide) (-7) (-5) 5 6 (by decide)
    change (-(B [-7, -6, -5, -4, 3])) * (B [-6, -4, 3, 5, 6]) - (-(B [-7, -6, -4, 3, 5])) * (B [-6, -5, -4, 3, 6]) + (-(B [-7, -6, -4, 3, 6])) * (B [-6, -5, -4, 3, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -4, 3]) * (B [-6, -4, 3, 5, 6]) < 0 := h580
    have z1 : (B [-7, -6, -4, 3, 5]) * (B [-6, -5, -4, 3, 6]) > 0 := h594
    change (B [-7, -6, -4, 3, 6]) * (B [-6, -5, -4, 3, 5]) > 0
    linarith only [G, z0, z1]
  have h596 := rel_symm h0
  have h597 := rel_chain h596 h106
  have h598 := rel_chain h597 h35
  have h599 := rel_symm h38
  have h600 := rel_chain h598 h599
  have h601 := rel_chain h600 h34
  have h602 := rel_symm h31
  have h603 := rel_chain h601 h602
  have h604 := rel_chain h603 h41
  have h605 := rel_symm h44
  have h606 := rel_chain h604 h605
  have h607 := rel_chain h131 h2
  have h608 := rel_symm h0
  have h609 := rel_chain h607 h608
  have h610 := rel_chain h609 h106
  have h611 := rel_chain h610 h35
  have h612 := rel_symm h38
  have h613 := rel_chain h611 h612
  have h614 := rel_chain h613 h34
  have h615 := rel_symm h31
  have h616 := rel_chain h614 h615
  have h617 := rel_chain h616 h41
  have h618 := rel_symm h40
  have h619 := rel_chain h617 h618
  have h620 : Rel false (B [-7, -6, -4, 3, 5]) (B [-6, -5, -4, 3, 7]) := by
    have G := gp [-6, -4, 3] (by decide) (-7) (-5) 5 7 (by decide)
    change (-(B [-7, -6, -5, -4, 3])) * (B [-6, -4, 3, 5, 7]) - (-(B [-7, -6, -4, 3, 5])) * (B [-6, -5, -4, 3, 7]) + (-(B [-7, -6, -4, 3, 7])) * (B [-6, -5, -4, 3, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -4, 3]) * (B [-6, -4, 3, 5, 7]) < 0 := h606
    have z1 : (B [-7, -6, -4, 3, 7]) * (B [-6, -5, -4, 3, 5]) < 0 := h619
    change (B [-7, -6, -4, 3, 5]) * (B [-6, -5, -4, 3, 7]) < 0
    linarith only [G, z0, z1]
  have h621 := rel_symm h41
  have h622 := rel_chain h621 h31
  have h623 := rel_symm h34
  have h624 := rel_chain h622 h623
  have h625 := rel_chain h624 h38
  have h626 := rel_symm h36
  have h627 := rel_chain h625 h626
  have h628 := rel_chain h131 h2
  have h629 := rel_symm h0
  have h630 := rel_chain h628 h629
  have h631 := rel_chain h630 h106
  have h632 := rel_chain h631 h35
  have h633 := rel_symm h38
  have h634 := rel_chain h632 h633
  have h635 := rel_chain h634 h34
  have h636 := rel_symm h31
  have h637 := rel_chain h635 h636
  have h638 : Rel false (B [-7, -6, -4, -3, 3]) (B [-6, -4, 3, 5, 7]) := by
    have G := gp [-6, -4, 3] (by decide) (-7) (-3) 5 7 (by decide)
    change (B [-7, -6, -4, -3, 3]) * (B [-6, -4, 3, 5, 7]) - (-(B [-7, -6, -4, 3, 5])) * (-(B [-6, -4, -3, 3, 7])) + (-(B [-7, -6, -4, 3, 7])) * (-(B [-6, -4, -3, 3, 5])) = 0 at G
    have z0 : (B [-7, -6, -4, 3, 5]) * (B [-6, -4, -3, 3, 7]) < 0 := h627
    have z1 : (B [-7, -6, -4, 3, 7]) * (B [-6, -4, -3, 3, 5]) > 0 := h637
    change (B [-7, -6, -4, -3, 3]) * (B [-6, -4, 3, 5, 7]) < 0
    linarith only [G, z0, z1]
  have h639 := rel_chain h595 h40
  have h640 := rel_symm h44
  have h641 := rel_chain h639 h640
  have h642 := rel_chain h131 h2
  have h643 := rel_symm h0
  have h644 := rel_chain h642 h643
  have h645 := rel_chain h644 h106
  have h646 := rel_chain h645 h35
  have h647 := rel_symm h38
  have h648 := rel_chain h646 h647
  have h649 := rel_chain h648 h34
  have h650 := rel_symm h31
  have h651 := rel_chain h649 h650
  have h652 := rel_chain h651 h41
  have h653 := rel_symm h43
  have h654 := rel_chain h652 h653
  have h655 : Rel false (B [-7, -6, -4, 3, 5]) (B [-6, -4, 3, 6, 7]) := by
    have G := gp [-6, -4, 3] (by decide) (-7) 5 6 7 (by decide)
    change (-(B [-7, -6, -4, 3, 5])) * (B [-6, -4, 3, 6, 7]) - (-(B [-7, -6, -4, 3, 6])) * (B [-6, -4, 3, 5, 7]) + (-(B [-7, -6, -4, 3, 7])) * (B [-6, -4, 3, 5, 6]) = 0 at G
    have z0 : (B [-7, -6, -4, 3, 6]) * (B [-6, -4, 3, 5, 7]) < 0 := h641
    have z1 : (B [-7, -6, -4, 3, 7]) * (B [-6, -4, 3, 5, 6]) > 0 := h654
    change (B [-7, -6, -4, 3, 5]) * (B [-6, -4, 3, 6, 7]) < 0
    linarith only [G, z0, z1]
  have h656 := rel_symm h41
  have h657 := rel_chain h40 h656
  have h658 := rel_chain h657 h31
  have h659 := rel_symm h34
  have h660 := rel_chain h658 h659
  have h661 := rel_chain h660 h38
  have h662 := rel_symm h36
  have h663 := rel_chain h661 h662
  have h664 := rel_symm h620
  have h665 := rel_symm h41
  have h666 := rel_chain h664 h665
  have h667 : Rel true (B [-6, -5, -4, -3, 3]) (B [-6, -4, 3, 5, 7]) := by
    have G := gp [-6, -4, 3] (by decide) (-5) (-3) 5 7 (by decide)
    change (-(B [-6, -5, -4, -3, 3])) * (B [-6, -4, 3, 5, 7]) - (B [-6, -5, -4, 3, 5]) * (-(B [-6, -4, -3, 3, 7])) + (B [-6, -5, -4, 3, 7]) * (-(B [-6, -4, -3, 3, 5])) = 0 at G
    have z0 : (B [-6, -5, -4, 3, 5]) * (B [-6, -4, -3, 3, 7]) > 0 := h663
    have z1 : (B [-6, -5, -4, 3, 7]) * (B [-6, -4, -3, 3, 5]) < 0 := h666
    change (B [-6, -5, -4, -3, 3]) * (B [-6, -4, 3, 5, 7]) > 0
    linarith only [G, z0, z1]
  have h668 := rel_chain h41 h655
  have h669 := rel_symm h38
  have h670 := rel_chain h36 h669
  have h671 := rel_chain h670 h34
  have h672 := rel_symm h31
  have h673 := rel_chain h671 h672
  have h674 := rel_chain h673 h41
  have h675 := rel_symm h43
  have h676 := rel_chain h674 h675
  have h677 : Rel false (B [-6, -4, -3, 3, 6]) (B [-6, -4, 3, 5, 7]) := by
    have G := gp [-6, -4, 3] (by decide) (-3) 5 6 7 (by decide)
    change (-(B [-6, -4, -3, 3, 5])) * (B [-6, -4, 3, 6, 7]) - (-(B [-6, -4, -3, 3, 6])) * (B [-6, -4, 3, 5, 7]) + (-(B [-6, -4, -3, 3, 7])) * (B [-6, -4, 3, 5, 6]) = 0 at G
    have z0 : (B [-6, -4, -3, 3, 5]) * (B [-6, -4, 3, 6, 7]) < 0 := h668
    have z1 : (B [-6, -4, -3, 3, 7]) * (B [-6, -4, 3, 5, 6]) < 0 := h676
    change (B [-6, -4, -3, 3, 6]) * (B [-6, -4, 3, 5, 7]) < 0
    linarith only [G, z0, z1]
  have h744 := rel_symm h6
  have h745 := rel_chain h744 h11
  have h746 := rel_symm h10
  have h747 := rel_chain h745 h746
  have h748 := rel_chain h747 h1
  have h749 := rel_symm h0
  have h750 := rel_chain h748 h749
  have h751 := rel_chain h750 h106
  have h752 := rel_chain h751 h35
  have h753 := rel_symm h37
  have h754 := rel_chain h752 h753
  have h755 := rel_chain h244 h7
  have h756 := rel_symm h6
  have h757 := rel_chain h755 h756
  have h758 := rel_chain h757 h11
  have h759 := rel_symm h10
  have h760 := rel_chain h758 h759
  have h761 := rel_chain h760 h1
  have h762 := rel_symm h0
  have h763 := rel_chain h761 h762
  have h764 := rel_chain h763 h106
  have h765 := rel_chain h764 h25
  have h766 := rel_symm h28
  have h767 := rel_chain h765 h766
  have h768 := rel_symm h503
  have h769 := rel_chain h767 h768
  have h770 : Rel false (B [-7, -6, -4, -3, 4]) (B [-6, -5, -3, 4, 7]) := by
    have G := gp [-6, -3, 4] (by decide) (-7) (-5) (-4) 7 (by decide)
    change (-(B [-7, -6, -5, -3, 4])) * (B [-6, -4, -3, 4, 7]) - (-(B [-7, -6, -4, -3, 4])) * (B [-6, -5, -3, 4, 7]) + (-(B [-7, -6, -3, 4, 7])) * (B [-6, -5, -4, -3, 4]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-6, -4, -3, 4, 7]) < 0 := h754
    have z1 : (B [-7, -6, -3, 4, 7]) * (B [-6, -5, -4, -3, 4]) < 0 := h769
    change (B [-7, -6, -4, -3, 4]) * (B [-6, -5, -3, 4, 7]) < 0
    linarith only [G, z0, z1]
  have h771 := rel_symm h6
  have h772 := rel_chain h771 h11
  have h773 := rel_symm h10
  have h774 := rel_chain h772 h773
  have h775 := rel_chain h774 h1
  have h776 := rel_symm h0
  have h777 := rel_chain h775 h776
  have h778 := rel_chain h777 h106
  have h779 := rel_chain h778 h35
  have h780 := rel_symm h38
  have h781 := rel_chain h779 h780
  have h782 := rel_chain h781 h34
  have h783 := rel_symm h32
  have h784 := rel_chain h782 h783
  have h785 := rel_chain h784 h46
  have h786 := rel_symm h48
  have h787 := rel_chain h785 h786
  have h788 := rel_symm h46
  have h789 := rel_chain h788 h32
  have h790 := rel_symm h34
  have h791 := rel_chain h789 h790
  have h792 := rel_chain h791 h38
  have h793 := rel_symm h35
  have h794 := rel_chain h792 h793
  have h795 := rel_symm h106
  have h796 := rel_chain h794 h795
  have h797 := rel_chain h796 h0
  have h798 := rel_symm h1
  have h799 := rel_chain h797 h798
  have h800 := rel_chain h799 h10
  have h801 := rel_symm h11
  have h802 := rel_chain h800 h801
  have h803 := rel_chain h802 h6
  have h804 := rel_symm h8
  have h805 := rel_chain h803 h804
  have h806 := rel_symm h55
  have h807 := rel_chain h805 h806
  have h808 : Rel true (B [-7, -6, -3, 4, 6]) (B [-6, -5, -3, 4, 5]) := by
    have G := gp [-6, -3, 4] (by decide) (-7) (-5) 5 6 (by decide)
    change (-(B [-7, -6, -5, -3, 4])) * (B [-6, -3, 4, 5, 6]) - (-(B [-7, -6, -3, 4, 5])) * (B [-6, -5, -3, 4, 6]) + (-(B [-7, -6, -3, 4, 6])) * (B [-6, -5, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -5, -3, 4]) * (B [-6, -3, 4, 5, 6]) < 0 := h787
    have z1 : (B [-7, -6, -3, 4, 5]) * (B [-6, -5, -3, 4, 6]) > 0 := h807
    change (B [-7, -6, -3, 4, 6]) * (B [-6, -5, -3, 4, 5]) > 0
    linarith only [G, z0, z1]
  have h809 := rel_chain h770 h27
  have h810 := rel_symm h25
  have h811 := rel_chain h809 h810
  have h812 := rel_chain h811 h35
  have h813 := rel_symm h38
  have h814 := rel_chain h812 h813
  have h815 := rel_chain h814 h34
  have h816 := rel_symm h32
  have h817 := rel_chain h815 h816
  have h818 := rel_chain h817 h46
  have h819 := rel_symm h48
  have h820 := rel_chain h818 h819
  have h821 := rel_chain h808 h45
  have h822 := rel_symm h46
  have h823 := rel_chain h821 h822
  have h824 : Rel true (B [-7, -6, -3, 4, 5]) (B [-6, -4, -3, 4, 6]) := by
    have G := gp [-6, -3, 4] (by decide) (-7) (-4) 5 6 (by decide)
    change (-(B [-7, -6, -4, -3, 4])) * (B [-6, -3, 4, 5, 6]) - (-(B [-7, -6, -3, 4, 5])) * (B [-6, -4, -3, 4, 6]) + (-(B [-7, -6, -3, 4, 6])) * (B [-6, -4, -3, 4, 5]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 4]) * (B [-6, -3, 4, 5, 6]) > 0 := h820
    have z1 : (B [-7, -6, -3, 4, 6]) * (B [-6, -4, -3, 4, 5]) > 0 := h823
    change (B [-7, -6, -3, 4, 5]) * (B [-6, -4, -3, 4, 6]) > 0
    linarith only [G, z0, z1]
  have h1125 := rel_chain h638 h44
  have h1126 := rel_symm h41
  have h1127 := rel_chain h1125 h1126
  have h1128 := rel_chain h1127 h31
  have h1129 := rel_symm h34
  have h1130 := rel_chain h1128 h1129
  have h1131 := rel_chain h1130 h38
  have h1132 := rel_symm h35
  have h1133 := rel_chain h1131 h1132
  have h1134 := rel_symm h106
  have h1135 := rel_chain h1133 h1134
  have h1136 := rel_chain h1135 h0
  have h1137 := rel_symm h3
  have h1138 := rel_chain h1136 h1137
  have h1139 := rel_symm h51
  have h1140 := rel_chain h1138 h1139
  have h1141 := rel_chain h106 h35
  have h1142 := rel_symm h38
  have h1143 := rel_chain h1141 h1142
  have h1144 := rel_chain h1143 h34
  have h1145 := rel_symm h31
  have h1146 := rel_chain h1144 h1145
  have h1147 := rel_chain h1146 h41
  have h1148 := rel_symm h44
  have h1149 := rel_chain h1147 h1148
  have h1150 := rel_symm h677
  have h1151 := rel_chain h1149 h1150
  have h1152 : Rel true (B [-7, -4, -3, 3, 6]) (B [-6, -5, -4, -3, 3]) := by
    have G := gp [-4, -3, 3] (by decide) (-7) (-6) (-5) 6 (by decide)
    change (B [-7, -6, -4, -3, 3]) * (-(B [-5, -4, -3, 3, 6])) - (B [-7, -5, -4, -3, 3]) * (-(B [-6, -4, -3, 3, 6])) + (-(B [-7, -4, -3, 3, 6])) * (B [-6, -5, -4, -3, 3]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 3]) * (B [-5, -4, -3, 3, 6]) < 0 := h1140
    have z1 : (B [-7, -5, -4, -3, 3]) * (B [-6, -4, -3, 3, 6]) > 0 := h1151
    change (B [-7, -4, -3, 3, 6]) * (B [-6, -5, -4, -3, 3]) > 0
    linarith only [G, z0, z1]
  have h1177 := rel_chain h770 h27
  have h1178 := rel_symm h25
  have h1179 := rel_chain h1177 h1178
  have h1180 := rel_symm h106
  have h1181 := rel_chain h1179 h1180
  have h1182 := rel_chain h1181 h0
  have h1183 := rel_symm h1
  have h1184 := rel_chain h1182 h1183
  have h1185 := rel_chain h1184 h10
  have h1186 := rel_symm h11
  have h1187 := rel_chain h1185 h1186
  have h1188 := rel_chain h1187 h6
  have h1189 := rel_symm h8
  have h1190 := rel_chain h1188 h1189
  have h1191 := rel_symm h56
  have h1192 := rel_chain h1190 h1191
  have h1193 := rel_symm h6
  have h1194 := rel_chain h5 h1193
  have h1195 := rel_chain h1194 h11
  have h1196 := rel_symm h10
  have h1197 := rel_chain h1195 h1196
  have h1198 := rel_chain h1197 h1
  have h1199 := rel_symm h0
  have h1200 := rel_chain h1198 h1199
  have h1201 := rel_chain h1200 h106
  have h1202 := rel_chain h1201 h35
  have h1203 := rel_symm h38
  have h1204 := rel_chain h1202 h1203
  have h1205 := rel_chain h1204 h34
  have h1206 := rel_symm h32
  have h1207 := rel_chain h1205 h1206
  have h1208 := rel_chain h1207 h46
  have h1209 := rel_chain h1208 h824
  have h1210 : Rel true (B [-7, -4, -3, 4, 6]) (B [-6, -5, -4, -3, 4]) := by
    have G := gp [-4, -3, 4] (by decide) (-7) (-6) (-5) 6 (by decide)
    change (B [-7, -6, -4, -3, 4]) * (-(B [-5, -4, -3, 4, 6])) - (B [-7, -5, -4, -3, 4]) * (-(B [-6, -4, -3, 4, 6])) + (-(B [-7, -4, -3, 4, 6])) * (B [-6, -5, -4, -3, 4]) = 0 at G
    have z0 : (B [-7, -6, -4, -3, 4]) * (B [-5, -4, -3, 4, 6]) < 0 := h1192
    have z1 : (B [-7, -5, -4, -3, 4]) * (B [-6, -4, -3, 4, 6]) > 0 := h1209
    change (B [-7, -4, -3, 4, 6]) * (B [-6, -5, -4, -3, 4]) > 0
    linarith only [G, z0, z1]
  have h1232 := rel_chain h595 h40
  have h1233 := rel_symm h41
  have h1234 := rel_chain h1232 h1233
  have h1235 := rel_chain h1234 h31
  have h1236 := rel_symm h34
  have h1237 := rel_chain h1235 h1236
  have h1238 := rel_chain h1237 h38
  have h1239 := rel_symm h35
  have h1240 := rel_chain h1238 h1239
  have h1241 := rel_symm h106
  have h1242 := rel_chain h1240 h1241
  have h1243 := rel_chain h1242 h0
  have h1244 := rel_symm h3
  have h1245 := rel_chain h1243 h1244
  have h1246 := rel_symm h52
  have h1247 := rel_chain h1245 h1246
  have h1248 := rel_symm h15
  have h1249 := rel_chain h16 h1248
  have h1250 := rel_chain h1249 h13
  have h1251 := rel_symm h10
  have h1252 := rel_chain h1250 h1251
  have h1253 := rel_chain h1252 h1
  have h1254 := rel_symm h3
  have h1255 := rel_chain h1253 h1254
  have h1256 := rel_symm h50
  have h1257 := rel_chain h1255 h1256
  have h1258 : Rel true (B [-7, -5, -4, 3, 6]) (B [-6, -4, 3, 4, 6]) := by
    have G := gp [-4, 3, 6] (by decide) (-7) (-6) (-5) 4 (by decide)
    change (B [-7, -6, -4, 3, 6]) * (B [-5, -4, 3, 4, 6]) - (B [-7, -5, -4, 3, 6]) * (B [-6, -4, 3, 4, 6]) + (B [-7, -4, 3, 4, 6]) * (B [-6, -5, -4, 3, 6]) = 0 at G
    have z0 : (B [-7, -6, -4, 3, 6]) * (B [-5, -4, 3, 4, 6]) > 0 := h1247
    have z1 : (B [-7, -4, 3, 4, 6]) * (B [-6, -5, -4, 3, 6]) > 0 := h1257
    change (B [-7, -5, -4, 3, 6]) * (B [-6, -4, 3, 4, 6]) > 0
    linarith only [G, z0, z1]
  have h1259 := rel_chain h1152 h667
  have h1260 := rel_chain h1259 h44
  have h1261 := rel_symm h41
  have h1262 := rel_chain h1260 h1261
  have h1263 := rel_chain h1262 h31
  have h1264 := rel_symm h34
  have h1265 := rel_chain h1263 h1264
  have h1266 := rel_chain h1265 h38
  have h1267 := rel_symm h35
  have h1268 := rel_chain h1266 h1267
  have h1269 := rel_symm h106
  have h1270 := rel_chain h1268 h1269
  have h1271 := rel_chain h1270 h0
  have h1272 := rel_symm h3
  have h1273 := rel_chain h1271 h1272
  have h1274 := rel_chain h1273 h1258
  have h1275 := rel_symm h15
  have h1276 := rel_chain h16 h1275
  have h1277 := rel_chain h1276 h13
  have h1278 := rel_symm h10
  have h1279 := rel_chain h1277 h1278
  have h1280 := rel_chain h1279 h1
  have h1281 := rel_symm h0
  have h1282 := rel_chain h1280 h1281
  have h1283 := rel_chain h1282 h106
  have h1284 := rel_chain h1283 h35
  have h1285 := rel_symm h38
  have h1286 := rel_chain h1284 h1285
  have h1287 := rel_chain h1286 h34
  have h1288 := rel_symm h31
  have h1289 := rel_chain h1287 h1288
  have h1290 := rel_chain h1289 h41
  have h1291 := rel_symm h44
  have h1292 := rel_chain h1290 h1291
  have h1293 := rel_symm h677
  have h1294 := rel_chain h1292 h1293
  have h1295 : Rel true (B [-7, -6, -4, 3, 6]) (B [-4, -3, 3, 4, 6]) := by
    have G := gp [-4, 3, 6] (by decide) (-7) (-6) (-3) 4 (by decide)
    change (B [-7, -6, -4, 3, 6]) * (-(B [-4, -3, 3, 4, 6])) - (-(B [-7, -4, -3, 3, 6])) * (B [-6, -4, 3, 4, 6]) + (B [-7, -4, 3, 4, 6]) * (-(B [-6, -4, -3, 3, 6])) = 0 at G
    have z0 : (B [-7, -4, -3, 3, 6]) * (B [-6, -4, 3, 4, 6]) > 0 := h1274
    have z1 : (B [-7, -4, 3, 4, 6]) * (B [-6, -4, -3, 3, 6]) < 0 := h1294
    change (B [-7, -6, -4, 3, 6]) * (B [-4, -3, 3, 4, 6]) > 0
    linarith only [G, z0, z1]
  have h1738 := rel_chain h808 h45
  have h1739 := rel_symm h46
  have h1740 := rel_chain h1738 h1739
  have h1741 := rel_chain h1740 h32
  have h1742 := rel_symm h34
  have h1743 := rel_chain h1741 h1742
  have h1744 := rel_chain h1743 h38
  have h1745 := rel_symm h35
  have h1746 := rel_chain h1744 h1745
  have h1747 := rel_symm h106
  have h1748 := rel_chain h1746 h1747
  have h1749 := rel_chain h1748 h0
  have h1750 := rel_symm h1
  have h1751 := rel_chain h1749 h1750
  have h1752 := rel_chain h1751 h10
  have h1753 := rel_symm h11
  have h1754 := rel_chain h1752 h1753
  have h1755 := rel_chain h1754 h6
  have h1756 := rel_symm h8
  have h1757 := rel_chain h1755 h1756
  have h1758 := rel_symm h57
  have h1759 := rel_chain h1757 h1758
  have h1760 := rel_symm h15
  have h1761 := rel_chain h17 h1760
  have h1762 := rel_chain h1761 h13
  have h1763 := rel_symm h11
  have h1764 := rel_chain h1762 h1763
  have h1765 := rel_chain h1764 h6
  have h1766 := rel_symm h8
  have h1767 := rel_chain h1765 h1766
  have h1768 := rel_symm h55
  have h1769 := rel_chain h1767 h1768
  have h1770 : Rel false (B [-7, -5, -3, 4, 6]) (B [-6, -3, 3, 4, 6]) := by
    have G := gp [-3, 4, 6] (by decide) (-7) (-6) (-5) 3 (by decide)
    change (B [-7, -6, -3, 4, 6]) * (-(B [-5, -3, 3, 4, 6])) - (B [-7, -5, -3, 4, 6]) * (-(B [-6, -3, 3, 4, 6])) + (-(B [-7, -3, 3, 4, 6])) * (B [-6, -5, -3, 4, 6]) = 0 at G
    have z0 : (B [-7, -6, -3, 4, 6]) * (B [-5, -3, 3, 4, 6]) < 0 := h1759
    have z1 : (B [-7, -3, 3, 4, 6]) * (B [-6, -5, -3, 4, 6]) < 0 := h1769
    change (B [-7, -5, -3, 4, 6]) * (B [-6, -3, 3, 4, 6]) < 0
    linarith only [G, z0, z1]
  have h1771 := rel_chain h808 h45
  have h1772 := rel_symm h46
  have h1773 := rel_chain h1771 h1772
  have h1774 := rel_chain h1773 h32
  have h1775 := rel_symm h31
  have h1776 := rel_chain h1774 h1775
  have h1777 := rel_chain h1776 h41
  have h1778 := rel_symm h40
  have h1779 := rel_chain h1777 h1778
  have h1780 := rel_symm h595
  have h1781 := rel_chain h1779 h1780
  have h1782 := rel_chain h1781 h1295
  have h1783 := rel_chain h1210 h503
  have h1784 := rel_chain h1783 h28
  have h1785 := rel_symm h25
  have h1786 := rel_chain h1784 h1785
  have h1787 := rel_symm h106
  have h1788 := rel_chain h1786 h1787
  have h1789 := rel_chain h1788 h0
  have h1790 := rel_symm h1
  have h1791 := rel_chain h1789 h1790
  have h1792 := rel_chain h1791 h10
  have h1793 := rel_symm h11
  have h1794 := rel_chain h1792 h1793
  have h1795 := rel_chain h1794 h6
  have h1796 := rel_symm h8
  have h1797 := rel_chain h1795 h1796
  have h1798 := rel_chain h1797 h1770
  have h1799 := rel_symm h15
  have h1800 := rel_chain h17 h1799
  have h1801 := rel_chain h1800 h13
  have h1802 := rel_symm h10
  have h1803 := rel_chain h1801 h1802
  have h1804 := rel_chain h1803 h1
  have h1805 := rel_symm h0
  have h1806 := rel_chain h1804 h1805
  have h1807 := rel_chain h1806 h106
  have h1808 := rel_chain h1807 h35
  have h1809 := rel_symm h38
  have h1810 := rel_chain h1808 h1809
  have h1811 := rel_chain h1810 h34
  have h1812 := rel_symm h32
  have h1813 := rel_chain h1811 h1812
  have h1814 := rel_chain h1813 h46
  have h1815 := rel_chain h1814 h824
  have h1816 : False := by
    have G := gp [-3, 4, 6] (by decide) (-7) (-6) (-4) 3 (by decide)
    change (B [-7, -6, -3, 4, 6]) * (-(B [-4, -3, 3, 4, 6])) - (B [-7, -4, -3, 4, 6]) * (-(B [-6, -3, 3, 4, 6])) + (-(B [-7, -3, 3, 4, 6])) * (B [-6, -4, -3, 4, 6]) = 0 at G
    have z0 : (B [-7, -6, -3, 4, 6]) * (B [-4, -3, 3, 4, 6]) < 0 := h1782
    have z1 : (B [-7, -4, -3, 4, 6]) * (B [-6, -3, 3, 4, 6]) > 0 := h1798
    have z2 : (B [-7, -3, 3, 4, 6]) * (B [-6, -4, -3, 4, 6]) < 0 := h1815
    linarith only [G, z0, z1, z2]
  exact h1816

theorem no_brackets_3 (B : List ℤ → ℝ) (gp : ThreeTerm 3 B)
    (sides : FacetSides B retained3 vertices3) : False := by
  have hx : Rel true (B [-7, -5, -4, -3, 3]) (B [-7, -5, -4, -3, 3]) :=
    checked_facet sides [-7, -5, -4, 3] (-3) (-3) (by decide) (by decide) (by decide) (by decide +kernel)
  have hy : Rel true (B [-6, -5, -4, -3, 7]) (B [-6, -5, -4, -3, 7]) :=
    checked_facet sides [-6, -5, -3, 7] (-4) (-4) (by decide) (by decide) (by decide) (by decide +kernel)
  rcases rel_cases hx hy with pos | neg
  · exact certificate3Case1 B gp sides pos
  · exact certificate3Case0 B gp sides neg

#print axioms no_brackets_3
end KiwiLean.Wave14_4
