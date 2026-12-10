module

public import KiwiLean.Wave56_7FiniteHybrid
public meta import KiwiLean.Wave56_7FiniteCore

import Lean.Elab.Command
import Lean.Elab.Term
import Lean.Meta.Eval
import Mathlib.Tactic.IntervalCases

/-! Kernel replay of the finite West polynomial certificate. -/

@[expose] public section
namespace KiwiLean.Wave56_7

section

set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 0

/- The term elaborators produce candidate coefficient literals. Each subsequent
equality is checked by the kernel from the defining recurrence or formula. -/
open Lean Elab Term Meta in
local elab "closedNatList% " t:term : term => unsafe do
  let type := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let e ← Term.elabTermEnsuringType t type
  Term.synthesizeSyntheticMVarsNoPostponing
  let xs ← Meta.evalExpr (List Nat) type (← instantiateMVars e)
  pure (toExpr xs)

open Lean Elab Term Meta in
local elab "closedIntList% " t:term : term => unsafe do
  let type := mkApp (mkConst ``List [.zero]) (mkConst ``Int)
  let e ← Term.elabTermEnsuringType t type
  Term.synthesizeSyntheticMVarsNoPostponing
  let xs ← Meta.evalExpr (List Int) type (← instantiateMVars e)
  pure (toExpr xs)

open Lean Elab Command in
local elab "cache_euler_rows_through " endpoint:num : command => do
  for n in List.range (endpoint.getNat+1) do
    let rowName := mkIdent (Name.mkSimple s!"eulerRow{n}")
    let eqName := mkIdent (Name.mkSimple s!"eulerRow{n}_eq")
    let nLit := Syntax.mkNumLit (toString n)
    elabCommand (← `(private def $rowName : List ℕ := closedNatList% (eulerianCoeffs $nLit)))
    if n ≤ 1 then
      elabCommand (← `(private theorem $eqName : eulerianCoeffs $nLit = $rowName := by
        decide +kernel))
    else
      let prevName := mkIdent (Name.mkSimple s!"eulerRow{n-1}_eq")
      let prevLit := Syntax.mkNumLit (toString (n-1))
      elabCommand (← `(private theorem $eqName : eulerianCoeffs $nLit = $rowName := by
        change (((eulerianCoeffs $prevLit ++ [0]).zip (0 :: eulerianCoeffs $prevLit)).mapIdx
          (fun i (xy : ℕ × ℕ) => (i+1) * xy.1 + ($nLit-i) * xy.2)) = $rowName
        rw [($prevName)]
        decide +kernel))

open Lean Elab Command in
local elab "verify_sign_row " index:num : command => do
  let n := index.getNat
  let w := mkIdent (Name.mkSimple s!"westRow{n}")
  let hw := mkIdent (Name.mkSimple s!"westRow{n}_eq")
  let ch := mkIdent (Name.mkSimple s!"check{n}")
  let e0 := mkIdent (Name.mkSimple s!"eulerRow{n}_eq")
  let e2 := mkIdent (Name.mkSimple s!"eulerRow{n-2}_eq")
  let e3 := mkIdent (Name.mkSimple s!"eulerRow{n-3}_eq")
  let e4 := mkIdent (Name.mkSimple s!"eulerRow{n-4}_eq")
  let i2 := Syntax.mkNumLit (toString (n-2))
  let i3 := Syntax.mkNumLit (toString (n-3))
  let i4 := Syntax.mkNumLit (toString (n-4))
  elabCommand (← `(private def $w : List ℤ := closedIntList% (west6Coeffs $index)))
  elabCommand (← `(private theorem $hw : west6Coeffs $index = $w := by
    change (List.range $index).map (west6Entry $index (eulerianCoeffs $index)
      (eulerianCoeffs $i2) (eulerianCoeffs $i3) (eulerianCoeffs $i4)) = $w
    rw [($e0), ($e2), ($e3), ($e4)]
    decide +kernel))
  elabCommand (← `(private theorem $ch :
      checkRow $index (west6TestPoints.getD ($index-6) []) = true := by
        rw [checkRow, ($hw)]
        decide +kernel))

cache_euler_rows_through 129

verify_sign_row 6
verify_sign_row 7
verify_sign_row 8
verify_sign_row 9
verify_sign_row 10
verify_sign_row 11
verify_sign_row 12
verify_sign_row 13
verify_sign_row 14
verify_sign_row 15
verify_sign_row 16
verify_sign_row 17
verify_sign_row 18
verify_sign_row 19
verify_sign_row 20
verify_sign_row 21
verify_sign_row 22
verify_sign_row 23
verify_sign_row 24
verify_sign_row 25
verify_sign_row 26
verify_sign_row 27
verify_sign_row 28
verify_sign_row 29
verify_sign_row 30
verify_sign_row 31
verify_sign_row 32
verify_sign_row 33
verify_sign_row 34
verify_sign_row 35
verify_sign_row 36
verify_sign_row 37
verify_sign_row 38
verify_sign_row 39
verify_sign_row 40
verify_sign_row 41
verify_sign_row 42
verify_sign_row 43
verify_sign_row 44
verify_sign_row 45
verify_sign_row 46
verify_sign_row 47
verify_sign_row 48
verify_sign_row 49
verify_sign_row 50
verify_sign_row 51
verify_sign_row 52
verify_sign_row 53
verify_sign_row 54
verify_sign_row 55
verify_sign_row 56
verify_sign_row 57
verify_sign_row 58
verify_sign_row 59
verify_sign_row 60
verify_sign_row 61
verify_sign_row 62
verify_sign_row 63
verify_sign_row 64
verify_sign_row 65
verify_sign_row 66
verify_sign_row 67
verify_sign_row 68
verify_sign_row 69
verify_sign_row 70
verify_sign_row 71
verify_sign_row 72
verify_sign_row 73
verify_sign_row 74
verify_sign_row 75
verify_sign_row 76
verify_sign_row 77
verify_sign_row 78
verify_sign_row 79
verify_sign_row 80
verify_sign_row 81
verify_sign_row 82
verify_sign_row 83
verify_sign_row 84
verify_sign_row 85
verify_sign_row 86
verify_sign_row 87
verify_sign_row 88
verify_sign_row 89
verify_sign_row 90
verify_sign_row 91
verify_sign_row 92
verify_sign_row 93
verify_sign_row 94
verify_sign_row 95
verify_sign_row 96
verify_sign_row 97
verify_sign_row 98
verify_sign_row 99
verify_sign_row 100
verify_sign_row 101
verify_sign_row 102
verify_sign_row 103
verify_sign_row 104
verify_sign_row 105
verify_sign_row 106
verify_sign_row 107
verify_sign_row 108
verify_sign_row 109
verify_sign_row 110
verify_sign_row 111
verify_sign_row 112
verify_sign_row 113
verify_sign_row 114
verify_sign_row 115
verify_sign_row 116
verify_sign_row 117
verify_sign_row 118
verify_sign_row 119
verify_sign_row 120
verify_sign_row 121
verify_sign_row 122
verify_sign_row 123
verify_sign_row 124
verify_sign_row 125
verify_sign_row 126
verify_sign_row 127
verify_sign_row 128
verify_sign_row 129

end

/-- The compiled candidate lists, coefficient recurrence, and dyadic signs
are checked in Lean's kernel for every retained finite index. -/
theorem westFiniteCheck_verified : WestFiniteCheck := by
  intro n hlo hhi
  interval_cases n
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103
  · exact check104
  · exact check105
  · exact check106
  · exact check107
  · exact check108
  · exact check109
  · exact check110
  · exact check111
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127
  · exact check128
  · exact check129

/-- Every index from six through 129 has all its roots simple and negative. -/
theorem west6_finite_distinct_negative_roots {n : ℕ}
    (hlo : 6 ≤ n) (hhi : n ≤ 129) :
    DistinctNegativeRoots (west6Poly n) (n-1) :=
  west6_finite_distinct_negative_roots_of_check westFiniteCheck_verified hlo hhi

#print axioms westFiniteCheck_verified
#print axioms west6_finite_distinct_negative_roots

end KiwiLean.Wave56_7
