module

public import KiwiLean.S0410.Endpoints
public import KiwiLean.S0410.Ranks.Rank0
public import KiwiLean.S0410.Ranks.Rank1
public import KiwiLean.S0410.Ranks.Rank2
public import KiwiLean.S0410.Ranks.Rank3
public import KiwiLean.S0410.Ranks.Rank4
public import KiwiLean.S0410.Ranks.Rank5
public import KiwiLean.S0410.Ranks.Rank6
public import KiwiLean.S0410.Ranks.Rank7
public import KiwiLean.S0410.Ranks.Rank8
public import KiwiLean.S0410.Ranks.Rank9

@[expose] public section

namespace KiwiLean.S0410.Hilbert

open Module KiwiLean.S0410 VectorAlgebra VectorMatrix Level PolynomialBasis RankCommon

noncomputable section

variable {K : Type*} [Field K]

theorem mid_grade_finrank_eq_traceRank (r : ℕ) (hr : r ≤ 9) :
    finrank K (grade (midTop (K:=K)) r) =
      (traceMatrix hr (midValues (K:=K))).rank := by
  rw [grade_finrank]
  exact quotientPiece_finrank_eq_traceMatrix_rank hr (midValues (K:=K))

theorem mid_grade_finrank (r : ℕ) :
    finrank K (grade (midTop (K:=K)) r) = midH r := by
  by_cases hr : r ≤ 9
  · interval_cases r
    · calc
        _ = (traceMatrix (show 0 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 0 (by decide)
        _ = @Matrix.rank Ranks.Rank0.Row (E 0) K (Ranks.Rank0.instFintypeE 0) inferInstance
            (Ranks.Rank0.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 0 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank0.instFintypeE 0) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 0)
        _ = 1 := Ranks.Rank0.rank_eq
        _ = midH 0 := by decide
    · calc
        _ = (traceMatrix (show 1 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 1 (by decide)
        _ = @Matrix.rank Ranks.Rank1.Row (E 1) K (Ranks.Rank1.instFintypeE 1) inferInstance
            (Ranks.Rank1.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 1 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank1.instFintypeE 1) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 1)
        _ = 3 := Ranks.Rank1.rank_eq
        _ = midH 1 := by decide
    · calc
        _ = (traceMatrix (show 2 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 2 (by decide)
        _ = @Matrix.rank Ranks.Rank2.Row (E 2) K (Ranks.Rank2.instFintypeE 2) inferInstance
            (Ranks.Rank2.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 2 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank2.instFintypeE 2) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 2)
        _ = 6 := Ranks.Rank2.rank_eq
        _ = midH 2 := by decide
    · calc
        _ = (traceMatrix (show 3 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 3 (by decide)
        _ = @Matrix.rank Ranks.Rank3.Row (E 3) K (Ranks.Rank3.instFintypeE 3) inferInstance
            (Ranks.Rank3.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 3 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank3.instFintypeE 3) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 3)
        _ = 10 := Ranks.Rank3.rank_eq
        _ = midH 3 := by decide
    · calc
        _ = (traceMatrix (show 4 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 4 (by decide)
        _ = @Matrix.rank Ranks.Rank4.Row (E 4) K (Ranks.Rank4.instFintypeE 4) inferInstance
            (Ranks.Rank4.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 4 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank4.instFintypeE 4) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 4)
        _ = 15 := Ranks.Rank4.rank_eq
        _ = midH 4 := by decide
    · calc
        _ = (traceMatrix (show 5 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 5 (by decide)
        _ = @Matrix.rank Ranks.Rank5.Row (E 5) K (Ranks.Rank5.instFintypeE 5) inferInstance
            (Ranks.Rank5.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 5 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank5.instFintypeE 5) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 5)
        _ = 21 := Ranks.Rank5.rank_eq
        _ = midH 5 := by decide
    · calc
        _ = (traceMatrix (show 6 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 6 (by decide)
        _ = @Matrix.rank Ranks.Rank6.Row (E 6) K (Ranks.Rank6.instFintypeE 6) inferInstance
            (Ranks.Rank6.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 6 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank6.instFintypeE 6) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 6)
        _ = 23 := Ranks.Rank6.rank_eq
        _ = midH 6 := by decide
    · calc
        _ = (traceMatrix (show 7 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 7 (by decide)
        _ = @Matrix.rank Ranks.Rank7.Row (E 7) K (Ranks.Rank7.instFintypeE 7) inferInstance
            (Ranks.Rank7.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 7 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank7.instFintypeE 7) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 7)
        _ = 18 := Ranks.Rank7.rank_eq
        _ = midH 7 := by decide
    · calc
        _ = (traceMatrix (show 8 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 8 (by decide)
        _ = @Matrix.rank Ranks.Rank8.Row (E 8) K (Ranks.Rank8.instFintypeE 8) inferInstance
            (Ranks.Rank8.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 8 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank8.instFintypeE 8) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 8)
        _ = 10 := Ranks.Rank8.rank_eq
        _ = midH 8 := by decide
    · calc
        _ = (traceMatrix (show 9 ≤ 9 by decide) (midValues (K:=K))).rank :=
          mid_grade_finrank_eq_traceRank 9 (by decide)
        _ = @Matrix.rank Ranks.Rank9.Row (E 9) K (Ranks.Rank9.instFintypeE 9) inferInstance
            (Ranks.Rank9.A (K:=K)) :=
          rank_fintype_independent (traceMatrix (show 9 ≤ 9 by decide) (midValues (K:=K)))
            (Ranks.Rank9.instFintypeE 9) (PolynomialBasis.instFintypeExponent (α:=Fin 3) 9)
        _ = 4 := Ranks.Rank9.rank_eq
        _ = midH 9 := by decide
  · have above : 9 < r := by omega
    rw [grade_above (midTop (K:=K)) above]
    have hnone : [1,3,6,10,15,21,23,18,10,4][r]? = none :=
      List.getElem?_eq_none_iff.mpr (by simp; omega)
    simp [midH, List.getD_eq_getElem?_getD, hnone]

end

end KiwiLean.S0410.Hilbert
