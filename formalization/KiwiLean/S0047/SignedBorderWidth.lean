import KiwiLean.S0047.SignedWideCuts
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl
open scoped Classical BigOperators

theorem col_bound_of_le {α μ:YoungDiagram} (le:α≤μ):α.colLen 0≤μ.colLen 0:=by
  by_contra! h
  have E:(μ.colLen 0,0)∈α:=YoungDiagram.mem_iff_lt_colLen.mpr h
  exact Nat.lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (le E))

theorem matched_top_degree {h:ℕ} (hm:8≤h) {μ:YoungDiagram} (t:Tableau (staircase (h+2)).card μ)
    (width:μ.rowLen 0=h+2) (regular:RegularCyclicShape (h+2) μ)
    (IH1:∀ν:YoungDiagram, RegularCyclicShape (h+1) ν→∀r:Tableau (staircase (h+1)).card ν,∀p:Bool,HasSignedCyclic r p)
    (IH0:∀ν:YoungDiagram, RegularCyclicShape h ν→∀r:Tableau (staircase h).card ν,∀p:Bool,HasSignedCyclic r p):
    ∀p:Bool,HasSignedCyclic t p:=by
  let z:=shaveRows μ 1
  have H:μ.card=(staircase (h+2)).card:=by simpa using (Fintype.card_congr t).symm
  have sq:(1,1)∈μ:=regular.2.2.resolve_right (fun no=>no width)
  have size:z.card=(staircase (h+1)).card:=by
    have Z:=shave_card_prefix μ 1
    have E:μ.card=(staircase (h+1)).card+(h+2):=by rw [H,staircase_card_succ]
    have Q:rowPrefix μ 1=μ.rowLen 0:=by simp [rowPrefix]
    rw [Q,width] at Z;dsimp [z];omega
  have h4:4≤μ.colLen 0:=by
    by_contra! short
    have B:=Nat.mul_le_mul_right (μ.rowLen 0) (show μ.colLen 0≤3 by omega)
    have A:=rows_bound μ
    have C:=staircase_card_double (h+2)
    rw [width] at A B
    have F:=Nat.mul_le_mul_right h hm
    nlinarith only [H,A,B,C,F,hm]
  have zthree:(2,0)∈z:=shave_mem.mpr (YoungDiagram.mem_iff_lt_colLen.mpr h4)
  have ztwo:(0,1)∈z:=shave_mem.mpr sq
  by_cases good:RegularCyclicShape (h+1) z
  · let r:=canonicalTableau z size
    intro p;exact signed_horizontal_cut (h+1) t r (strip_of_shave (shave_le _ _) le_rfl) p (IH1 z good r p)
  have no:(1,1)∉z:=fun sq'=>good ⟨zthree,ztwo,Or.inl sq'⟩
  have wz:z.rowLen 0=h+1:=by by_contra ne;exact good ⟨zthree,ztwo,Or.inr ne⟩
  have wz':μ.rowLen 1=h+1:=by simpa [z,shave_rowLen] using wz
  have thin:μ.rowLen 2≤1:=by
    by_contra! thick
    exact no (shave_mem.mpr (YoungDiagram.mem_iff_lt_rowLen.mpr thick))
  have tall:7≤μ.colLen 0:=by
    by_contra! low
    let a:=shaveRows μ 2
    have A:=rows_bound a
    have W:a.rowLen 0≤1:=by simpa [a,shave_rowLen] using thin
    have Y: a.colLen 0≤6:=(col_bound_of_le (shave_le _ _)).trans (by omega)
    have Q:=Nat.mul_le_mul Y W
    have D:=shave_card_prefix μ 2
    have e:rowPrefix μ 2=μ.rowLen 0+μ.rowLen 1:=by simp [rowPrefix,Finset.sum_range_succ]
    rw [e,width,wz'] at D
    change a.card+_=μ.card at D
    have X:=staircase_card_double (h+2)
    have G:=Nat.mul_le_mul_right h hm
    nlinarith only [X,H,A,Q,G,D,hm]
  have z2:(2,0)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have z3:(3,0)∈μ:=YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have T:=YoungDiagram.mem_iff_lt_rowLen.mp z2;have U:=YoungDiagram.mem_iff_lt_rowLen.mp z3
  apply all_two_band_safe (by omega) t (YoungDiagram.mem_iff_lt_colLen.mpr tall) sq _ IH0
  rw [prefix_four,width,wz'];omega
#print axioms matched_top_degree
end
end KiwiLean.S0047.Cut
