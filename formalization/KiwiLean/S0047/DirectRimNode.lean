import KiwiLean.S0047.DirectRimCharacter
/-! An integer memo DAG whose node proof trusts neither the list of successors
nor any candidate edge sign. Use only a linear number of notes in every table. -/
namespace KiwiLean.S0047
open Finset

def rimNodeCheck (u s:List ℕ) (rows:List (List ℕ×ℤ)) (z:ℤ):Bool:=
  decide ((rows.map Prod.fst).Nodup ∧ (rows.map Prod.fst).toFinset=sparseLower u s.sum) &&
    (z==(rows.map (fun p=>rowRimWeight u p.1*p.2)).sum)

theorem directRimNode {u s:List ℕ} {a:ℕ} (non:a≠1) (rows:List (List ℕ×ℤ)) (z:ℤ)
    (test:rimNodeCheck u s rows z=true)
    (children:∀p∈rows,directRimChar p.1 s=p.2):directRimChar u (a::s)=z:=by
  simp only [rimNodeCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
  obtain ⟨⟨disj,he⟩,value⟩:=test
  have nc:a::s≠List.replicate (a::s).sum 1:=by
    intro eq
    have A:a∈List.replicate (a::s).sum 1:=eq ▸ List.mem_cons_self
    exact non (List.eq_of_mem_replicate A)
  rw [directRimChar.eq_def]
  change (if a::s=List.replicate (a::s).sum 1 then hookRowDimension u else
     ∑v∈sparseLower u s.sum,rowRimWeight u v*directRimChar v s)=z
  rw [ite_eq_right nc,←he,List.sum_toFinset _ disj,List.map_map,value]
  congr 1;apply List.map_congr_left;intro p hp
  exact congrArg (rowRimWeight u p.1 * ·) (children p hp)

#print axioms directRimNode
end KiwiLean.S0047
