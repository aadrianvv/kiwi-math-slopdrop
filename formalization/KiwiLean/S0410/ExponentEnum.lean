module

public import KiwiLean.S0410.Level
public import KiwiLean.S0410.Basic

@[expose] public section

namespace KiwiLean.S0410.ExponentEnum

open KiwiLean.S0410 Level PolynomialBasis

noncomputable section

def exponentList (d : ℕ) : List (E d) :=
  (triples d).attach.map (fun a => ⟨a.1.toFun, by
    change totalDegree a.1.toFun = d
    rw [Triple.toFun_degree]
    exact mem_triples.mp a.2⟩)

theorem mem_exponentList {d : ℕ} (a : E d) : a ∈ exponentList d := by
  simp only [exponentList, List.mem_map, List.mem_attach, true_and]
  refine ⟨⟨Triple.ofFun a.val, ?_⟩, ?_⟩
  · rw [mem_triples, Triple.ofFun_degree]
    exact a.property
  · apply Subtype.ext
    exact Triple.toFun_ofFun a.val

theorem nodup_exponentList (d : ℕ) : (exponentList d).Nodup := by
  rw [exponentList]
  apply List.Nodup.map _ (List.nodup_attach.mpr (nodup_triples d))
  intro a b h
  apply Subtype.ext
  apply Triple.toFun_injective
  exact congrArg Subtype.val h

@[instance_reducible] def exponentFintype (d : ℕ) : Fintype (E d) :=
  Fintype.ofList (exponentList d) (fun a => mem_exponentList a)

theorem length_exponentList (d : ℕ) : (exponentList d).length = (triples d).length := by
  simp [exponentList]

end

end KiwiLean.S0410.ExponentEnum
