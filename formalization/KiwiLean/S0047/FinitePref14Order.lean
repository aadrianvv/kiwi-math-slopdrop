import KiwiLean.S0047.FinitePref14Data
import KiwiLean.S0047.SupportCatalogue
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
theorem orderValid14 : ∀u∈prefixOrder14,u∈quickClassCatalogue 14 := by
  intro u hu
  change u∈prefixOrder14Raw.map (fun v=>(v:Multiset ℕ)) at hu
  have witness : ∃v:List ℕ, v∈prefixOrder14Raw ∧ (v:Multiset ℕ)=u := List.mem_map.mp hu
  obtain ⟨v,hv,rfl⟩:=witness
  rw [quickClassCatalogue_eq,mem_reducedCycleTypes_iff]
  have ok : prefixOrder14Raw.all (fun v=>decide (v.sum≤14 ∧ ∀x∈v,2≤x))=true:=by decide
  have hh : v.sum≤14 ∧ ∀x∈v,2≤x := of_decide_eq_true (List.all_eq_true.mp ok v hv)
  exact ⟨hh.1,fun i hi=>hh.2 i hi⟩

end
end KiwiLean.S0047
