import KiwiLean.S0047.FinitePref12Data
import KiwiLean.S0047.SupportCatalogue
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
theorem orderValid12 : ∀u∈prefixOrder12,u∈quickClassCatalogue 12 := by
  intro u hu
  change u∈prefixOrder12Raw.map (fun v=>(v:Multiset ℕ)) at hu
  have witness : ∃v:List ℕ, v∈prefixOrder12Raw ∧ (v:Multiset ℕ)=u := List.mem_map.mp hu
  obtain ⟨v,hv,rfl⟩:=witness
  rw [quickClassCatalogue_eq,mem_reducedCycleTypes_iff]
  have ok : prefixOrder12Raw.all (fun v=>decide (v.sum≤12 ∧ ∀x∈v,2≤x))=true:=by decide
  have hh : v.sum≤12 ∧ ∀x∈v,2≤x := of_decide_eq_true (List.all_eq_true.mp ok v hv)
  exact ⟨hh.1,fun i hi=>hh.2 i hi⟩

end
end KiwiLean.S0047
