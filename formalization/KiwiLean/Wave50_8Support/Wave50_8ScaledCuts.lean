import KiwiLean.Wave50_8Support.Wave50_8Maximum
import KiwiLean.Wave50_8Support.Wave50_8RibbonReindex

open scoped BigOperators
namespace KiwiLean.Wave50_8

def scaleCut (d : ℕ) (hd : 0 < d) : ℕ ↪ ℕ :=
  ⟨fun j => d*j,fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h⟩

theorem divisible_cuts_reinflate {k : ℕ} (I : Finset (Fin (k+1))) (d : ℕ)
    (hd : 0 < d) :
    (cutsAsNaturals I).filter (fun j => d ∣ j) =
      (dividedCuts I d).map (scaleCut d hd) := by
  ext j
  constructor
  · intro hj
    refine Finset.mem_map.mpr ⟨j/d,Finset.mem_image.mpr ⟨j,hj,rfl⟩,?_⟩
    change d*(j/d)=j
    rw [mul_comm,Nat.div_mul_cancel (Finset.mem_filter.mp hj).2]
  · intro hj
    obtain ⟨a,ha,hA⟩ := Finset.mem_map.mp hj
    obtain ⟨b,hb,hbA⟩ := Finset.mem_image.mp ha
    change d*a=j at hA
    have H : b=j := by
      rw [← hA,← hbA,mul_comm,Nat.div_mul_cancel (Finset.mem_filter.mp hb).2]
    exact H ▸ hb

/-- The nonidentity ribbon value follows from the raw fixed-ordered-
partition counts of the surviving cuts, rather than assuming a
Möbius-signed beta already. -/
theorem signed_divisor_via_fixed_partitions {k : ℕ} (I : Finset (Fin (k+1)))
    (d : ℕ) (hd : 0 < d) {Ω : Type*} [DecidableEq Ω]
    (P : Finset Ω) (cut : Ω → Finset ℕ) (value : Finset ℕ → ℤ)
    (hVal : ∀ J ⊆ dividedCuts I d, value (J.map (scaleCut d hd)) =
      ((P.filter (fun p => cut p ⊆ J)).card:ℤ)) :
    (∑ J ∈ (cutsAsNaturals I).powerset, (-1:ℤ)^((cutsAsNaturals I).card-J.card) *
        (if ∀ j ∈ J, d ∣ j then value J else 0)) =
      (-1:ℤ)^((cutsAsNaturals I).card-(dividedCuts I d).card) *
        ((P.filter (fun p => cut p = dividedCuts I d)).card:ℤ) :=
  ribbon_signed_exact_count (cutsAsNaturals I) (fun j => d ∣ j) (dividedCuts I d)
    (scaleCut d hd) (divisible_cuts_reinflate I d hd) value P cut hVal

#print axioms signed_divisor_via_fixed_partitions
end KiwiLean.Wave50_8
