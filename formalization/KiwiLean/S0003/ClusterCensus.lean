import KiwiLean.S0003.ClusterGeometry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! An actual count of clustered tuples. The arbitrary finite map ρ
is summed only after all root labels are chosen; the remaining k−q
choices lie in actual bounded balls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Finset

def anchored {I X : Type*} [Fintype I] [PseudoMetricSpace X] {k:ℕ} (site:I→X)
    (ρ:Fin k→Fin k) (diam:ℝ) : Finset (Fin k→I) := by
  classical
  exact univ.filter fun w=> ∀ i:Fin k, dist (site (w i)) (site (w (ρ i)))≤diam

/-- Count a specified assignment of indices to roots, paying one global
cardinality for each root and one *local* bound for every other index. -/
theorem anchored_count {I X:Type*} [Fintype I] [PseudoMetricSpace X] {k:ℕ}
    (site:I→X) (ρ:Fin k→Fin k) (diam:ℝ) (B:ℕ)
    (ballBound:∀v:I,(univ.filter (fun t:I=>dist (site t) (site v)≤diam)).card≤B) :
    let R:=univ.image ρ
    (anchored site ρ diam).card ≤ (Fintype.card I)^R.card * B^(k-R.card) := by
  classical
  intro R
  let root : Fin k→R := fun i=>⟨ρ i,Finset.mem_image_of_mem ρ (mem_univ i)⟩
  let balls:=fun v:I=>univ.filter (fun t:I=>dist (site t) (site v)≤diam)
  let opts : (R→I)→Fin k→Finset I := fun u i=>
    if h:i∈R then {u ⟨i,h⟩} else balls (u (root i))
  let fibers:=fun u:R→I=>Fintype.piFinset (opts u)
  have incl : anchored site ρ diam⊆univ.biUnion fibers := by
    intro w hw
    have H := (mem_filter.mp hw).2
    let u : R→I:= fun a=>w a.val
    refine mem_biUnion.mpr ⟨u,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    by_cases h:i∈R
    · simp [opts,h,u]
    · simp only [opts,dite_eq_right h]
      exact mem_filter.mpr ⟨mem_univ _,H i⟩
  have fiber_bound (u:R→I) : (fibers u).card ≤ B^(k-R.card) := by
    unfold fibers
    rw [Fintype.card_piFinset]
    have bound (i:Fin k) : (opts u i).card ≤ (if i∉R then B else 1) := by
      by_cases h:i∈R
      · simp [opts,h]
      · simpa only [opts,dite_eq_right h,ite_eq_left h] using ballBound (u (root i))
    calc
      _ ≤ ∏ i:Fin k, (if i∉R then B else 1) := Finset.prod_le_prod (fun i _=>bound i)
      _ = ∏ _i∈(Rᶜ : Finset (Fin k)), B := by
        rw [←Finset.prod_filter (fun i=>i∉R) (fun _=>B)]
        have e : (univ.filter (fun i=>i∉R)) = Rᶜ := by ext i; simp
        rw [e]
      _ = _ := by simp [Finset.card_compl]
  calc
    _ ≤ (univ.biUnion fibers).card := card_le_card incl
    _ ≤ ∑ u:R→I,(fibers u).card := card_biUnion_le
    _ ≤ ∑ _u:R→I,B^(k-R.card) := sum_le_sum (fun u _=>fiber_bound u)
    _ = _ := by simp

/-- Ordered tuples whose proximity graph has q components. -/
def clusterTuples {I X:Type*} [Fintype I] [PseudoMetricSpace X] {k:ℕ}
    (site:I→X) (D:ℝ) (q:ℕ) : Finset (Fin k→I) := by
  classical
  exact univ.filter fun w=> (univ.image (componentRoot (proximity (site ∘ w) D))).card=q

theorem cluster_tuple_count {I X:Type*} [Fintype I] [PseudoMetricSpace X] {k:ℕ}
    (site:I→X) {D:ℝ} (dn:0≤D) (q B:ℕ)
    (bb:∀v:I,(univ.filter (fun t:I=>dist (site t) (site v)≤(k:ℝ)*D)).card≤B) :
    (clusterTuples (k:=k) site D q).card ≤
      k^k * ((Fintype.card I)^q * B^(k-q)) := by
  classical
  let maps:Finset (Fin k→Fin k):=univ.filter (fun ρ=>(univ.image ρ).card=q)
  let A:=fun ρ:Fin k→Fin k=>anchored site ρ ((k:ℝ)*D)
  have incl : clusterTuples (k:=k) site D q⊆maps.biUnion A := by
    intro w hw
    let G:=proximity (site ∘ w) D
    let ρ:=componentRoot G
    have qeq:(univ.image ρ).card=q := (mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨ρ,mem_filter.mpr ⟨mem_univ _,qeq⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i
    apply component_diameter (site ∘ w) dn
    apply (root_iff_reachable _ _ _).mpr
    exact SimpleGraph.ConnectedComponent.exact (root_component G i).symm
  have mapcount:maps.card ≤ k^k:= by
    have H:=card_le_card (filter_subset (fun ρ:Fin k→Fin k=>(univ.image ρ).card=q) univ)
    simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,maps] using H
  calc
    _ ≤ (maps.biUnion A).card := card_le_card incl
    _ ≤ ∑ρ∈maps,(A ρ).card := card_biUnion_le
    _ ≤ ∑_ρ∈maps,(Fintype.card I)^q*B^(k-q) := by
      apply sum_le_sum
      intro ρ hr
      have h:(univ.image ρ).card=q:=(mem_filter.mp hr).2
      simpa only [A,h] using anchored_count site ρ ((k:ℝ)*D) B bb
    _ ≤ _ := by simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right ((Fintype.card I)^q*B^(k-q)) mapcount

#print axioms anchored_count
#print axioms cluster_tuple_count
end KiwiLean.S0003
