import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Count residual *directed* incidences. This avoids any dependence on
unordered-edge multiplicities when transporting the true degree volumes.
The inputs count neighbors into the actual support and classify the contacts
at the two corridor tips; neither probability nor asymptotic arithmetic is
an assumption of the combinatorial lemma. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The extra edges, on the full vertex type including omitted vertices. -/
def corridorResidual (G H : SimpleGraph V) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ ¬H.Adj i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,fun h' ↦ h.2 h'.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

instance corridorResidualDec (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (corridorResidual G H).Adj := fun i j ↦
  inferInstanceAs (Decidable (G.Adj i j ∧ ¬H.Adj i j))

private def orderedInc (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V) : ℕ :=
  ∑ x∈S,∑ y∈T,if R.Adj x y then 1 else 0

omit [DecidableEq V] in
private lemma degree_indicator (R : SimpleGraph V) [DecidableRel R.Adj] (x : V) :
    R.degree x=∑ y,if R.Adj x y then 1 else 0 := by
  rw [←R.card_neighborFinset_eq_degree,R.neighborFinset_eq_filter,Finset.card_filter]

omit [DecidableEq V] in
/-- The change of total degree is the *full* directed residual degree sum. -/
theorem corridorResidual_degree (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hle : H≤G) : (∑ x,G.degree x)=(∑ x,H.degree x)+∑ x,(corridorResidual G H).degree x := by
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [degree_indicator,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  change (if G.Adj x y then 1 else 0) =
    (if H.Adj x y then 1 else 0)+(if G.Adj x y ∧ ¬H.Adj x y then 1 else 0)
  by_cases hh : H.Adj x y
  · simp [hh,hle hh]
  · simp [hh]

omit [Fintype V] [DecidableEq V] in
private lemma orderedInc_symm (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V) :
    orderedInc R S T=orderedInc R T S := by
  unfold orderedInc
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by simp only [R.adj_comm x y]

omit [Fintype V] in
private lemma orderedInc_union (R : SimpleGraph V) [DecidableRel R.Adj] {S T : Finset V}
    (h : Disjoint S T) (U : Finset V) : orderedInc R (S∪T) U=orderedInc R S U+orderedInc R T U :=
  Finset.sum_union h

omit [Fintype V] [DecidableEq V] in
private lemma orderedInc_bound (R : SimpleGraph V) [DecidableRel R.Adj] (S T : Finset V)
    {b : ℕ} (h : ∀ x∈S,(T.filter (R.Adj x)).card≤b) : orderedInc R S T≤S.card*b := by
  calc
    _ ≤ ∑ _x∈S,b := Finset.sum_le_sum (fun x hx ↦ by simpa only [Finset.card_filter] using h x hx)
    _ = _ := by simp

omit [Fintype V] in
/-- Old-old extra edges are covered by the terminal path vertices; this
bounds both orientations, including when both endpoints are terminals. -/
private lemma orderedInc_old (R : SimpleGraph V) [DecidableRel R.Adj] (U T : Finset V)
    (htu : T⊆U) (hcover : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T) :
    orderedInc R U U≤2*orderedInc R T U := by
  let W := U \ T
  have hw : W∪T=U := Finset.sdiff_union_of_subset htu
  have hd : Disjoint W T := Finset.sdiff_disjoint
  have row (S) : orderedInc R U S=orderedInc R W S+orderedInc R T S := by
    calc
      _ = orderedInc R (W∪T) S := by rw [hw]
      _ = _ := orderedInc_union R hd S
  have col (S) : orderedInc R S U=orderedInc R S W+orderedInc R S T :=
    (orderedInc_symm R S U).trans ((row S).trans
      (congrArg₂ Nat.add (orderedInc_symm R W S) (orderedInc_symm R T S)))
  have empty : orderedInc R W W=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨hxU,hxN⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyU,hyN⟩ := Finset.mem_sdiff.mp hy
    exact ite_eq_right (fun h ↦ (hcover x hxU y hyU h).elim hxN hyN)
  have h₁ := row U
  have h₂ := col W
  have h₃ := col T
  have h₄ := orderedInc_symm R W T
  omega

/-- Degree-budget interface for the actual omitted-vertex set O, its
complement U, and a terminal cover T of the old-old residual edges.
No division by |O|: this remains informative at |O|=0 and |O|=1. -/
theorem corridor_residual_degree_budget (R : SimpleGraph V) [DecidableRel R.Adj]
    (O U T : Finset V) (hpart : O∪U=univ) (hdis : Disjoint O U) (htu : T⊆U)
    (hcover : ∀ x∈U,∀ y∈U,R.Adj x y → x∈T ∨ y∈T)
    (b c : ℕ) (hO : ∀ z∈O,(U.filter (R.Adj z)).card≤b)
    (hT : ∀ z∈T,(U.filter (R.Adj z)).card≤c) :
    (∑ x,R.degree x)≤O.card*(O.card-1)+2*(O.card*b)+2*(T.card*c) := by
  have row (S) : orderedInc R univ S=orderedInc R O S+orderedInc R U S := by
    calc
      _ = orderedInc R (O∪U) S := by rw [hpart]
      _ = _ := orderedInc_union R hdis S
  have col (S) : orderedInc R S univ=orderedInc R S O+orderedInc R S U :=
    (orderedInc_symm R S univ).trans ((row S).trans
      (congrArg₂ Nat.add (orderedInc_symm R O S) (orderedInc_symm R U S)))
  have self : orderedInc R O O≤O.card*(O.card-1) := by
    apply orderedInc_bound
    intro z hz
    rw [← Finset.card_erase_of_mem hz]
    apply card_le_card
    intro w hw
    obtain ⟨hw,hzw⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨hzw.ne.symm,hw⟩
  have deg : (∑x,R.degree x)=orderedInc R univ univ := by simp only [orderedInc,degree_indicator]
  have a₁ := row univ
  have a₂ := col O
  have a₃ := col U
  have a₄ := orderedInc_symm R O U
  have co := orderedInc_bound R O U hO
  have ct := orderedInc_bound R T U hT
  have oo := orderedInc_old R U T htu hcover
  omega

#print axioms corridorResidual_degree
#print axioms corridor_residual_degree_budget
end KiwiLean.S0007
