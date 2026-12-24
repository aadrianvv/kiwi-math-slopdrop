import KiwiLean.S0007.BestCutCells
import KiwiLean.S0007.HeavyObjective

/-! Stability at an actual pair of heavy-edge fibers of a large graph
whose actual random-walk Kemeny constant attains the comparison level.
No cluster sizes, trees, objective upper bound or best cut are assumed. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- The order-independent certificate used by the true-geodesic argument.
All of the cut and mass assertions concern the *same* edge and fiber labels. -/
def NearmaxCutCertificate (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ) : Prop :=
  let Q := (heavyGraph G h).ConnectedComponent
  let f := clusterMap G h
  let a : Q → ℝ := fun i ↦ activeSize G h i
  let W := pushWeight f (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
  let n : ℝ := Fintype.card V
  let s := ∑ i,a i
  let k := ∑ i : Q,(activeFlag G h i:ℝ)
  let M := volume (ofGraph G hc)
  let K := randomTarget (ofGraph G hc) x
  ∃ (T : SimpleGraph Q) (dT : DecidableRel T.Adj),
    letI := dT
    ∃ (e : Sym2 Q) (α β : Q), T.IsTree ∧ e∈T.edgeFinset ∧
      (T.edgeFinset.card:ℝ)+1=n-s+k ∧ 0≤s ∧ s≤n ∧ 0≤k ∧ h*k≤s ∧
      0<M ∧ M≤n^2 ∧
      (∀ i,0≤a i ∧ 0≤W i ∧ W i≤(a i)^2) ∧
      |s-2*n/3|≤13*q^3 ∧ (32/100:ℝ)*n≤T.edgeFinset.card ∧
      (T.edgeFinset.card:ℝ)≤(34/100:ℝ)*n ∧
      (T.edgeFinset.card:ℝ)*(s^2/8)≤n^3/54+q^10/8 ∧ K≤n^3/54+(41/8:ℝ)*q^10 ∧
      clusterActive G h α ∧ clusterActive G h β ∧
      (clusterFiber G h α).card=a α ∧ (clusterFiber G h β).card=a β ∧
      DenseCutPair q n a W M (rootSide T (f x) e) α β

/-- Effective stability at any admissible threshold: the only substantial
hypothesis on `G` is a lower bound for its genuine random-target objective. -/
theorem actual_best_cut_cells_at_scale (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ)
    (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1)
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x) :
    NearmaxCutCertificate G hc x q h := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let f := clusterMap G h
  let a : Q → ℝ := fun i ↦ activeSize G h i
  let W := pushWeight f (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
  let s := ∑ i,a i
  let M := volume (ofGraph G hc)
  have qp : 0<q := by linarith only [hq]
  have np : 0<(Fintype.card V:ℝ) := by rw [hn]; positivity
  have hh : 0<h := by exact_mod_cast ((sq_pos_of_pos qp).trans_le hH)
  obtain ⟨T,dec,hdata⟩ := actual_tree_cut_witness G hc x h hh
  let : DecidableRel T.Adj := dec
  obtain ⟨hTree,hcount,hs,hsn,hk,hks,hM,hMM,hall,hTot,_,hu,hupper⟩ := hdata
  let u := fun e ↦ massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M
  obtain ⟨snear,tl,tu,tB,Kmax,e,he,egap⟩ := explicit_best_cut_with_budget T.edgeFinset u
    hq hn hH hH' hs hsn hk hks hcount hu hlower hupper
  obtain ⟨α,β,hpair⟩ := dense_cells_of_cut_gap a W (rootSide T (f x) e) hq hn
    (fun i ↦ (hall i).1) (fun i ↦ (hall i).2.1) (fun i ↦ (hall i).2.2) hM hTot snear egap
  have phys (i : Q) (hi : 3329*(Fintype.card V:ℝ)/10000≤a i) :
      clusterActive G h i ∧ (clusterFiber G h i).card=a i := by
    have pos : 0<a i := by linarith only [hi,np]
    by_cases act : clusterActive G h i
    · exact ⟨act,by simp [a,activeSize,act]⟩
    · simp [a,activeSize,act] at pos
  obtain ⟨hα,cα⟩ := phys α hpair.left_size_lower
  obtain ⟨hβ,cβ⟩ := phys β hpair.right_size_lower
  exact ⟨T,dec,e,α,β,hTree,he,hcount,hs,hsn,hk,hks,hM,hMM,hall,snear,tl,tu,tB,Kmax,hα,hβ,cα,cβ,hpair⟩

/-- The literal cutoff `n≥10^40` chooses `q=√√n` and `h=⌈√n⌉`.
In particular no choice of scale, finite-family data, or structural
hypothesis is required from the caller. -/
theorem actual_nearmax_best_cut_cells (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤(Fintype.card V:ℝ))
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x) :
    NearmaxCutCertificate G hc x (Real.sqrt (Real.sqrt (Fintype.card V))) ⌈Real.sqrt (Fintype.card V:ℝ)⌉₊ := by
  let n : ℝ := Fintype.card V
  let h := Real.sqrt n
  let q := Real.sqrt h
  have np : 0≤n := Nat.cast_nonneg _
  have hp : 0≤h := Real.sqrt_nonneg _
  have qp : 0≤q := Real.sqrt_nonneg _
  have h2 : h^2=n := Real.sq_sqrt np
  have q2 : q^2=h := Real.sq_sqrt hp
  have N : n=q^4 := by calc n=h^2 := h2.symm
                            _=(q^2)^2 := congrArg (·^2) q2.symm
                            _=q^4 := by ring
  have hh : 10^20≤h := by
    apply (sq_le_sq₀ (by norm_num) hp).mp
    calc (10^20:ℝ)^2=10^40 := by norm_num
         _≤n := hn
         _=h^2 := h2.symm
  have hq : 10^10≤q := by
    apply (sq_le_sq₀ (by norm_num) qp).mp
    calc (10^10:ℝ)^2=10^20 := by norm_num
         _≤h := hh
         _=q^2 := q2.symm
  exact actual_best_cut_cells_at_scale G hc x q ⌈h⌉₊ hq N
    (by rw [q2]; exact Nat.le_ceil h) (by rw [q2]; exact (Nat.ceil_lt_add_one hp).le) hlower

#print axioms actual_best_cut_cells_at_scale
#print axioms actual_nearmax_best_cut_cells
end
end KiwiLean.S0007
