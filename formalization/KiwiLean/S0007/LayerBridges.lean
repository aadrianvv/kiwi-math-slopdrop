import KiwiLean.S0007.BridgeResistance
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Interval.Finset.Nat

/-! A short level-set proof of the corridor bridge count. No decomposition
into connected components of the exceptional subgraph or span-counting
hypothesis is needed. A single exceptional vertex spoils at most two cuts. -/
open Finset
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma level_separator (G : SimpleGraph V) (ell : V → ℕ)
    (step : ∀ i j, G.Adj i j → ell j ≤ ell i+1)
    (k : ℕ) (a b s t : V)
    (ha : ∀ i, ell i=k → i=a) (hb : ∀ j, ell j=k+1 → j=b)
    (hs : ell s≤k) (ht : k<ell t) : ¬(G.deleteEdges {s(a,b)}).Reachable s t := by
  let H := G.deleteEdges {s(a,b)}
  have close (i j : V) (e : H.Adj i j) (hi : ell i≤k) : ell j≤k := by
    obtain ⟨had,he⟩ := SimpleGraph.deleteEdges_adj.mp e
    by_contra hn
    have hh := step i j had
    have hi' : i=a := ha i (by omega)
    have hj' : j=b := hb j (by omega)
    exact he (by simp [hi',hj'])
  have stay (z) (w : Relation.ReflTransGen H.Adj s z) : ell z≤k := by
    induction w with
    | refl => exact hs
    | tail _ e ih => exact close _ _ e ih
  intro hr
  exact (not_le_of_gt ht) (stay t ((H.reachable_iff_reflTransGen s t).mp hr))

/-- For an integer 1-Lipschitz labeling with endpoints at 0 and D,
assume that away from E each interior layer contains only its corridor
point. Then deleting at least D−2−2|E| distinct edges separates the
endpoints, and effective resistance is at least this large. -/
theorem layers_give_resistance (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (ell : V → ℕ) (step : ∀ i j, G.Adj i j → ell j≤ell i+1)
    (D : ℕ) (p : ℕ → V) (E : Finset V) (s t : V)
    (hs : ell s=0) (ht : ell t=D) (hp : ∀ i≤D, ell (p i)=i)
    (hcover : ∀ v∉E, 0<ell v → ell v<D → v=p (ell v)) :
    ((D-2-2*E.card : ℕ):ℝ) ≤ resistance (ofGraph G hG) s t := by
  classical
  let bad := E.image ell ∪ E.image (fun z ↦ ell z-1)
  let allCuts := Finset.Ico 1 (D-1)
  let good := allCuts \ bad
  have hbad : bad.card≤2*E.card := by
    have h := Finset.card_union_le (E.image ell) (E.image (fun z ↦ ell z-1))
    have h₁ := Finset.card_image_le (s:=E) (f:=ell)
    have h₂ := Finset.card_image_le (s:=E) (f:=fun z ↦ ell z-1)
    dsimp only [bad]; omega
  have hsize : D-2-2*E.card ≤ good.card := by
    have sub : allCuts ⊆ good ∪ bad := by
      intro k hk
      by_cases h : k∈bad
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,h⟩)
    have h₀ := (card_le_card sub).trans (Finset.card_union_le good bad)
    change (Finset.Ico 1 (D-1)).card ≤ _ at h₀
    rw [Nat.card_Ico] at h₀
    omega
  have bounds (k : good) : 1≤k.val ∧ k.val<D-1 :=
    Finset.mem_Ico.mp (Finset.mem_sdiff.mp k.property).1
  let a := fun k : good ↦ p k.val
  let b := fun k : good ↦ p (k.val+1)
  have he (k : good) : ell (a k)=k.val ∧ ell (b k)=k.val+1 := by
    have := bounds k
    exact ⟨hp _ (by omega),hp _ (by omega)⟩
  have hne : Function.Injective (fun k : good ↦ s(a k,b k)) := by
    intro k j hh
    rcases Sym2.eq_iff.mp hh with ⟨h,_⟩|⟨h,h'⟩
    · exact Subtype.ext ((he k).1.symm.trans ((congrArg ell h).trans (he j).1))
    · have h₁ := congrArg ell h; have h₂ := congrArg ell h'
      rw [(he k).1,(he j).2] at h₁
      rw [(he k).2,(he j).1] at h₂
      omega
  have sep (k : good) : ¬(G.deleteEdges {s(a k,b k)}).Reachable s t := by
    have hk := bounds k
    have hnot := (Finset.mem_sdiff.mp k.property).2
    apply level_separator G ell step k.val (a k) (b k) s t
    · intro z hz
      have hzE : z∉E := fun h ↦ hnot <| Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,h,hz⟩)
      simpa only [a,hz] using hcover z hzE (by omega) (by omega)
    · intro z hz
      have hzE : z∉E := fun h ↦ hnot <| Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨z,h,by omega⟩)
      simpa only [b,hz] using hcover z hzE (by omega) (by omega)
    · omega
    · omega
  have hl := separated_by_many_edges G hG s t a b hne sep
  rw [Fintype.card_coe] at hl
  exact (by exact_mod_cast hsize : ((D-2-2*E.card:ℕ):ℝ) ≤ good.card).trans hl

/-- Specialization with no labeling or bridge hypotheses: a *shortest*
cluster-to-cluster walk, and E covering all other vertices, suffice. -/
theorem resistance_of_shortest_cluster_corridor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (A B E : Finset V) (a b s t : V)
    (w : G.Walk a b) (ha : a∈A) (hb : b∈B) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ i∈A, ∀ j∈B, w.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤w.length, v=w.getVert i) :
    ((w.length-2-2*E.card:ℕ):ℝ) ≤ resistance (ofGraph G hG) s t := by
  classical
  let d := fun v ↦ A.inf' ⟨a,ha⟩ (fun u ↦ G.dist u v)
  let ell := fun v ↦ min w.length (d v)
  have exists_min (v : V) : ∃ u∈A, d v=G.dist u v :=
    Finset.exists_mem_eq_inf' ⟨a,ha⟩ (fun u ↦ G.dist u v)
  have d_le (v u : V) (hu : u∈A) : d v≤G.dist u v :=
    Finset.inf'_le (fun u ↦ G.dist u v) hu
  have levelA (v) (hv : v∈A) : ell v=0 := by
    have h := d_le v v hv
    rw [G.dist_self] at h
    dsimp only [ell]; omega
  have levelB (v) (hv : v∈B) : ell v=w.length := by
    obtain ⟨u,hu,he⟩ := exists_min v
    apply min_eq_left
    rw [he]
    exact hmin u hu v hv
  have step (i j) (had : G.Adj i j) : ell j≤ell i+1 := by
    obtain ⟨u,hu,he⟩ := exists_min i
    have htri := had.reachable.dist_triangle_right u
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr had] at htri
    have hle := d_le j u hu
    dsimp only [ell]; omega
  have path (i : ℕ) (hi : i≤w.length) : ell (w.getVert i)=i := by
    let x := w.getVert i
    have h₁ := d_le x a ha
    have hau := G.dist_le (w.take i)
    have hxb := G.dist_le (w.drop i)
    rw [SimpleGraph.Walk.take_length] at hau
    rw [SimpleGraph.Walk.drop_length] at hxb
    obtain ⟨u,hu,he⟩ := exists_min x
    have hlo := hmin u hu b hb
    have htri := hG.dist_triangle (u:=u) (v:=x) (w:=b)
    change min w.length (d x)=i
    change G.dist a x≤_ at hau
    change G.dist x b≤_ at hxb
    omega
  apply layers_give_resistance G hG ell step w.length w.getVert E s t (levelA s hs) (levelB t ht) path
  intro v hv hpos hlt
  rcases hcover v with hva|hvb|hvE|⟨i,hi,he⟩
  · have := levelA v hva; omega
  · have := levelB v hvb; omega
  · exact (hv hvE).elim
  · subst v; rw [path i hi]

#print axioms resistance_of_shortest_cluster_corridor
end KiwiLean.S0007.Electrical
