module

public import KiwiLean.SpeyerP2bcSupport.EulerChart

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

/-- Min-combinations with at least one zero shift preserve a normalized area. -/
def TropicalClosed {n : ℕ} (S : Set (XSpace n)) : Prop :=
  ∀ p∈S, ∀ q∈S, ∀ a b : ℝ, min a b=0 → (fun i=>min (p i+a) (q i+b))∈S

theorem TropicalClosed.tail {n : ℕ} {S : Set (XSpace (n+1))} (h : TropicalClosed S) :
    TropicalClosed (axisTail n '' S) := by
  rintro p ⟨p',hp,rfl⟩ q ⟨q',hq,rfl⟩ a b hab
  exact ⟨_,h p' hp q' hq a b hab,rfl⟩

theorem tropicalClosed_fiber_interval {n : ℕ} {S : Set (XSpace (n+1))}
    (h : TropicalClosed S) (y : XSpace n) :
    OrdConnected {t : ℝ | Fin.cons t y∈S} := by
  refine ⟨?_⟩
  intro a ha b hb t ht
  have H := h _ ha _ hb (t-a) 0 (min_eq_right (sub_nonneg.mpr ht.1))
  have eq : (fun i : Fin (n+1)=>min ((Fin.cons (α:=fun _=>ℝ) a y) i+(t-a)) ((Fin.cons (α:=fun _=>ℝ) b y) i+0)) = Fin.cons t y := by
    funext j
    refine Fin.cases ?_ (fun i=>?_) j
    · simp [min_eq_left ht.2]
    · simp [min_eq_right (show y i≤y i+(t-a) by linarith [ht.1])]
  change Fin.cons t y∈S
  exact eq ▸ H

theorem euler_closed_interval_relation {I : Type*} [Fintype I] (P : I→OpenLinePiece) (c : I→ℚ)
    (a b : ℝ) (ab : a≤b) (H : ∀ t, ∑ i,c i*indicator (P i).carrier t = indicator (Icc a b) t) :
    ∑ i,c i*(P i).euler=1 := by
  classical
  by_cases hab : a=b
  · subst b
    let Q : Option I→OpenLinePiece := fun o=>o.elim (.point a) P
    let d : Option I→ℚ := fun o=>o.elim (-1) c
    have H' (t : ℝ) : ∑ i,d i*indicator (Q i).carrier t=0 := by
      rw [Fintype.sum_option]
      change -1*indicator {a} t + (∑ i,c i*indicator (P i).carrier t)=0
      rw [H,Icc_self]
      ring
    have W := open_line_euler_relation Q d H'
    rw [Fintype.sum_option] at W
    change -1*1+(∑ i,c i*(P i).euler)=0 at W
    linarith
  · have hlt : a<b := lt_of_le_of_ne ab hab
    let Q : Sum I (Fin 3) → OpenLinePiece :=
      Sum.elim P (![.point a,.interval a b hlt,.point b])
    let d : Sum I (Fin 3) → ℚ := Sum.elim c (fun _=>-1)
    have H' (t : ℝ) : ∑ i,d i*indicator (Q i).carrier t=0 := by
      rw [Fintype.sum_sum_type]
      change (∑ i,c i*indicator (P i).carrier t) + _ = 0
      rw [H,Fin.sum_univ_three]
      change indicator (Icc a b) t + (-1*indicator {a} t + -1*indicator (Ioo a b) t + -1*indicator {b} t)=0
      by_cases h₁ : t=a
      · subst t
        simp [indicator,hab,ab]
      by_cases h₂ : t=b
      · subst t
        simp [indicator,Ne.symm hab,ab]
      have hiff : t∈Icc a b ↔ t∈Ioo a b :=
        ⟨fun h=>⟨lt_of_le_of_ne h.1 (Ne.symm h₁),lt_of_le_of_ne h.2 h₂⟩,fun h=>⟨h.1.le,h.2.le⟩⟩
      by_cases hh : t∈Ioo a b <;> simp [indicator,h₁,h₂,hiff,hh]
    have W := open_line_euler_relation Q d H'
    rw [Fintype.sum_sum_type,Fin.sum_univ_three] at W
    change (∑ i,c i*(P i).euler) + (-1*1 + -1*(-1) + -1*1)=0 at W
    linarith

#print axioms euler_closed_interval_relation
end KiwiLean.Speyer.Structure.Cells
