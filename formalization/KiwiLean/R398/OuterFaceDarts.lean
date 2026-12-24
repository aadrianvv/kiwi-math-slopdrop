import KiwiLean.R404.TriangularOuterFaceBridge

/-! Discrete signed ray counts in the literal triangular dual.
The three edge jumps are proved by adjacent-step arithmetic and
telescoping on an arbitrary closed lattice walk. This is the basic
separation input for an independent outer-face construction. -/

namespace KiwiLean.R404.Triangular

open Set Relation
open scoped Classical
noncomputable section

/-- A closed walk, not necessarily a simple cycle. -/
structure DartLoop where
  length : ℕ
  vertex : Fin (length+1) → Site
  closes : vertex (Fin.last length) = vertex 0
  next : ∀ i : Fin length, adjacent (vertex i.castSucc) (vertex i.succ)

namespace DartLoop

def mark (p : Prop) : ℤ := if p then 1 else 0

def directedFlux (a b x y : Site) : ℤ :=
  mark (x=a ∧ y=b) - mark (y=a ∧ x=b)

def flux (D : DartLoop) (a b : Site) : ℤ :=
  ∑ i : Fin D.length, directedFlux a b (D.vertex i.castSucc) (D.vertex i.succ)

def rise (j : ℤ) (x y : Site) : Prop := x.2 = j ∧ y.2 = j+1

def lowerRay (a b : ℤ) (x y : Site) : ℤ :=
  mark (rise b x y ∧ x.1 ≤ a) - mark (rise b y x ∧ y.1 ≤ a)

def upperRay (a b : ℤ) (x y : Site) : ℤ :=
  mark (rise b x y ∧ y.1 ≤ a) - mark (rise b y x ∧ x.1 ≤ a)

def lowerWinding (D : DartLoop) (a b : ℤ) : ℤ :=
  ∑ i : Fin D.length, lowerRay a b (D.vertex i.castSucc) (D.vertex i.succ)

def upperWinding (D : DartLoop) (a b : ℤ) : ℤ :=
  ∑ i : Fin D.length, upperRay a b (D.vertex i.castSucc) (D.vertex i.succ)

def cut (a b : ℤ) (x : Site) : ℤ := mark (x.1 ≤ a ∧ x.2 = b)

private theorem edge_steps {x y : Site} (h : adjacent x y) :
    (y.1=x.1+1 ∧ y.2=x.2) ∨ (y.1=x.1-1 ∧ y.2=x.2) ∨
    (y.1=x.1 ∧ y.2=x.2+1) ∨ (y.1=x.1 ∧ y.2=x.2-1) ∨
    (y.1=x.1-1 ∧ y.2=x.2+1) ∨ (y.1=x.1+1 ∧ y.2=x.2-1) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rcases abs_choice (y.1-x.1) with h|h
    · exact Or.inl ⟨by omega,h₂⟩
    · exact Or.inr (Or.inl ⟨by omega,h₂⟩)
  · rcases abs_choice (y.2-x.2) with h|h
    · exact Or.inr (Or.inr (Or.inl ⟨h₁,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h₁,by omega⟩)))
  · rcases abs_choice (y.1-x.1) with h|h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))))

private theorem mark_sub {p q : Prop} (h : q → p) :
    mark p - mark q = mark (p ∧ ¬ q) := by
  by_cases hq : q
  · simp [mark,hq,h hq]
  · by_cases hp : p <;> simp [mark,hp,hq]

private theorem rise_horizontal_bounds {x y : Site} (h : adjacent x y) {b : ℤ}
    (hr : rise b x y) : y.1 ≤ x.1 ∧ x.1 ≤ y.1+1 := by
  obtain ⟨hb,hb'⟩ := hr
  rcases edge_steps h with d|d|d|d|d|d <;> omega

private theorem diag_mark {x y : Site} (h : adjacent x y) (a b : ℤ) :
    mark (rise b x y ∧ y.1≤a) - mark (rise b x y ∧ x.1≤a) =
      mark (x = (a+1,b) ∧ y = (a,b+1)) := by
  rw [mark_sub (fun h => ⟨h.1,(rise_horizontal_bounds (b := b) ‹adjacent x y› h.1).1.trans h.2⟩)]
  congr 1
  apply propext
  simp only [Prod.ext_iff,rise]
  constructor
  · intro ⟨⟨⟨hb,hb'⟩,ha⟩,hn⟩
    have hh := rise_horizontal_bounds h (show rise b x y from ⟨hb,hb'⟩)
    have hh' : ¬ x.1≤a := fun j => hn ⟨⟨hb,hb'⟩,j⟩
    exact ⟨⟨by omega,hb⟩,⟨by omega,hb'⟩⟩
  · intro ⟨⟨ha,hb⟩,⟨ha',hb'⟩⟩
    exact ⟨⟨⟨hb,hb'⟩,ha'.le⟩,fun j => by omega⟩

private theorem vert_mark {x y : Site} (h : adjacent x y) (a b : ℤ) :
    mark (rise b x y ∧ x.1≤a) - mark (rise b x y ∧ y.1≤a-1) =
      mark (x = (a,b) ∧ y = (a,b+1)) := by
  rw [mark_sub (fun h => ⟨h.1,by
    have hh := (rise_horizontal_bounds (b := b) ‹adjacent x y› h.1).2
    omega⟩)]
  congr 1
  apply propext
  simp only [Prod.ext_iff,rise]
  constructor
  · intro ⟨⟨⟨hb,hb'⟩,ha⟩,hn⟩
    have hh := rise_horizontal_bounds h (show rise b x y from ⟨hb,hb'⟩)
    have hh' : ¬ y.1≤a-1 := fun j => hn ⟨⟨hb,hb'⟩,j⟩
    exact ⟨⟨by omega,hb⟩,⟨by omega,hb'⟩⟩
  · intro ⟨⟨ha,hb⟩,⟨ha',hb'⟩⟩
    exact ⟨⟨⟨hb,hb'⟩,ha.le⟩,fun j => by omega⟩

private theorem ray_diagonal {x y : Site} (h : adjacent x y) (a b : ℤ) :
    upperRay a b x y - lowerRay a b x y = directedFlux (a+1,b) (a,b+1) x y := by
  have hf := diag_mark h a b
  have hr := diag_mark (adjacent_symm h) a b
  unfold upperRay lowerRay directedFlux
  linarith

private theorem ray_vertical {x y : Site} (h : adjacent x y) (a b : ℤ) :
    lowerRay a b x y - upperRay (a-1) b x y = directedFlux (a,b) (a,b+1) x y := by
  have hf := vert_mark h a b
  have hr := vert_mark (adjacent_symm h) a b
  unfold upperRay lowerRay directedFlux
  linarith

private theorem horiz_mark {x y : Site} (a b : ℤ) (hx : y.1 = x.1+1) (hy : y.2=x.2) :
    cut a b x - cut a b y = directedFlux (a,b) (a+1,b) x y := by
  have hh : mark (y=(a,b) ∧ x=(a+1,b)) = 0 := by
    unfold mark
    apply ite_eq_right
    intro ⟨h₁,h₂⟩
    simp [h₁,h₂] at hx
    omega
  unfold directedFlux
  rw [hh,sub_zero]
  change mark (x.1≤a ∧ x.2=b) - mark (y.1≤a ∧ y.2=b) =
      mark (x=(a,b) ∧ y=(a+1,b))
  rw [mark_sub (fun h => ⟨by omega,by omega⟩)]
  congr 1
  apply propext
  simp only [Prod.ext_iff]
  constructor
  · intro ⟨⟨h₁,h₂⟩,hn⟩
    have hh : ¬y.1≤a := fun he => hn ⟨he,hy.trans h₂⟩
    exact ⟨⟨by omega,h₂⟩,⟨by omega,hy.trans h₂⟩⟩
  · intro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    exact ⟨⟨h₁.le,h₂⟩,fun j => by omega⟩

private theorem ray_horizontal_inc {x y : Site} (a b : ℤ)
    (hy : y.2=x.2+1) :
    lowerRay a b x y - upperRay a (b-1) x y =
      cut a b x - cut a b y - directedFlux (a,b) (a+1,b) x y := by
  have h₁ : rise b x y ↔ x.2=b := by unfold rise; omega
  have h₂ : rise (b-1) x y ↔ y.2=b := by unfold rise; omega
  have h₃ : ¬rise b y x := by unfold rise; omega
  have h₄ : ¬rise (b-1) y x := by unfold rise; omega
  have h₅ : ¬ (x=(a,b) ∧ y=(a+1,b)) := by simp only [Prod.ext_iff]; omega
  have h₆ : ¬ (y=(a,b) ∧ x=(a+1,b)) := by simp only [Prod.ext_iff]; omega
  have zf : mark False = 0 := by simp [mark]
  simp only [lowerRay,upperRay,directedFlux,cut,h₁,h₂,h₃,h₄,h₅,h₆,false_and,zf,sub_zero]
  rw [@and_comm (x.2=b),@and_comm (y.2=b)]

private theorem ray_horizontal_flat {x y : Site} (a b : ℤ)
    (hx : y.1 = x.1+1) (hy : y.2=x.2) :
    lowerRay a b x y - upperRay a (b-1) x y =
      cut a b x - cut a b y - directedFlux (a,b) (a+1,b) x y := by
  have hn {j : ℤ} : ¬rise j x y := by unfold rise; omega
  have hm {j : ℤ} : ¬rise j y x := by unfold rise; omega
  rw [horiz_mark a b hx hy]
  simp [lowerRay,upperRay,mark,hn,hm]

private theorem ray_horizontal_swap {x y : Site} (a b : ℤ)
    (hf : lowerRay a b y x - upperRay a (b-1) y x =
      cut a b y - cut a b x - directedFlux (a,b) (a+1,b) y x) :
    lowerRay a b x y - upperRay a (b-1) x y =
      cut a b x - cut a b y - directedFlux (a,b) (a+1,b) x y := by
  unfold lowerRay upperRay directedFlux at hf ⊢
  linarith

private theorem ray_horizontal {x y : Site} (h : adjacent x y) (a b : ℤ) :
    lowerRay a b x y - upperRay a (b-1) x y =
      cut a b x - cut a b y - directedFlux (a,b) (a+1,b) x y := by
  rcases edge_steps h with d|d|d|d|d|d
  · exact ray_horizontal_flat a b d.1 d.2
  · exact ray_horizontal_swap a b (ray_horizontal_flat a b (by omega : x.1=y.1+1) d.2.symm)
  · exact ray_horizontal_inc a b d.2
  · exact ray_horizontal_swap a b (ray_horizontal_inc a b (by omega : x.2=y.2+1))
  · exact ray_horizontal_inc a b d.2
  · exact ray_horizontal_swap a b (ray_horizontal_inc a b (by omega : x.2=y.2+1))

theorem winding_jump_diagonal (D : DartLoop) (a b : ℤ) :
    D.upperWinding a b - D.lowerWinding a b = D.flux (a+1,b) (a,b+1) := by
  unfold upperWinding lowerWinding flux
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => ray_diagonal (D.next i) a b

theorem winding_jump_vertical (D : DartLoop) (a b : ℤ) :
    D.lowerWinding a b - D.upperWinding (a-1) b = D.flux (a,b) (a,b+1) := by
  unfold upperWinding lowerWinding flux
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => ray_vertical (D.next i) a b

theorem winding_jump_horizontal (D : DartLoop) (a b : ℤ) :
    D.lowerWinding a b - D.upperWinding a (b-1) = - D.flux (a,b) (a+1,b) := by
  have ht : ∑ i : Fin D.length, (cut a b (D.vertex i.castSucc) - cut a b (D.vertex i.succ)) = 0 := by
    let f : Fin (D.length+1) → ℤ := fun i => cut a b (D.vertex i)
    have h₁ := Fin.sum_univ_succ f
    have h₂ := Fin.sum_univ_castSucc f
    have he : f (Fin.last D.length) = f 0 := congrArg (cut a b) D.closes
    change ∑ i : Fin D.length, (f i.castSucc - f i.succ) = 0
    rw [Finset.sum_sub_distrib]
    linarith
  unfold upperWinding lowerWinding flux
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i : Fin D.length, (cut a b (D.vertex i.castSucc) - cut a b (D.vertex i.succ) -
        directedFlux (a,b) (a+1,b) (D.vertex i.castSucc) (D.vertex i.succ)) :=
      Finset.sum_congr rfl fun i _ => ray_horizontal (D.next i) a b
    _ = _ := by rw [Finset.sum_sub_distrib,ht,zero_sub]

theorem flux_eq_zero_of_absent {D : DartLoop} {V : Set Site}
    (hv : ∀ i, D.vertex i ∈ V) {a b : Site} (h : ¬ (a ∈ V ∧ b ∈ V)) : D.flux a b = 0 := by
  unfold flux
  apply Finset.sum_eq_zero
  intro i _
  unfold directedFlux
  have h₁ : ¬ (D.vertex i.castSucc=a ∧ D.vertex i.succ=b) := fun hp =>
    h ⟨hp.1 ▸ hv i.castSucc,hp.2 ▸ hv i.succ⟩
  have h₂ : ¬ (D.vertex i.succ=a ∧ D.vertex i.castSucc=b) := fun hp =>
    h ⟨hp.1 ▸ hv i.succ,hp.2 ▸ hv i.castSucc⟩
  simp [mark,h₁,h₂]

end DartLoop

/-- The two triangular cells of each unit square. -/
inductive PlaneCell
  | lower (x y : ℤ)
  | upper (x y : ℤ)
deriving DecidableEq

namespace PlaneCell

def winding (D : DartLoop) : PlaneCell → ℤ
  | lower a b => D.lowerWinding a b
  | upper a b => D.upperWinding a b

/-- Oriented lower-to-upper dual-neighbor pairs, with the actual
endpoints of the intervening primal lattice edge. -/
inductive EdgeBetween : PlaneCell → PlaneCell → Site → Site → Prop
  | diagonal (a b : ℤ) : EdgeBetween (lower a b) (upper a b) (a+1,b) (a,b+1)
  | vertical (a b : ℤ) : EdgeBetween (lower a b) (upper (a-1) b) (a,b) (a,b+1)
  | horizontal (a b : ℤ) : EdgeBetween (lower a b) (upper a (b-1)) (a,b) (a+1,b)

def passable (V : Set Site) (C D : PlaneCell) : Prop :=
  ∃ a b : Site, (EdgeBetween C D a b ∨ EdgeBetween D C a b) ∧ ¬ (a ∈ V ∧ b ∈ V)

theorem winding_eq_of_passable {V : Set Site} {C D : PlaneCell}
    {L : DartLoop} (h : passable V C D) (hv : ∀ i, L.vertex i ∈ V) : winding L C = winding L D := by
  obtain ⟨a,b,hCD,hab⟩ := h
  have hz := DartLoop.flux_eq_zero_of_absent hv hab
  rcases hCD with e|e
  · cases e with
    | diagonal a b => simp only [winding]; linarith [L.winding_jump_diagonal a b]
    | vertical a b => simp only [winding]; linarith [L.winding_jump_vertical a b]
    | horizontal a b => simp only [winding]; linarith [L.winding_jump_horizontal a b]
  · cases e with
    | diagonal a b => simp only [winding]; linarith [L.winding_jump_diagonal a b]
    | vertical a b => simp only [winding]; linarith [L.winding_jump_vertical a b]
    | horizontal a b => simp only [winding]; linarith [L.winding_jump_horizontal a b]

theorem winding_eq_of_dual_walk {V : Set Site} {C D : PlaneCell}
    {L : DartLoop} (h : ReflTransGen (passable V) C D) (hv : ∀ i, L.vertex i ∈ V) :
    winding L C = winding L D := by
  induction h with
  | refl => rfl
  | tail h e ih => exact ih.trans (winding_eq_of_passable e hv)

end PlaneCell

end
end KiwiLean.R404.Triangular
