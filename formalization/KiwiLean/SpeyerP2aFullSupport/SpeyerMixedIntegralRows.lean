module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedTransverse

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {J : Type*} {n : ℕ}

def anchor {A : Type*} [Zero A] (x : Fin n → A) : Fin (n+1) → A :=
  @Fin.cases n (fun _ => A) 0 x

def integerRows (l r : J → Fin (n+1)) : (Fin n → ℤ) →+ (J → ℤ) where
  toFun x j := anchor x (l j) - anchor x (r j)
  map_zero' := by
    funext j
    have H (i : Fin (n+1)) : anchor (fun _ : Fin n => (0:ℤ)) i = 0 := by
      refine Fin.cases rfl (fun _ => rfl) i
    exact sub_eq_zero.mpr ((H _).trans (H _).symm)
  map_add' x y := by
    funext j
    have H (i : Fin (n+1)) : anchor (x+y) i = anchor x i + anchor y i := by
      refine Fin.cases (by simp [anchor]) (fun _ => rfl) i
    change anchor (x+y) (l j) - anchor (x+y) (r j) =
      (anchor x (l j)-anchor x (r j))+(anchor y (l j)-anchor y (r j))
    rw [H,H]
    abel

theorem floor_diff_integer (a b : ℝ) (k : ℤ) (h : a-b=(k:ℝ)) :
    ⌊a⌋ - ⌊b⌋ = k := by
  have K : a=b+k := by linarith
  rw [K,Int.floor_add_intCast]
  omega

theorem real_rows_to_integer (l r : J → Fin (n+1))
    (h : Function.Bijective (fun (x : Fin n → ℝ) (j : J) => anchor x (l j) - anchor x (r j))) :
    Function.Bijective (integerRows l r) := by
  have C (z : Fin n → ℤ) (j : Fin (n+1)) :
      ((anchor z j : ℤ):ℝ) = anchor (fun i => (z i : ℝ)) j := by
    refine Fin.cases (by norm_num [anchor]) (fun _ => rfl) j
  constructor
  · intro x y he
    have E : (fun i : Fin n => (x i : ℝ)) = fun i => (y i : ℝ) := h.1 (by
      funext j
      have K := congrFun he j
      change anchor x (l j)-anchor x (r j) =
        anchor y (l j)-anchor y (r j) at K
      dsimp only
      rw [←C,←C,←C,←C,←Int.cast_sub,←Int.cast_sub,K])
    funext i
    exact_mod_cast congrFun E i
  · intro g
    obtain ⟨x,hx⟩ := h.2 (fun j => (g j : ℝ))
    let y : Fin n → ℤ := fun i => ⌊x i⌋
    have D (j : Fin (n+1)) : anchor y j=⌊anchor x j⌋ := by
      refine Fin.cases (by norm_num [anchor]) (fun _ => rfl) j
    refine ⟨y,?_⟩
    funext j
    change anchor y (l j)-anchor y (r j) = g j
    rw [D,D]
    exact floor_diff_integer _ _ _ (congrFun hx j)

#print axioms real_rows_to_integer
end KiwiLean.Speyer.Structure.Cells
