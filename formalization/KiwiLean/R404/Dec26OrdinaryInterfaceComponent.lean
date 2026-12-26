
import KiwiLean.R404.Dec26OrdinaryInterfaceTurns

/-! Continuation of an oriented honeycomb interface stays on the same
actual right-hand red cluster (possibly moving to a neighbouring red
site) and is injective. This is not a statement about winding in a
smoothed continuum boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open scoped Matrix

private theorem slot_unique : ∀ (c : Fin 3 → Bool) (i j : Fin 3),
    c (leftIndex i) = false → c (rightIndex i) = true →
    c (leftIndex j) = false → c (rightIndex j) = true → i = j := by
  have H : ∀ a b d : Bool, ∀ i j : Fin 3, let c : Fin 3 → Bool := ![a,b,d];
      c (leftIndex i)=false → c (rightIndex i)=true → c (leftIndex j)=false → c (rightIndex j)=true → i=j := by decide
  intro c i j
  have eq : ![c 0,c 1,c 2]=c := by funext k;fin_cases k <;>rfl
  simpa only [eq] using H (c 0) (c 1) (c 2) i j

theorem same_first {w : Config} {e h : Step} (he : oriented w e) (hh : oriented w h)
    (same : first e = first h) : e = h := by
  let t := first e
  have E : outEdge t e.1.2 = e := outEdge_first e
  have H : outEdge t h.1.2 = h := by dsimp [t];rw [same];exact outEdge_first h
  have read (k : Fin 3) : oriented w (outEdge t k) ↔
      w (corner t (leftIndex k)) = false ∧ w (corner t (rightIndex k)) = true := by
    simp only [oriented,(out_faces t k).1,(out_faces t k).2]
  have ce := (read _).mp (E.symm ▸ he)
  have ch := (read _).mp (H.symm ▸ hh)
  exact inj_tri_dir same (slot_unique (fun i => w (corner t i)) _ _ ce.1 ce.2 ch.1 ch.2)

theorem same_last {w : Config} {e h : Step} (he : oriented w e) (hh : oriented w h)
    (same : last e = last h) : e = h := by
  have E : oriented (KiwiLean.R398.flipColors w) (reverse e) :=
    (oriented_flip _ _).mpr (by simpa only [reverse_reverse] using he)
  have H : oriented (KiwiLean.R398.flipColors w) (reverse h) :=
    (oriented_flip _ _).mpr (by simpa only [reverse_reverse] using hh)
  simpa only [reverse_reverse] using congrArg reverse (same_first E H same)

theorem corner_contact (t : Tri) (i j : Fin 3) :
    corner t i = corner t j ∨ adjacent (corner t i) (corner t j) := by
  rcases t with ⟨⟨a,b⟩,s⟩
  cases s <;> fin_cases i <;> fin_cases j <;>
    simp [corner,east,north,adjacent,add_comm,add_left_comm]

theorem same_red_component {w : Config} {e h : Step} (he : oriented w e) (hh : oriented w h)
    (meet : last e = first h) : Walk (openSites w) (rightSite e) (rightSite h) := by
  have L := (out_faces (first (reverse e)) (reverse e).1.2).1
  have R := (out_faces (first h) h.1.2).2
  rw [outEdge_first] at L R
  change rightSite e = corner (last e) (leftIndex (reverse e).1.2) at L
  rw [←meet] at R
  have c := corner_contact (last e) (leftIndex (reverse e).1.2) (rightIndex h.1.2)
  rw [← L,← R] at c
  have start : Walk (openSites w) (rightSite e) (rightSite e) := Walk.refl he.2
  exact c.elim (fun eq => eq ▸ start) (fun adj => start.tail adj hh.2)

theorem active_of_right {C : Set Site} {e : Step} (inside : rightSite e ∈ C) : Active C e.1 := by
  rcases e with ⟨m,b⟩
  cases b <;> by_cases i : m.2=1 <;> simp only [rightSite,leftSite,reverse,Bool.not_false,Bool.not_true,i,ite_true,ite_false] at inside <;> first | exact Or.inl inside | exact Or.inr inside

#print axioms same_red_component
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end
