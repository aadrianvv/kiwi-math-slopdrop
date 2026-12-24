import KiwiLean.R398.PeelInvariant

/-!
# The two domains needed for a boundary splice

Only the component containing zero is kept. Each discarded component
can escape to the old exterior without crossing the removed site:
maximize the horizontal distance from it in the component. This
proves that adjoining the one site back also leaves no holes.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Cardy
noncomputable section

def rejoin (V : Set Site) (p : Site) := insert p (keep V p)

theorem kept_sub {V : Set Site} {p : Site} : keep V p ⊆ V := fun _ h => (keep_mem h).1

theorem rejoin_sub {V : Set Site} {p : Site} (hp : p ∈ V) : rejoin V p ⊆ V :=
  insert_subset hp kept_sub

theorem reach_removed {V : Set Site} {p : Site} (D : Domain V)
    (hp : p ∈ V) (ne : (0:Site) ≠ p) : ∃ x ∈ keep V p, adjacent x p := by
  have step {z : Site} (w : Walk V 0 z) :
      z ∈ keep V p ∨ ∃ x ∈ keep V p, adjacent x p := by
    obtain ⟨start,path⟩ := w
    induction path with
    | refl => exact Or.inl (Walk.refl ⟨start,ne⟩)
    | @tail x y _ e ih =>
      rcases ih with ok|done
      · rcases eq_or_ne y p with rfl|off
        · exact Or.inr ⟨x,ok,e.1⟩
        · exact Or.inl (keep_adjacent ok e.1 e.2 off)
      · exact Or.inr done
  exact (step (D.2.2.1 p hp)).resolve_left fun h => (keep_mem h).2 rfl

theorem farther (p y : Site) :
    ∃ z, adjacent y z ∧ |y.1-p.1| < |z.1-p.1| := by
  rcases le_total p.1 y.1 with h|h
  · exact ⟨(y.1+1,y.2),by simp [adjacent],by simp only;rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)];omega⟩
  · exact ⟨(y.1-1,y.2),by simp [adjacent],by simp only;rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)];omega⟩

theorem rejoin_escape {V : Set Site} {p x : Site} (fin : V.Finite)
    (outside : x ∉ rejoin V p) : ∃ y ∉ V, Walk (rejoin V p)ᶜ x y := by
  classical
  by_cases hx : x ∈ V
  · let S := {y | y ∈ V ∧ Walk (rejoin V p)ᶜ x y}
    have fs : S.Finite := fin.subset fun _ h => h.1
    have mem : x ∈ S := ⟨hx,Walk.refl outside⟩
    obtain ⟨y,hy,maximal⟩ := Finset.exists_max_image fs.toFinset
      (fun z => |z.1-p.1|) ⟨x,fs.mem_toFinset.mpr mem⟩
    obtain ⟨inV,path⟩ := fs.mem_toFinset.mp hy
    obtain ⟨z,e,gt⟩ := farther p y
    have yp : y ≠ p := fun eq => path.target_mem (Or.inl eq)
    have zp : z ≠ p := by rintro rfl;rw [sub_self,abs_zero] at gt; exact gt.not_ge (abs_nonneg _)
    have out : z ∉ rejoin V p := by
      rintro (eq|keep)
      · exact zp eq
      · exact path.target_mem (Or.inr (keep_adjacent keep (adjacent_symm e) inV yp))
    have longer := path.tail e out
    exact ⟨z,fun hz => gt.not_ge (maximal z (fs.mem_toFinset.mpr ⟨hz,longer⟩)),longer⟩
  · exact ⟨x,hx,Walk.refl outside⟩

theorem rejoin_domain {V : Set Site} {p : Site} (D : Domain V) (hp : p ∈ V)
    (ne : (0:Site) ≠ p) : Domain (rejoin V p) := by
  have sub := rejoin_sub hp
  have included : keep V p ⊆ rejoin V p := subset_insert _ _
  refine ⟨D.1.subset sub,included (Walk.refl ⟨D.2.1,ne⟩),?_,?_⟩
  · rintro x (rfl|ok)
    · obtain ⟨y,hy,adj⟩ := reach_removed D hp ne
      exact ((keep_paths hy).mono included).tail adj (Or.inl rfl)
    · exact (keep_paths ok).mono included
  · intro x outside R
    obtain ⟨y,off,w⟩ := rejoin_escape D.1 outside
    obtain ⟨z,path,far⟩ := D.2.2.2 y off R
    exact ⟨z,w.trans (path.mono (compl_subset_compl.mpr sub)),far⟩

theorem kept_domain {V : Set Site} {p : Site} (D : Domain V) (hp : p ∈ V)
    (ne : (0:Site) ≠ p) (boundary : ∃ y ∉ V, adjacent p y) : Domain (keep V p) := by
  refine ⟨D.1.subset kept_sub,Walk.refl ⟨D.2.1,ne⟩,fun _ h => keep_paths h,?_⟩
  intro x out R
  rcases eq_or_ne x p with rfl|off
  · obtain ⟨y,hy,adj⟩ := boundary
    obtain ⟨z,w,far⟩ := D.2.2.2 y hy R
    exact ⟨z,((Walk.refl (U := (keep V x)ᶜ) out).tail adj (fun h => hy (kept_sub h))).trans
      (w.mono (compl_subset_compl.mpr kept_sub)),far⟩
  · obtain ⟨z,w,far⟩ := (rejoin_domain D hp ne).2.2.2 x (fun h => h.elim off out) R
    exact ⟨z,w.mono (compl_subset_compl.mpr (subset_insert _ _)),far⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
