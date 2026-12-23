import KiwiLean.S0012.Visibility

/-! A coordinate-free interpretation of a plane presentation. Local
permutations may independently relabel the children of every vertex. An
isomorphism has requirements only on legal vertices; illegal entries of
the entire Ulam table need not agree at all. -/
namespace KiwiLean.S0012
open Set
noncomputable section

abbrev Reindex := Address → Equiv.Perm ℕ

def shiftReindex (φ : Reindex) (i : ℕ) : Reindex := fun w => φ (i::w)

def rename (φ : Reindex) : Address → Address
  | [] => []
  | i::w => φ [] i :: rename (shiftReindex φ i) w

@[simp] theorem length_rename (φ : Reindex) (w : Address) : (rename φ w).length=w.length := by
  induction w generalizing φ with
  | nil => rfl
  | cons i w ih => simp [rename,ih]

theorem rename_surjective (φ : Reindex) : Function.Surjective (rename φ) := by
  intro w
  induction w generalizing φ with
  | nil => exact ⟨[],rfl⟩
  | cons j w ih =>
    let i := (φ []).symm j
    obtain ⟨u,hu⟩ := ih (shiftReindex φ i)
    exact ⟨i::u,by simp [rename,i,hu]⟩

theorem rename_injective (φ : Reindex) : Function.Injective (rename φ) := by
  intro u v h
  induction u generalizing v φ with
  | nil => cases v <;> simp_all [rename]
  | cons i u ih =>
    cases v with
    | nil => simp [rename] at h
    | cons j v =>
      have hh := List.cons.inj h
      have he : i=j := (φ []).injective hh.1
      subst j; exact congrArg (List.cons i) (ih (shiftReindex φ i) hh.2)

/-- All rooted isomorphisms of locally finite unordered trees lift (by
extension on the unused indices) to such systems of local permutations. -/
def PresentsIso (φ : Reindex) (T U : Tree) : Prop := ∀ w, Legal T w →
  T w = U (rename φ w) ∧ ∀ i, i<T w ↔ φ w i < U (rename φ w)

theorem root_eq_of_iso {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) : T [] = U [] :=
  (h [] trivial).1

theorem shiftReindex_iso {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (i : ℕ) (hi : i<T []) :
    PresentsIso (shiftReindex φ i) (below T [i]) (below U [φ [] i]) :=
  fun w hw => h (i::w) ⟨hi,hw⟩

theorem legal_rename {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (w : Address) :
    Legal T w ↔ Legal U (rename φ w) := by
  induction w generalizing T U φ with
  | nil => simp [rename]
  | cons i w ih =>
    simp only [legal_cons,rename]
    have he := (h [] trivial).2 i
    exact ⟨fun ⟨hi,hw⟩ => ⟨he.mp hi,(ih (shiftReindex_iso h i hi)).mp hw⟩,
      fun ⟨hi,hw⟩ => ⟨he.mpr hi,(ih (shiftReindex_iso h i (he.mpr hi))).mpr hw⟩⟩

theorem way_rename (B D : ℕ) {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) (w : Address) :
    way B D T w ↔ way B D U (rename φ w) := by
  induction w generalizing T U φ with
  | nil => simp [way,rename,root_eq_of_iso h]
  | cons i w ih =>
    simp only [way,rename]
    have he := (h [] trivial).2 i
    have hd := root_eq_of_iso h
    exact ⟨fun ⟨hi,hb,hw⟩ => ⟨he.mp hi,hd ▸ hb,(ih (shiftReindex_iso h i hi)).mp hw⟩,
      fun ⟨hi,hb,hw⟩ => ⟨he.mpr hi,hd.symm ▸ hb,(ih (shiftReindex_iso h i (he.mpr hi))).mpr hw⟩⟩

theorem Schedule.visible_iso (s : Schedule) (n : ℕ) {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) :
    s.Visible T n ↔ s.Visible U n := by
  constructor
  · rintro ⟨w,hw,hv⟩; exact ⟨rename φ w,by simpa using hw,(way_rename _ _ h w).mp hv⟩
  · rintro ⟨v,hv,hw⟩; obtain ⟨w,rfl⟩ := rename_surjective φ v
    exact ⟨w,by simpa using hv,(way_rename _ _ h w).mpr hw⟩

theorem Schedule.fullOK_iso (s : Schedule) (n : ℕ) {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U) :
    s.FullOK T n ↔ s.FullOK U n := by simp only [Schedule.FullOK,s.visible_iso _ h]

theorem Schedule.route_iso (s : Schedule) (n : ℕ) (P : Tree → Prop)
    (hp : ∀ {φ T U}, PresentsIso φ T U → (P T ↔ P U)) {φ : Reindex} {T U : Tree} (h : PresentsIso φ T U)
    (w : Address) : s.route P n T w ↔ s.route P n U (rename φ w) := by
  induction w generalizing T U φ with
  | nil => simp [Schedule.route,rename,root_eq_of_iso h]
  | cons i w ih =>
    simp only [Schedule.route,rename]
    have he := (h [] trivial).2 i
    have hd := root_eq_of_iso h
    exact ⟨fun ⟨hi,hb,ht,hw⟩ => ⟨he.mp hi,hd ▸ hb,(hp h).mp ht,(ih (shiftReindex_iso h i hi)).mp hw⟩,
      fun ⟨hi,hb,ht,hw⟩ => ⟨he.mpr hi,hd.symm ▸ hb,(hp h).mpr ht,(ih (shiftReindex_iso h i (he.mpr hi))).mpr hw⟩⟩

#print axioms Schedule.route_iso
end
end KiwiLean.S0012
