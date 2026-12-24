import KiwiLean.R404.SwitchComparison

/-! Exterior colour switching with a prescribed interior. The exploration
uses the filled-in colours, but the involution restores the original
interior bits. Restoring those bits cannot alter what the next filled-in
exploration sees. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Clock Function MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped Classical

def fill (ν : Config) (r : ℕ) (ω : Config) : Config :=
  fun x => if latticeDist 0 x < r then ν x else ω x

variable {R r : ℕ} {ν ω κ : Config} {U : Set Site}

theorem fill_eq (r : ℕ) {ν' : Config} (a : EqOn ν ν' U) (b : EqOn ω κ U) :
    EqOn (fill ν r ω) (fill ν' r κ) U := by
  intro x hx
  simp only [fill,a hx,b hx]

def possibleExterior (r R : ℕ) : Set Config :=
  {ω | ∃ κ, EqOn ω κ (boxAround 0 (r-1))ᶜ ∧ κ ∈ proper R}

theorem fill_agree (pos : 1 ≤ r) (ν ω : Config) :
    EqOn ω (fill ν r ω) (boxAround 0 (r-1))ᶜ := by
  intro x hx
  change ¬latticeDist 0 x ≤ r-1 at hx
  rw [fill,ite_eq_right (by omega)]

theorem possibleExterior_reads (pos : 1 ≤ r) (R : ℕ) :
    ReadsSites (shell R) (possibleExterior r R) := by
  have move {ω κ : Config} (agree : ∀ x ∈ shell R, ω x = κ x)
      (yes : ω ∈ possibleExterior r R) : κ ∈ possibleExterior r R := by
    obtain ⟨τ,h,t⟩ := yes
    refine ⟨fill τ r κ,fill_agree pos _ _,(proper_reads R τ _ ?_).mp t⟩
    intro x hx
    by_cases small : latticeDist 0 x < r
    · simp [fill,small]
    have ext : x ∈ (boxAround 0 (r-1))ᶜ := by
      change ¬latticeDist 0 x ≤ r-1
      omega
    rw [fill,ite_eq_right small,← agree x hx,h ext]
  exact fun _ _ he => ⟨move he,move (fun x hx => (he x hx).symm)⟩

def exteriorToggle (ν : Config) (r R : ℕ) (v : Bool) (ω : Config) :=
  fill ω r (toggle R v (fill ν r ω))

theorem exteriorToggle_inv (ν : Config) (r R : ℕ) (v : Bool) :
    Involutive (exteriorToggle ν r R v) := by
  intro ω
  have stable := Seen.stable (U := shell R) (a := fstRay v) (b := sndRay v)
    (ω := fill ν r ω) (ν := fill ν r (exteriorToggle ν r R v ω)) (by
      intro x seen
      by_cases small : latticeDist 0 x < r <;>
        simp [fill,exteriorToggle,toggle,reverseFree,small,seen])
  funext x
  by_cases small : latticeDist 0 x < r
  · simp [exteriorToggle,fill,small]
  rw [exteriorToggle,fill,ite_eq_right small,toggle,reverseFree,← stable x]
  by_cases seen : Seen (shell R) (fstRay v) (sndRay v) (fill ν r ω) x <;>
    simp [seen,fill,small,exteriorToggle,toggle,reverseFree]

theorem exteriorToggle_price (rp : 2 ≤ R) (pos : 1 ≤ r) (ν : Config) (v : Bool) :
    (siteLaw critical).real (exteriorToggle ν r R v ⁻¹' possibleExterior r R) =
      (siteLaw critical).real (possibleExterior r R) := by
  apply critical_involution ((finite_boxAround 0 R).subset sdiff_subset)
    (exteriorToggle_inv ν r R v) _ (possibleExterior_reads pos R)
  intro ω κ agree
  apply fill_eq r agree
  apply reverseFree_local _ _ (fill_eq r (show EqOn ν ν (shell R) from fun _ _ => rfl) agree)
  all_goals
    cases v <;> norm_num [shell,boxAround,latticeDist,siteRadius,fstRay,sndRay,neighbor] <;> omega

theorem fill_stars_price (rp : 2 ≤ R) (pos : 1 ≤ r) (ν : Config) :
    (siteLaw critical).real {ω | fill ν r ω ∈ stars R} ≤
      3 * (siteLaw critical).real {ω | ∃ κ, EqOn ω κ (boxAround 0 (r-1))ᶜ ∧ κ ∈ proper R} := by
  let E := possibleExterior r R
  let g := exteriorToggle ν r R
  have step (ω : Config) (v : Bool) (h : toggle R v (fill ν r ω) ∈ proper R) :
      ω ∈ g v ⁻¹' E := ⟨_,(fill_agree pos ω _).symm,h⟩
  have sub : {ω | fill ν r ω ∈ stars R} ⊆ E ∪ g false ⁻¹' E ∪ g true ⁻¹' E := by
    intro ω h
    obtain ⟨A⟩ := h
    rcases A.cover rp with (p|p)|p
    · exact Or.inl (Or.inl ⟨_,fill_agree pos ν ω,p⟩)
    · exact Or.inl (Or.inr (step ω false p))
    · exact Or.inr (step ω true p)
  apply ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
  apply (add_le_add (measureReal_union_le ..) le_rfl).trans
  change (siteLaw critical).real E + _ + _ ≤ 3 * (siteLaw critical).real E
  unfold g E
  rw [exteriorToggle_price rp pos,exteriorToggle_price rp pos]
  ring_nf
  exact le_rfl

#print axioms fill_stars_price
end KiwiLean.R404.Triangular.Switch
