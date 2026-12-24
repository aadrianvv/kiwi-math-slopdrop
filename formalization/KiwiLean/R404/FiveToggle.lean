import KiwiLean.R404.FiveSwitch
import KiwiLean.R404.HalfDefect

/-! The five-arm order switch on the true exterior bits of a
deterministically wired hole. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Function KiwiLean.R398.Arm Pivotal
open Switch (shell Seen fill fill_eq fill_agree reverseFree critical_involution reverseFree_local)
open KiwiLean.R398 (flipColors)
open scoped Classical

variable {R r : ℕ}

theorem target_reads (R : ℕ) : ReadsSites (shell R) (target R) := by
  have move {ω ν : Config} (h : ∀ x ∈ shell R, ω x = ν x) (yes : ω ∈ target R) :
      ν ∈ target R := by
    obtain ⟨f,reg,⟨A⟩⟩ := yes
    exact ⟨f,reg,⟨{ A with pure := fun i z hz =>
      (h z (A.inside i hz)).symm.trans (A.pure i z hz) }⟩⟩
  exact fun _ _ he => ⟨move he,move (fun x hx => (he x hx).symm)⟩

def possible (r R : ℕ) : Set Config :=
  {ω | ∃ κ, EqOn ω κ (boxAround 0 (r-1))ᶜ ∧ κ ∈ target R}

theorem possible_reads (pos : 1 ≤ r) (R : ℕ) :
    ReadsSites (shell R) (possible r R) := by
  have move {ω κ : Config} (agree : ∀ x ∈ shell R, ω x = κ x)
      (yes : ω ∈ possible r R) : κ ∈ possible r R := by
    obtain ⟨τ,h,t⟩ := yes
    refine ⟨fill τ r κ,fill_agree pos _ _,(target_reads R τ _ ?_).mp t⟩
    intro x hx
    by_cases small : latticeDist 0 x < r
    · simp [fill,small]
    have ext : x ∈ (boxAround 0 (r-1))ᶜ := by
      change ¬latticeDist 0 x ≤ r-1
      omega
    rw [fill,ite_eq_right small,← agree x hx,h ext]
  exact fun _ _ he => ⟨move he,move (fun x hx => (he x hx).symm)⟩

def exteriorToggle (ν : Config) (r R : ℕ) (v : Fin 3) (ω : Config) :=
  fill ω r (toggle R v (fill ν r ω))

theorem exteriorToggle_inv (ν : Config) (r R : ℕ) (v : Fin 3) :
    Involutive (exteriorToggle ν r R v) := by
  intro ω
  have stable := Seen.stable (U := shell R) (a := spoke (left v)) (b := spoke (right v))
    (ω := fill ν r ω) (ν := fill ν r (exteriorToggle ν r R v ω)) (by
      intro x seen
      by_cases small : latticeDist 0 x < r <;>
        simp [fill,exteriorToggle,toggle,reverseFree,small,seen])
  funext x
  by_cases small : latticeDist 0 x < r
  · simp [exteriorToggle,fill,small]
  rw [exteriorToggle,fill,ite_eq_right small,toggle,reverseFree,← stable x]
  by_cases seen : Seen (shell R) (spoke (left v)) (spoke (right v)) (fill ν r ω) x <;>
    simp [seen,fill,small,exteriorToggle,toggle,reverseFree]

theorem dark_price (rp : 2 ≤ R) (pos : 1 ≤ r) (ν : Config) (v : Fin 3) :
    (siteLaw critical).real (exteriorToggle ν r R v ⁻¹' (flipColors ⁻¹' possible r R)) ≤
      (siteLaw critical).real (possible r R) := by
  have read : ReadsSites (shell R) (flipColors ⁻¹' possible r R) := fun _ _ e =>
    possible_reads pos R _ _ (fun x hx => congrArg Bool.not (e x hx))
  apply le_trans _ (Shore.flip_le _)
  apply le_of_eq
  apply critical_involution ((finite_boxAround 0 R).subset sdiff_subset)
    (exteriorToggle_inv ν r R v) _ read
  intro ω κ agree
  apply fill_eq r agree
  apply reverseFree_local _ _ (fill_eq r (show EqOn ν ν (shell R) from fun _ _ => rfl) agree)
  all_goals
    fin_cases v <;> norm_num [shell,boxAround,latticeDist,siteRadius,spoke,left,right,dir,Clock.neighbor] <;> omega

theorem fixed_cost (rp : 2 ≤ R) (pos : 1 ≤ r) (ν : Config) :
    (siteLaw critical).real {ω | fill ν r ω ∈ mixed R} ≤
      4 * (siteLaw critical).real (possible r R) := by
  let E := possible r R
  let G (v : Fin 3) := exteriorToggle ν r R v ⁻¹' (flipColors ⁻¹' E)
  have sub : {ω | fill ν r ω ∈ mixed R} ⊆ E ∪ ⋃ v, G v := by
    intro ω h
    rcases cover rp h with p | ⟨v,p⟩
    · exact .inl ⟨_,fill_agree pos ν ω,p⟩
    refine .inr (mem_iUnion.mpr ⟨v,_,?_,p⟩)
    intro x hx
    exact congrArg Bool.not ((fill_agree pos ω _ hx).symm)
  apply ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
  apply (add_le_add le_rfl ((measureReal_iUnion_fintype_le G).trans
    (Finset.sum_le_sum (fun v _ => dark_price rp pos ν v)))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold E
  push_cast
  linarith

#print axioms fixed_cost
end KiwiLean.R404.Triangular.Five
