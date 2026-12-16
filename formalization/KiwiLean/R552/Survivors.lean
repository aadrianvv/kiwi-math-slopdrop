import KiwiLean.R552.LocalCap
import KiwiLean.R552.MinimumLoad

/-!
# Many incompatible incidences survive

No typical-event assumption is needed. The bound holds with
matching-dependent, nonnegative losses, allowing us to take a
single expectation at the end.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Rounding

variable {q d : ℕ} {a b : Vert q d} {M : State (Vert q d)}
    {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)} {K : ℝ} {p : Vert q d × Vert q d}

def rejected (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) (K : ℝ) (M : State (Vert q d)) :=
  lossRows G B M ∪ localLoss G B K M

def survivors (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (B : Finset (Vert q d)) (K : ℝ) (M : State (Vert q d)) :=
  (directed G (shift B M)).filter fun p =>
    p ∉ rejected G B K M ∧ p.swap ∉ rejected G B K M

theorem many_survivors (hr : G.IsRegularOfDegree d) (hm : minimizes G (Equiv.refl _))
    (hb : 2*B.card ≤ d) (K : ℝ) (M : State (Vert q d)) :
    ((wrong G).card:ℝ) ≤
      3 * ((survivors G B K M).card:ℝ) +
        6 * (((lossRows G B M).card:ℝ) + (localLoss G B K M).card) := by
  let T := rejected G B K M
  have he : directed G (shift B M) ⊆ survivors G B K M ∪ (T ∪ T.image Prod.swap) := by
    intro z hz
    by_cases h : z ∈ T
    · exact mem_union_right _ (mem_union_left _ h)
    by_cases h' : z.swap ∈ T
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨z.swap,h',Prod.swap_swap z⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hz,h,h'⟩)
  have hc := (card_le_card he).trans (card_union_le _ _)
  have hc' : (T ∪ T.image Prod.swap).card ≤ T.card + T.card :=
    (card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le)
  have ht : T.card ≤ (lossRows G B M).card + (localLoss G B K M).card := card_union_le _ _
  have hh : (wrong G).card ≤ 3 * (directed G (shift B M)).card := by
    rw [directed,card_pairs]
    exact minimum_load hr hm hb (fun _ => shift_good M)
  exact_mod_cast (show (wrong G).card ≤ 3*(survivors G B K M).card +
    6*((lossRows G B M).card + (localLoss G B K M).card) by omega)

lemma swap_survivor (hp : p ∈ survivors G B K M) : p.swap ∈ survivors G B K M := by
  obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨hadj,hne⟩ := mem_directed.mp hd
  refine mem_filter.mpr ⟨mem_directed.mpr ⟨hadj.symm,?_⟩,h₂,h₁⟩
  exact fun h => hne (bar_flip.mp h)

lemma survivor_end (hM : IsMatching G M) (hp : p ∈ survivors G B K M) :
    p.1 ∉ free M ∧ mate M p.1 ∉ B ∧ shift B M p.1 = bar (side (mate M p.1)) ∧
      (freeDegree G M p.1:ℝ) ≤ K ∧ vacancyCount (component (mate M p.1)) M ≤ K := by
  obtain ⟨hd,h₁,_⟩ := mem_filter.mp hp
  obtain ⟨hr,hl⟩ := not_or.mp (mt mem_union.mpr h₁)
  obtain ⟨ha,hb,hs⟩ := feasible_end hM hd hr
  exact ⟨ha,hb,hs,local_end hd ha hl⟩

lemma survivor_link (hM : IsMatching G M) (hp : p ∈ survivors G B K M) :
    CanLink G M p.1 p.2 ∧ side (mate M p.1) ≠ bar (side (mate M p.2)) ∧
      p ∈ candidates G B := by
  have hd := (mem_filter.mp hp).1
  obtain ⟨hadj,hne⟩ := mem_directed.mp hd
  obtain ⟨ha,hga,hsa,_⟩ := survivor_end hM hp
  obtain ⟨hb,hgb,hsb,_⟩ := survivor_end hM (swap_survivor hp)
  have hh : side (mate M p.1) ≠ bar (side (mate M p.2)) := by
    intro h
    exact hne (by rw [hsa,bar_bar,h]; exact hsb.symm)
  refine ⟨⟨hadj,ha,hb,?_⟩,hh,directed_candidate hd⟩
  intro he
  have ha' : p.1 ∉ B := by
    have hu : mate M p.2 = p.1 := mate_of_edge hM (by rw [Sym2.eq_swap]; exact he)
    exact hu ▸ (show mate M p.2 ∉ B from hgb)
  have hb' : p.2 ∉ B := mate_of_edge hM he ▸ hga
  rw [shift_good M ha',mate_of_edge hM he] at hsa
  exact hne (by rw [shift_good M ha',shift_good M hb',hsa,bar_bar])

#print axioms many_survivors
#print axioms survivor_link
end KiwiLean.R552.High
