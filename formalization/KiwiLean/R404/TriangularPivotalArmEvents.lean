import KiwiLean.R404.TriangularPivotalFlanks
import KiwiLean.R404.TriangularShortcutSixArms

/-! # Literal pivotal four-arm and annular three-arm events

The four-arm event witnesses two white and two black disjoint
paths. The three-arm event has one white and two black paths,
all confined to the punctured box. Taking the last visit to the
inner box makes the outer event independent of the inner colors. -/

namespace KiwiLean.R404.Triangular

open Set Relation Function
open scoped Classical
noncomputable section

namespace Pivotal

def pivotalColors {ι : Type*} (ω : Config) : ι ⊕ Fin 2 → Set Site :=
  Sum.elim (fun _ => openSites ω) (fun _ => {q | ω q=false})

def FourBox (ω : Config) (x : Site) (t : ℕ) : Prop :=
  Nonempty (ColorArmBundle (Fin 2 ⊕ Fin 2) (pivotalColors ω) x 1 t)

def ThreeAnnulus (ω : Config) (x : Site) (s t : ℕ) : Prop :=
  Nonempty (ColorArmBundle (Unit ⊕ Fin 2)
    (fun i => pivotalColors ω i ∩ (boxAround x (s-1))ᶜ) x s t)

def white_pair_bundle {ω : Config} {x : Site} {t : ℕ} (A B : OpenFlank ω x t)
    (sep : Disjoint A.region B.region) :
    ColorArmBundle (Fin 2) (fun _ => openSites ω) x 1 t := by
  refine ⟨![A.region,B.region],![A.source,B.source],![A.target,B.target],?_,?_,?_,?_,?_⟩
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact sep
    · exact sep.symm
    · exact (ne rfl).elim
  · intro i
    fin_cases i
    · exact A.good
    · exact B.good
  · intro i
    fin_cases i
    · exact A.near
    · exact B.near
  · intro i
    fin_cases i
    · exact A.far
    · exact B.far
  · intro i
    fin_cases i
    · exact A.walk
    · exact B.walk

def white_single_bundle {ω : Config} {x : Site} {t : ℕ} (A : OpenFlank ω x t) :
    ColorArmBundle Unit (fun _ => openSites ω) x 1 t :=
  ⟨fun _ => A.region,fun _ => A.source,fun _ => A.target,
    fun _ _ ne => (ne (Subsingleton.elim _ _)).elim,
    fun _ => A.good,fun _ => A.near,fun _ => A.far,fun _ => A.walk⟩

theorem join_closed {ι : Type*} {ω : Config} {x : Site} {t : ℕ}
    (A : ColorArmBundle ι (fun _ => openSites ω) x 1 t) (h : TwoClosedArms ω x 1 t) :
    Nonempty (ColorArmBundle (ι ⊕ Fin 2) (pivotalColors ω) x 1 t) := by
  obtain ⟨U,V,a,b,u,v,sep,hU,hV,ha,hb,hu,hv,haw,hbw⟩ := h
  let G : Fin 2 → Set Site := ![U,V]
  let S : Fin 2 → Site := ![a,b]
  let T : Fin 2 → Site := ![u,v]
  have yes (i : Fin 2) : G i ⊆ {q | ω q=false} ∩ boxAround x t := by
    fin_cases i
    · exact hU
    · exact hV
  refine ⟨⟨Sum.elim A.region G,Sum.elim A.source S,Sum.elim A.target T,?_,?_,?_,?_,?_⟩⟩
  · rintro (i|i) (j|j) ne
    · exact A.disjoint (fun h => ne (congrArg Sum.inl h))
    · exact Set.disjoint_left.mpr fun _ w b => Bool.false_ne_true
        (((yes j b).1).symm.trans (A.colored i w).1)
    · exact Set.disjoint_left.mpr fun _ b w => Bool.false_ne_true
        (((yes i b).1).symm.trans (A.colored j w).1)
    · have h' : i≠j := fun h => ne (congrArg Sum.inr h)
      fin_cases i <;> fin_cases j
      · exact (h' rfl).elim
      · exact sep
      · exact sep.symm
      · exact (h' rfl).elim
  · rintro (i|i)
    · exact A.colored i
    · exact yes i
  · rintro (i|i)
    · exact A.starts i
    · fin_cases i
      · exact ha
      · exact hb
  · rintro (i|i)
    · exact A.ends i
    · fin_cases i
      · exact hu
      · exact hv
  · rintro (i|i)
    · exact A.walk i
    · fin_cases i
      · exact haw
      · exact hbw

theorem after_last_inner {U : Set Site} {x a b : Site} {s : ℕ} (hs : 1≤s)
    (path : Walk U a b) (ha : a∈boxAround x (s-1)) (hb : b∉boxAround x (s-1)) :
    ∃ z, latticeDist x z=s ∧ Walk (U ∩ (boxAround x (s-1))ᶜ) z b := by
  obtain ⟨_,p⟩ := path
  have H (c : Site) (w : ReflTransGen (fun u v => adjacent u v ∧ v∈U) a c) :
      c∈boxAround x (s-1) ∨ ∃ z, latticeDist x z=s ∧ Walk (U ∩ (boxAround x (s-1))ᶜ) z c := by
    induction w with
    | refl => exact Or.inl ha
    | @tail c d _ edge ih =>
      by_cases yes : d∈boxAround x (s-1)
      · exact Or.inl yes
      · apply Or.inr
        rcases ih with prev|⟨z,dist,W⟩
        · have step := (latticeDist_triangle x c d).trans
            (Nat.add_le_add (show latticeDist x c≤s-1 from prev) (adjacent_latticeDist_le_one edge.1))
          have lo : s-1<latticeDist x d := lt_of_not_ge yes
          exact ⟨d,by omega,Walk.refl ⟨edge.2,yes⟩⟩
        · exact ⟨z,dist,W.tail edge.1 ⟨edge.2,yes⟩⟩
  exact (H b p).resolve_left hb

theorem trim_bundle {ι : Type*} {colors : ι → Set Site} {x : Site} {s t : ℕ}
    (A : ColorArmBundle ι colors x 1 t) (hs : 2≤s) (hst : s≤t) :
    Nonempty (ColorArmBundle ι (fun i => colors i ∩ (boxAround x (s-1))ᶜ) x s t) := by
  have cut (i : ι) := after_last_inner (show 1≤s by omega) (A.walk i)
    (show A.source i∈boxAround x (s-1) from (show latticeDist x (A.source i)≤1 from A.starts i).trans (by omega))
    (show A.target i∉boxAround x (s-1) from fun h =>
      (show ¬ latticeDist x (A.target i)≤s-1 by rw [A.ends]; omega) h)
  choose z hz W using cut
  refine ⟨⟨fun i => A.region i ∩ (boxAround x (s-1))ᶜ,z,A.target,?_,?_,?_,A.ends,W⟩⟩
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  · intro i a ha
    exact ⟨⟨(A.colored i ha.1).1,ha.2⟩,(A.colored i ha.1).2⟩
  · intro i
    change latticeDist x (z i)≤s
    rw [hz i]

theorem annulus_change {ω ω' : Config} {x : Site} {s t : ℕ}
    (same : ∀ q ∈ boxAround x t ∩ (boxAround x (s-1))ᶜ, ω q=ω' q) :
    ThreeAnnulus ω x s t → ThreeAnnulus ω' x s t := by
  rintro ⟨W⟩
  refine ⟨{ W with colored := ?_ }⟩
  rintro (i|i) q hq
  · have h := W.colored (Sum.inl i) hq
    refine ⟨⟨?_,h.1.2⟩,h.2⟩
    exact (same q ⟨h.2,h.1.2⟩).symm.trans h.1.1
  · have h := W.colored (Sum.inr i) hq
    refine ⟨⟨?_,h.1.2⟩,h.2⟩
    exact (same q ⟨h.2,h.1.2⟩).symm.trans h.1.1

theorem CircuitWitness.fourBox {r : ℝ} {x : Site} {ω : Config} {t : ℕ}
    (W : CircuitWitness r x ω) (hx : x≠0) (ht : 1≤t) (ho : (0:Site)∉boxAround x t)
    (he : W.target∉boxAround x t) : FourBox (Function.update ω x false) x t := by
  obtain ⟨A,B,sep⟩ := W.open_pair hx ht ho he
  exact join_closed (white_pair_bundle A B sep) (W.closed_pair ht ho)

theorem CircuitWitness.threeAnnulus {r : ℝ} {x : Site} {ω : Config} {s t : ℕ}
    (W : CircuitWitness r x ω) (hx : x≠0) (hs : 2≤s) (hst : s≤t)
    (ho : (0:Site)∉boxAround x t) : ThreeAnnulus ω x s t := by
  have ht : 1≤t := by omega
  obtain ⟨A⟩ := W.inward hx ht ho
  obtain ⟨B⟩ := join_closed (white_single_bundle A) (W.closed_pair ht ho)
  apply annulus_change (ω := Function.update ω x false) ?_ (trim_bundle B hs hst)
  intro q hq
  apply Function.update_of_ne
  intro eq
  subst q
  exact hq.2 (by simp [boxAround,latticeDist,siteRadius_zero])

end Pivotal

#print axioms Pivotal.CircuitWitness.fourBox
#print axioms Pivotal.CircuitWitness.threeAnnulus

end
end KiwiLean.R404.Triangular

