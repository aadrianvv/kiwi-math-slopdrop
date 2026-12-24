import KiwiLean.R404.MixJoin

/-! # The protected routes preserve arbitrary inner and outer tests -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open Five GPSLocal
variable {R Q T m l h N : ℕ} {u v : Fin 4 → Site} {ω ν : Config}
  (P : Span R Q m l h N u v) (A : Base R m h u ω) (B : Crown Q T l h v ω)

def Base.move (ok : ∀ i, ∀ x ∈ A.A.region (A.σ i), ω x = ν x) : Base R m h u ν :=
  { A with
    A := { A.A with
      colored := fun j x hx => by
        obtain ⟨i,rfl⟩ := A.σ.surjective j
        exact ⟨(A.A.colored _ _ hx).1,(ok i x hx).symm.trans (A.A.colored _ _ hx).2⟩ } }

def Crown.move (ok : ∀ i, ∀ x ∈ B.trace i, ω x = ν x) : Crown Q T l h v ν :=
  { B with colored := fun i x hx => (ok i x hx).symm.trans (B.colored i x hx) }

theorem base_reads : ReadsColors (boxAround 0 R) (base R m h u) := by
  have move {a b : Config} (eq : EqOn a b (boxAround 0 R)) (yes : a ∈ base R m h u) :
      b ∈ base R m h u := by
    obtain ⟨K⟩ := yes
    exact ⟨K.move (fun i _ hx => eq (K.inside i hx))⟩
  exact fun {_ _} eq => ⟨move eq,move eq.symm⟩

theorem crown_reads : ReadsColors (boxAround 0 T ∩ (boxAround 0 (Q-1))ᶜ) (crown Q T l h v) := by
  have move {a b : Config} (eq : EqOn a b (boxAround 0 T ∩ (boxAround 0 (Q-1))ᶜ))
      (yes : a ∈ crown Q T l h v) : b ∈ crown Q T l h v := by
    obtain ⟨K⟩ := yes
    exact ⟨K.move (fun i _ hx => eq (K.radial i hx))⟩
  exact fun {_ _} eq => ⟨move eq,move eq.symm⟩

namespace Span

/-- Duplicate one open route to use the signed five-route Harris lemma. -/
def index : Fin 5 → Fin 4 := ![1,0,0,3,2]
def place : Fin 4 → Fin 5 := ![1,0,4,3]

theorem signed (i) : kind i = dye (index i) := by fin_cases i <;> rfl
theorem placed (i) : index (place i) = i := by fin_cases i <;> rfl

def trials : Trials h N :=
  ⟨fun i => P.nodes (index i),fun _ => P.length _,fun i j ne =>
    P.apart (fun eq => ne (by rw [signed,signed,eq]))⟩

theorem complete (ok : ∀ i, paint (!(kind i)) ω ∈ linked (P.trials.nodes i) h) :
    ∀ i, paint (!(dye i)) ω ∈ linked (P.nodes i) h := by
  intro i
  have H := ok (place i)
  change _ ∈ linked (P.nodes (index (place i))) h at H
  rwa [signed,placed] at H

theorem preserve {S : Set Site} {E F : Set Config}
    (er : ReadsColors (boxAround 0 (R/2)) E) (fr : ReadsColors S F)
    (out : ∀ x ∈ S, 2*Q ≤ latticeDist 0 x) :
    P.trials.maintains ((base R m h u ∩ E) ∩ (crown Q T l h v ∩ F)) := by
  rintro a b s ⟨⟨⟨K⟩,inside⟩,⟨L⟩,outside⟩ up same
  have patch {x : Site} (active : x ∈ tube (P.trials.pool s) h) :
      ∃ i, dye i = !s ∧ x ∈ tube (P.nodes i) h := by
    obtain ⟨j,hj,hx⟩ := P.trials.mem_pool.mp active
    exact ⟨index j,(signed j).symm.trans hj,hx⟩
  have can {x : Site} (eq : a x = !s) : a x = b x := eq.trans (up _ eq).symm
  refine ⟨⟨⟨K.move ?_⟩,(er ?_).mp inside⟩,⟨L.move ?_⟩,(fr ?_).mp outside⟩
  · intro j x hx
    by_cases active : x ∈ tube (P.trials.pool s) h
    · obtain ⟨i,c,hit⟩ := patch active
      have e : i = j := by
        by_contra ne;exact disjoint_left.mp (P.inner K ne) hit hx
      exact can ((K.A.colored _ _ hx).2.trans ((K.matching _).trans (e ▸ c)))
    exact same active
  · intro x hx
    apply same
    intro active
    obtain ⟨i,_,hit⟩ := patch active
    have low : latticeDist 0 x ≤ R/2 := hx
    exact (P.range _ _ hit).1.not_ge (by omega)
  · intro j x hx
    by_cases active : x ∈ tube (P.trials.pool s) h
    · obtain ⟨i,c,hit⟩ := patch active
      have e : i = j := by
        by_contra ne;exact disjoint_left.mp (P.outer L ne) hit hx
      exact can ((L.colored _ _ hx).trans (e ▸ c))
    exact same active
  intro x hx
  apply same
  intro active
  obtain ⟨i,_,hit⟩ := patch active
  exact (P.range _ _ hit).2.not_ge (out x hx)

end Span
#print axioms Span.preserve
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
