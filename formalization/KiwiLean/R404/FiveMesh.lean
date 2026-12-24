import KiwiLean.R404.FiveExterior

/-! Discretization of five radial curves in either direction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set Relation Nolin.Gates
open scoped Classical

structure Sample (z : Site) (L U h N : ℕ) (u : Fin 5 → Site) where
  arc : Fin 5 → ℕ → Site
  radial : ∀ i r, L ≤ r → r ≤ U → latticeDist z (arc i r) = r
  speed : ∀ i r q, L ≤ r → r ≤ q → q ≤ U → latticeDist (arc i r) (arc i q) ≤ 64*(q-r)
  step : ℕ → ℕ
  start : ∀ i, latticeDist (u i) (arc i (step 0)) ≤ h
  low : ∀ j, L ≤ step j
  high : ∀ j, step j ≤ U
  slow : ∀ j, step j ≤ step (j+1) + h/64 ∧ step (j+1) ≤ step j + h/64

namespace Sample
variable {z : Site} {L U h N : ℕ} {u : Fin 5 → Site} (S : Sample z L U h N u)

def mesh (i : Fin 5) : Finset Site := (Finset.range (N+1)).image fun j => S.arc i (S.step j)

theorem length (i : Fin 5) : (S.mesh i).card ≤ N+1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

theorem member (i : Fin 5) (j : ℕ) (le : j ≤ N) : S.arc i (S.step j) ∈ S.mesh i :=
  Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩

theorem lipschitz (i : Fin 5) {r q : ℕ} (a : L ≤ r) (b : r ≤ U) (c : L ≤ q) (d : q ≤ U) :
    latticeDist (S.arc i r) (S.arc i q) ≤ 64*(r-q)+64*(q-r) := by
  rcases le_total r q with le|le
  · exact (S.speed i _ _ a le d).trans (by omega)
  rw [latticeDist_comm]
  exact (S.speed i _ _ c le b).trans (by omega)

theorem way (i : Fin 5) : route (S.mesh i) h (u i) (S.arc i (S.step N)) := by
  have all (j : ℕ) (le : j ≤ N) : route (S.mesh i) h (u i) (S.arc i (S.step j)) := by
    induction j with
    | zero => exact ReflTransGen.single ⟨S.member _ _ le,S.start i⟩
    | succ j ih =>
      have := S.slow j
      exact (ih (by omega)).tail ⟨S.member _ _ le,
        (S.lipschitz i (S.low j) (S.high j) (S.low (j+1)) (S.high _)).trans (by omega)⟩
  exact all N le_rfl

theorem coords {i : Fin 5} {x : Site} (hit : x ∈ tube (S.mesh i) h) :
    ∃ r : ℕ, L ≤ r ∧ r ≤ U ∧ latticeDist (S.arc i r) x ≤ 9*h ∧
      latticeDist z x ≤ r + 9*h ∧ r ≤ latticeDist z x + 9*h := by
  obtain ⟨a,ha,ax⟩ := mem_iUnion₂.mp hit
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  have hi := latticeDist_triangle z (S.arc i (S.step j)) x
  have lo := latticeDist_triangle z x (S.arc i (S.step j))
  rw [S.radial i _ (S.low _) (S.high _)] at hi lo
  rw [latticeDist_comm x _] at lo
  exact ⟨_,S.low j,S.high j,ax,hi.trans (Nat.add_le_add_left ax _),lo.trans (Nat.add_le_add_left ax _)⟩

theorem localized {m : ℕ} (large : 600*h ≤ m) {i : Fin 5} {x : Site}
    (hit : x ∈ tube (S.mesh i) h)
    (side : (S.step 0 = L ∧ latticeDist z x ≤ L) ∨ (S.step 0 = U ∧ U ≤ latticeDist z x)) :
    latticeDist (u i) x + h ≤ 2*m := by
  obtain ⟨r,rr,hr,dx,lr,ur⟩ := S.coords hit
  have d := latticeDist_triangle (u i) (S.arc i (S.step 0)) x
  have e := latticeDist_triangle (S.arc i (S.step 0)) (S.arc i r) x
  have f := S.lipschitz i (S.low 0) (S.high 0) rr hr
  have := S.start i
  omega

theorem avoid {m B : ℕ} (sep : 1200*h < m) (lo : L ≤ B) (hi : B ≤ U) {i j : Fin 5}
    (apart : ∀ r, B ≤ r → r ≤ U → m ≤ latticeDist (S.arc i r) (S.arc j r))
    (small : ∀ r q, L ≤ r → r < B → L ≤ q → q < B →
      18*h < latticeDist (S.arc i r) (S.arc j q)) :
    Disjoint (tube (S.mesh i) h) (tube (S.mesh j) h) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨r,rr,hr,dx,lr,ur⟩ := S.coords a
  obtain ⟨q,qq,hq,dy,lq,uq⟩ := S.coords b
  have d := latticeDist_triangle (S.arc i r) x (S.arc j q)
  rw [latticeDist_comm x _] at d
  by_cases low : r < B ∧ q < B
  · exact (small _ _ rr low.1 qq low.2).not_ge (d.trans (by omega))
  let k := max B (min r q)
  have bk : B ≤ k := le_max_left _ _
  have top : k ≤ U := by unfold k; omega
  have p := S.lipschitz i (lo.trans bk) top rr hr
  have p' := S.lipschitz j qq hq (lo.trans bk) top
  have high := (apart k bk top).trans (latticeDist_triangle _ (S.arc i r) _)
  have mid := latticeDist_triangle (S.arc i r) (S.arc j q) (S.arc j k)
  have bd : (k-r)+(r-k)+(k-q)+(q-k) ≤ 18*h := by unfold k; omega
  omega

#print axioms avoid
end Sample
end KiwiLean.R404.Triangular.Five
