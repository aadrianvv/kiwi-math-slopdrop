import KiwiLean.R412.SheetPlan

/-!
# R412: the same directional chain before and after the search

Scalar values alone need not identify the endpoints, coarse
positions, sites or normalization. Choose the actual decoded
chains at every trial, including those later discarded. Existence
of a complete schedule persists under this restriction.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m k : ℕ} {aux : X → Prop} {b : ℝ} (S : Sheet X I B L E N)

structure Aligned (J : S.Columns ↪ Fin m) (aux : X → Prop) (b : ℝ)
    (y : Point m) (C : Clock X I M N m) : Prop extends S.Output J aux b y C where
  valid : S.Valid J (fun i => (y i:ℝ))
  exactChain : ∀ j : Fin (N+1), ∃ V : S.Layer J aux b M y j,
    V.Controls (C.profile j) ∧ C.blocked j = V.table.mask (lam M b) ∧
    V.table.parts = S.parts ∧ V.chain = fun e => (valid.directions j e).chain

variable {S} {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}

theorem Output.align (O : S.Output J aux b y C) (A : S.Schedule aux b M)
    (hy : (S.matrix J).feasible y) :
    ∃ C' : Clock X I M N m, S.Aligned J aux b y C' := by
  have H := O.input
  have hb : 1 ≤ b := O.b_eq ▸ H.hb
  have hk : 0 < (S.K:ℝ) := O.K_eq ▸ H.hk
  have hs : ∀ j ≤ N, 0 < (S.scale j:ℝ) := by simpa only [O.scales] using H.hs
  have D := S.feasible J hy
  choose V hV using fun j : Fin (N+1) => D.layer A.charts A.realizes hb hk H.hm j
    (hs j (Nat.le_of_lt_succ j.isLt))
  choose π hπ using fun j : Fin (N+1) =>
    (V j).controls (D.main.metric j (Nat.le_of_lt_succ j.isLt))
  let r (j : ℕ) : Fin (N+1) := ⟨min j N,Nat.lt_succ_of_le (min_le_right ..)⟩
  let C' : Clock X I M N m := {C with
    profile := fun j => π (r j)
    blocked := fun j => (V (r j)).table.mask (lam M b)}
  have he (j : Fin (N+1)) : (V j).Controls (C'.profile j) ∧
      C'.blocked j = (V j).table.mask (lam M b) := by
    have hr : r j = j := Fin.ext (min_eq_left (Nat.le_of_lt_succ j.isLt))
    change (V j).Controls (π (r j)) ∧
      (V (r j)).table.mask (lam M b) = (V j).table.mask (lam M b)
    rw [hr]
    exact ⟨hπ j,rfl⟩
  have hi : C'.Input := by
    refine ⟨H.hm,H.count,H.hb,H.hb',H.hk,H.hs,H.radix_eq,H.base_pay,H.extra_pay,?_⟩
    intro j hj x hx u hu
    let i : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
    have hx' := (he i).2 ▸ (show x ∈ C'.blocked i from hx)
    change alpha M/2 ≤ C.base j x u at hu
    rw [Clock.base,O.values,O.coor] at hu
    change 4*width M C.b (C.s j) ≤ pdist (C'.profile i) x u
    rw [O.b_eq,O.scales]
    exact (he i).1.separates x (mem_filter.mp hx').2 u hu
  refine ⟨C',⟨O.coor,O.vertices,O.values,O.labels,O.K_eq,O.b_eq,O.scales,hi,
    ⟨O.volume.anchor,O.volume.start,O.volume.stop,O.volume.point,O.volume.capped,O.volume.local_mass⟩,?_⟩,
    D,fun j => ⟨V j,(he j).1,(he j).2,(hV j).2,(hV j).1⟩⟩
  intro j
  refine ⟨V j,(he j).1,(he j).2,(hV j).2,fun e => ?_⟩
  rw [(hV j).1]
  exact ⟨rfl,rfl⟩

variable [DecidableEq X]

theorem Implements.align {q : Point m → History X (4096*k)} (U : S.Implements J aux b q)
    (A : S.Schedule aux b (4096*k)) (x : X) (hk : 1 ≤ k)
    (hn : 2*Fintype.card X ≤ 2^k) :
    ∃ p : Point m → History X (4096*k), S.Implements J aux b p ∧
      ∀ y, (S.matrix J).feasible y → ∃ C : Clock X I (4096*k) N m,
        S.Aligned J aux b y C ∧ C.Complete (p y) ∧
        ∀ x z, pdist ((p y).previous 0) x z = 0 := by
  have he (y : Point m) : ∃ W, (S.matrix J).feasible y →
      ∃ C : Clock X I (4096*k) N m, S.Aligned J aux b y C ∧ C.Complete W ∧
        ∀ x z, pdist (W.previous 0) x z = 0 := by
    by_cases hy : (S.matrix J).feasible y
    · obtain ⟨_,O,_⟩ := U y hy
      obtain ⟨C,hC⟩ := O.align A hy
      obtain ⟨W,hw,h0⟩ := hC.input.build x (Clock.initial X) hk hn
      exact ⟨W,fun _ => ⟨C,hC,hw,fun _ _ => by rw [h0]; rfl⟩⟩
    · exact ⟨q y,fun h => (hy h).elim⟩
  choose p hp using he
  refine ⟨p,fun y hy => ?_,hp⟩
  obtain ⟨C,hC,h⟩ := hp y hy
  exact ⟨C,hC.toOutput,h⟩

end KiwiLean.R412.Adaptive.Sheet
