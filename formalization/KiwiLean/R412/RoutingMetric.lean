import KiwiLean.R412.SeamSign

/-!
# R412 §8: positive subdivision lengths and shortest-path distortion

An undirected weighted network is specified by its gaps, with one
orientation per gap sufficient. This allows multigraphs, so intervals
may be reinserted without simplicity restrictions. All final lengths
can be integral. A lower bound for each gap proves non-contraction
through *every* walk, not just through the selected routes.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

variable {X Y V : Type*}

abbrev Net (X : Type*) := X → X → ℕ → Prop

inductive Walk (H : Net X) : X → X → ℕ → Prop
  | stay (x) : Walk H x x 0
  | step {x y n} : H x y n → Walk H x y n
  | rev {x y n} : Walk H x y n → Walk H y x n
  | join {x y z n m} : Walk H x y n → Walk H y z m → Walk H x z (n+m)

def Within (H : Net X) (x y : X) (t : ℝ) : Prop :=
  ∃ n, Walk H x y n ∧ (n : ℝ) ≤ t

def distance (H : Net X) (x y : X) := sInf {n | Walk H x y n}

def Positive (H : Net X) := ∀ ⦃x y n⦄, H x y n → 0 < n

def Lower (H : Net Y) (G : SimpleGraph X) (π : Y → X) : Prop :=
  ∀ ⦃x y n⦄, H x y n → gd G (π x) (π y) ≤ n

variable {G : SimpleGraph X} {H : Net Y} {x y z : Y} {s t : ℝ}

theorem Within.stay (h : 0 ≤ t) (x : Y) : Within H x x t :=
  ⟨0,.stay x,by simpa⟩

theorem Within.symm (h : Within H x y t) : Within H y x t := by
  obtain ⟨n,hw,hn⟩ := h
  exact ⟨n,hw.rev,hn⟩

theorem Within.add (h : Within H x y s) (h' : Within H y z t) : Within H x z (s+t) := by
  obtain ⟨n,hn,hs⟩ := h
  obtain ⟨m,hm,ht⟩ := h'
  exact ⟨n+m,hn.join hm,by rw [Nat.cast_add]; exact add_le_add hs ht⟩

theorem Within.mono (h : Within H x y s) (hst : s ≤ t) : Within H x y t := by
  obtain ⟨n,hw,hn⟩ := h
  exact ⟨n,hw,hn.trans hst⟩

theorem Within.map {K : Net V} (h : Within H x y t) (f : Y → V)
    (hf : ∀ ⦃u v n⦄, H u v n → K (f u) (f v) n) : Within K (f x) (f y) t := by
  obtain ⟨n,hw,hn⟩ := h
  refine ⟨n,?_,hn⟩
  clear hn
  induction hw with
  | stay => exact .stay _
  | step hu => exact .step (hf hu)
  | rev _ ih => exact .rev ih
  | join _ _ ih ih' => exact .join ih ih'

theorem Lower.walk {π : Y → X} (h : Lower H G π) (hc : G.Connected)
    {n : ℕ} (w : Walk H x y n) : gd G (π x) (π y) ≤ n := by
  induction w with
  | stay => simp
  | step hs => exact h hs
  | rev _ ih => rwa [gd_sym]
  | join _ _ ih ih' =>
    rw [Nat.cast_add]
    exact (gd_tri hc _ _ _).trans (add_le_add ih ih')

theorem Within.bounds {π : Y → X} (h : Within H x y t) (hc : G.Connected)
    (hl : Lower H G π) :
    gd G (π x) (π y) ≤ distance H x y ∧ (distance H x y : ℝ) ≤ t := by
  obtain ⟨n,hw,hn⟩ := h
  have he : {n | Walk H x y n}.Nonempty := ⟨n,hw⟩
  have he' : distance H x y ≤ n := Nat.sInf_le (s := {n | Walk H x y n}) hw
  exact ⟨hl.walk hc (Nat.sInf_mem he), le_trans (Nat.cast_le.mpr he') hn⟩

theorem along_walk {S : SimpleGraph V} {u v : V} (f : V → Y)
    (hedge : ∀ x y, S.Adj x y → Within H (f x) (f y) t) (p : S.Walk u v) :
    Within H (f u) (f v) (t * p.length) := by
  induction p with
  | nil => exact Within.stay (by simp) _
  | cons h _ ih =>
    exact ((hedge _ _ h).add ih).mono (by
      rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm])

/-- Distortion on the unaugmented source from edge routes and
distance domination after retracting any new or auxiliary vertices. -/
theorem metric_embedding {S : SimpleGraph V} (hs : S.Connected)
    (f : V → Y) (π : Y → V) (hr : Function.LeftInverse π f)
    (hl : Lower H S π) (hedge : ∀ x y, S.Adj x y → Within H (f x) (f y) t) :
    Function.Injective f ∧ ∀ x y, gd S x y ≤ distance H (f x) (f y) ∧
      (distance H (f x) (f y) : ℝ) ≤ t * gd S x y := by
  refine ⟨hr.injective,fun x y => ?_⟩
  obtain ⟨p,hp⟩ := hs.exists_walk_length_eq_dist x y
  have hh := (along_walk f hedge p).bounds hs hl
  rw [hr x,hr y,hp] at hh
  exact hh

end KiwiLean.R412.Routing
