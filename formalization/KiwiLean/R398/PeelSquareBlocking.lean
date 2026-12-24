import KiwiLean.R398.PeelSquareCrossing
import KiwiLean.R398.PeelSquareTrace

/-!
# A white radial bridge cannot cross a black bank-to-bank walk

At the exposed endpoints one sees opposite actual banks of the
normalized chart. The two traces are forced to share a point of the
physical domain; disjointness of the site colors gives a contradiction.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed
open Banks

variable {V : Set Site} (D : Pointed V)

theorem blocks {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (mesh : D.Mesh (h/100))
    {ω : Config} {B : Set Site} (off : Disjoint (openSites ω) B)
    {x₀ y₀ x₁ y₁ : Site} (e₀ : Exposed V x₀ y₀) (e₁ : Exposed V x₁ y₁)
    (n₀ : dist (D.project (middle x₀ y₀)) (D.bank h false) < h/4)
    (n₁ : dist (D.project (middle x₁ y₁)) (D.bank h true) < h/4)
    (black : Walk (B ∩ D.belt h) x₀ x₁) : ω ∉ bridge V D.coord h := by
  rintro ⟨x,y,start,stop,white⟩
  let W := (join_walk white).somePath
  let C := (join_boundary e₀.adj e₁.adj black).somePath
  have wr (s : ℝ) : W.extend s ∈ tileRegion V ∧
      chord (D.relative (W.extend s)) ∈ Ioo (0:ℝ) 2 :=
    D.white_trace hp hs mesh (in_path (join_walk white) s)
  have br (t : ℝ) : C.extend t ∈ closure (tileRegion V) ∧
      chord (D.relative (C.extend t)) ∈ Ioo h (8*h) :=
    D.black_trace hp hs mesh e₀ e₁ n₀ n₁ (in_path (join_boundary e₀.adj e₁.adj black) t)
  have wc : Continuous (fun s => D.relative (W.extend s)) :=
    D.relative_cont.comp_continuous W.continuous_extend (fun s => subset_closure (wr s).1)
  have bc : Continuous (fun t => D.relative (C.extend t)) :=
    D.relative_cont.comp_continuous C.continuous_extend (fun t => (br t).1)
  have wi (s : ℝ) : ‖D.relative (W.extend s)‖ < 1 := by
    rw [D.relative_size,← dist_zero_right,← mem_ball]
    exact D.onto (wr s).1
  have bi (t : ℝ) : ‖D.relative (C.extend t)‖ ≤ 1 := by
    rw [D.relative_size,← dist_zero_right,← mem_closedBall]
    exact D.toDiskMap.project_closure (br t).1
  have low : level (D.relative (C.extend 0)) = -1 := by
    rw [C.extend_zero]
    exact level_low (D.relative_norm e₁.mem) (D.near_bank hp hs n₁).2.2
  have high : level (D.relative (C.extend 1)) = 1 := by
    rw [C.extend_one]
    exact level_high (D.relative_norm e₀.mem) (D.near_bank hp hs n₀).2.2
  obtain ⟨t,s,eq⟩ := Banks.hit wc bc wi bi (fun s => (wr s).2)
    (by intro t;exact ⟨hp.trans (br t).2.1,by linarith only [hs,(br t).2.2]⟩)
    (by intro t;rw [W.extend_zero,D.chord_eq];exact start.trans_lt (br t).2.1)
    (by intro t;rw [W.extend_one,D.chord_eq (center y)];exact (br t).2.2.trans_le stop) low high
  have same := D.relative_inj (br t).1 (subset_closure (wr s).1) eq
  have black_hit : C.extend t ∈ capped (B ∩ D.belt h) (middle x₀ y₀) (middle x₁ y₁) :=
    in_path (join_boundary e₀.adj e₁.adj black) t
  rw [same] at black_hit
  rcases black_hit with mid|ends
  · have dis := Banks.disjoint (off.mono (inter_subset_left (t := band V D.coord h))
      (inter_subset_left (t := D.belt h)))
    exact Set.disjoint_left.mp dis (in_path (join_walk white) s) mid
  have on : W.extend s ∈ frontier (tileRegion V) := by
    rcases ends with eq|eq
    · rw [eq];exact e₀.mem
    · rw [mem_singleton_iff.mp eq];exact e₁.mem
  rw [(show IsOpen (tileRegion V) from isOpen_interior).frontier_eq] at on
  exact on.2 (wr s).1

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
