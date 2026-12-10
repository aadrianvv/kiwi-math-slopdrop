import KiwiLean.Wave51_2ForestSupport.ZeroRadiusWordModel
import KiwiLean.Wave51_2ForestSupport.PlaneEncoding

namespace KiwiLean.Wave51_2
open Filter Topology

mutual
/-- Root plus the sizes of all children. -/
def PlaneTree.vertexCount : PlaneTree → ℕ
  | .node c => c.vertexCount + 1

def PlaneForest.vertexCount : PlaneForest → ℕ
  | .nil => 0
  | .cons t f => t.vertexCount + f.vertexCount
end

mutual
theorem PlaneTree.size_matches : ∀ t : PlaneTree, t.word.length = t.vertexCount
  | .node c => by simp only [PlaneTree.word,List.length_cons,PlaneTree.vertexCount, PlaneForest.size_matches c]

theorem PlaneForest.size_matches : ∀ f : PlaneForest, f.word.length = f.vertexCount
  | .nil => rfl
  | .cons t f => by simp only [PlaneForest.word,List.length_append,PlaneForest.vertexCount,
      PlaneTree.size_matches t,PlaneForest.size_matches f]
end

def PlaneSize (n m : ℕ) := {f : PlaneForest // f.count = m ∧ f.vertexCount = n}

noncomputable def sizedForestEquiv (n m : ℕ) : PlaneSize n m ≃ SizeClass n m := by
  let f (x : PlaneSize n m) : SizeClass n m :=
    ⟨x.val.word, x.val.size_matches.trans x.property.2, by simpa only [x.property.1] using x.val.valid⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    exact Subtype.ext (forestWord_injective (congrArg Subtype.val he))
  · intro w
    obtain ⟨g, hgm, hw⟩ := forestWord_surjective w.val m w.property.2
    exact ⟨⟨g,hgm,g.size_matches.symm.trans ((congrArg List.length hw).trans w.property.1)⟩,Subtype.ext hw⟩

theorem sizedForestEquiv_val (n m : ℕ) (f : PlaneSize n m) :
    (sizedForestEquiv n m f).val = f.val.word := rfl

instance (n m : ℕ) : Finite (PlaneSize n m) :=
  Finite.of_injective _ (sizedForestEquiv n m).injective

noncomputable instance (n m : ℕ) : Fintype (PlaneSize n m) := Fintype.ofFinite _

def degreeWeights (φ : ℕ → ℝ) (x : ℤ) : ℝ := φ (x+1).toNat

theorem degreeWeights_at (φ : ℕ → ℝ) (d : ℕ) : degreeWeights φ ((d : ℤ)-1) = φ d := by
  simp [degreeWeights]

mutual
def PlaneTree.weight (φ : ℕ → ℝ) : PlaneTree → ℝ
  | .node c => φ c.count * c.weight φ

def PlaneForest.weight (φ : ℕ → ℝ) : PlaneForest → ℝ
  | .nil => 1
  | .cons t f => t.weight φ * f.weight φ
end

mutual
theorem PlaneTree.weight_matches (φ : ℕ → ℝ) : ∀ t : PlaneTree,
    wordWeight (degreeWeights φ) t.word = t.weight φ
  | .node c => by
    change degreeWeights φ ((c.count : ℤ)-1) * wordWeight (degreeWeights φ) c.word = _
    rw [degreeWeights_at, PlaneForest.weight_matches φ c]
    rfl

theorem PlaneForest.weight_matches (φ : ℕ → ℝ) : ∀ f : PlaneForest,
    wordWeight (degreeWeights φ) f.word = f.weight φ
  | .nil => rfl
  | .cons t f => by
    rw [PlaneForest.word, wordWeight_append, PlaneTree.weight_matches φ t, PlaneForest.weight_matches φ f]
    rfl
end

noncomputable def planePartition (φ : ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ f : PlaneSize n m, f.val.weight φ

noncomputable def planeProbability (φ : ℕ → ℝ) (n m : ℕ) (P : PlaneSize n m → Prop) : ℝ := by
  classical
  exact (∑ f : PlaneSize n m, if P f then f.val.weight φ else 0) / planePartition φ n m

theorem planePartition_eq (φ : ℕ → ℝ) (n m : ℕ) :
    planePartition φ n m = partitionZ (degreeWeights φ) n m := by
  unfold planePartition partitionZ
  conv_rhs => rw [← Equiv.sum_comp (sizedForestEquiv n m)]
  apply Finset.sum_congr rfl
  intro f _
  rw [sizedForestEquiv_val,PlaneForest.weight_matches]

theorem planeProbability_eq (φ : ℕ → ℝ) (n m : ℕ) (P : SizeClass n m → Prop) :
    planeProbability φ n m (fun f => P (sizedForestEquiv n m f)) =
      weightedPr (degreeWeights φ) n m P := by
  classical
  unfold planeProbability weightedPr
  rw [planePartition_eq]
  congr 1
  conv_rhs => rw [← Equiv.sum_comp (sizedForestEquiv n m)]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hp : P (sizedForestEquiv n m f)
  · rw [ite_eq_left hp,ite_eq_left hp,sizedForestEquiv_val,PlaneForest.weight_matches]
  · rw [ite_eq_right hp,ite_eq_right hp]

theorem plane_tree_blocks (n m : ℕ) (f : PlaneSize n m) :
    (sizeBlocks (sizedForestEquiv n m f)).val = f.val.trees.map PlaneTree.word := by
  apply flatten_inj (sizeBlocks _).property.2.1
  · intro w hw
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hw
    exact t.valid
  · rw [sizeBlocks_flatten,sizedForestEquiv_val, ← f.val.word_eq_flatten]

/-- The probability in the actual recursive plane-forest model.  A singleton is the
one-vertex tree; preorder degree blocks are used only via the proved equivalence. -/
theorem zeroRadius_plane_forest (φ : ℕ → ℝ) (hnn : ∀ d, 0 ≤ φ d)
    (h0 : 0 < φ 0) (hz : ∀ r : ℝ, 0 < r → ¬ Summable (fun k : ℕ => φ k * r^k))
    (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hZ : ∀ t, 0 < planePartition φ (N t) m) :
    Tendsto (fun t => planeProbability φ (N t) m (fun f =>
      let w := sizedForestEquiv (N t) m f
      singletonCount w = m-1 ∧ ∃! i : Fin m,
        treeAt (sizeBlocks w) i ≠ [-1] ∧ (treeAt (sizeBlocks w) i).length = N t-m+1))
      atTop (𝓝 1) := by
  have H0 : 0 < degreeWeights φ (-1) := by simpa [degreeWeights] using h0
  have Hz' : ZeroRadius (degreeWeights φ) := by
    intro r hr
    simpa only [degreeWeights_at] using hz r hr
  have HZ' : ∀ t, 0 < partitionZ (degreeWeights φ) (N t) m := by
    intro t
    rw [← planePartition_eq]
    exact hZ t
  have H := zeroRadius_one_giant_tree (degreeWeights φ) (fun d => hnn _) H0 Hz' m hm N hN HZ'
  apply H.congr'
  exact Eventually.of_forall (fun t => (planeProbability_eq φ (N t) m (fun w =>
    singletonCount w = m-1 ∧ ∃! i : Fin m,
      treeAt (sizeBlocks w) i ≠ [-1] ∧ (treeAt (sizeBlocks w) i).length = N t-m+1)).symm)

end KiwiLean.Wave51_2


namespace KiwiLean.Wave51_2
open Filter Topology

def planeAt {n m : ℕ} (f : PlaneSize n m) (i : Fin m) : PlaneTree :=
  f.val.trees.get (Fin.cast ((f.val.count_eq_len.symm.trans f.property.1).symm) i)

theorem planeAt_word {n m : ℕ} (f : PlaneSize n m) (i : Fin m) :
    treeAt (sizeBlocks (sizedForestEquiv n m f)) i = (planeAt f i).word := by
  have H := plane_tree_blocks n m f
  have hi : i.val < f.val.trees.length := by
    rw [← f.val.count_eq_len,f.property.1]
    exact i.isLt
  have hi' : i.val < (sizeBlocks (sizedForestEquiv n m f)).val.length := by
    rw [(sizeBlocks (sizedForestEquiv n m f)).property.1]
    exact i.isLt
  have he := congrArg (fun l : List (List ℤ) => l[i.val]?) H
  rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by simpa using hi),
    List.getElem_map, Option.some_inj] at he
  exact he

theorem plane_leaf_iff (t : PlaneTree) : t.word = [-1] ↔ t.vertexCount = 1 := by
  constructor
  · intro h
    rw [← t.size_matches,h]
    rfl
  · intro h
    rw [← t.size_matches] at h
    have H := t.valid.2.1
    cases hw : t.word with
    | nil => simp [hw] at h
    | cons a r =>
      have hr : r = [] := List.length_eq_zero_iff.mp (by simpa [hw] using h)
      simp [hw,hr] at H
      simp [hr,H]

noncomputable def planeLeafCount {n m : ℕ} (f : PlaneSize n m) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => (planeAt f i).vertexCount = 1)).card

theorem singletonCount_plane {n m : ℕ} (f : PlaneSize n m) :
    singletonCount (sizedForestEquiv n m f) = planeLeafCount f := by
  unfold singletonCount planeLeafCount leafTrees
  congr 1
  ext i
  simp [planeAt_word,plane_leaf_iff]

/-- Problem 3.4 in the recursive simply generated forest model, in the stronger
form that all but one component are singletons and its size is exactly n-m+1. -/
theorem zeroRadius_plane_forest_vertices (φ : ℕ → ℝ) (hnn : ∀ d, 0 ≤ φ d)
    (h0 : 0 < φ 0) (hz : ∀ r : ℝ, 0 < r → ¬ Summable (fun k : ℕ => φ k * r^k))
    (m : ℕ) (hm : 0 < m) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (hZ : ∀ t, 0 < planePartition φ (N t) m) :
    Tendsto (fun t => planeProbability φ (N t) m (fun f =>
      planeLeafCount f = m-1 ∧ ∃! i : Fin m,
        (planeAt f i).vertexCount ≠ 1 ∧ (planeAt f i).vertexCount = N t-m+1))
      atTop (𝓝 1) := by
  have he (t : PlaneTree) : t.word ≠ [-1] ↔ t.vertexCount ≠ 1 := not_congr (plane_leaf_iff t)
  simpa only [singletonCount_plane, planeAt_word, he, PlaneTree.size_matches] using
    zeroRadius_plane_forest φ hnn h0 hz m hm N hN hZ

end KiwiLean.Wave51_2
