# R418: the three singleton criteria from finite labelled liminf

Strict intermediate theorem, not a Cameron root-limit badge. For any actual oligomorphic permutation group on an infinite domain, a finite factorial-normalized labelled liminf forces all three finite-transport consequences: no double singleton break, one cut with at most one exceptional term on an endless dense row, and singleton-to-joint indiscernibility for arbitrary endless subrows. Finite named tuples are treated as finite groups of original points; no extra growth hypothesis on a tuple sort is used.

In particular, an actual failure of endless triviality is reduced to two real parameters over a finite named base, yields transported finite functional marker tables, is compactified to an integer-indexed jointly indiscernible family, and contradicts the finite labelled liminf via its rigid square. No BL criterion is postulated. The BBH quotient classification, enumeration and assembly steps are separate.

## Reproduction

The following 32 local source files are the complete transitive import closure of `KiwiLean.R418.EndlessTriviality`. Restore every `lean` block to its heading path relative to `formalization/`, keeping its terminal newline. Build in displayed dependency order (Lean 4.35.0, pinned mathlib) with `-j1 -DwarningAsError=true --error=hasSorry`. Manifest fingerprints were compared to the same source and `.olean` files and all imported objects are at least as old as their consumers; this is a staged replay, not an independent clean rebuild. All six key axiom receipts were checked against this source.

### Manifest

```json
{
  "terminal": "KiwiLean.R418.EndlessTriviality",
  "strict_flags": [
    "-j1",
    "-DwarningAsError=true",
    "--error=hasSorry"
  ],
  "scope": "Only the three singleton consequences for actual oligomorphic groups of finite labelled liminf; not the BBH structure theorem, unlabelled growth or end-to-end Cameron.",
  "source_and_object_sha256": {
    "KiwiLean.R418.Compression": {
      "source_sha256": "03268480c922374947145da5d11dabda5e5dff01472edb9ab0b481da3ae77c47",
      "object_sha256": "54453ad99539b99f1403a1aed6d012d4cc84bc701e6eb2afb5b448277da8bb5b"
    },
    "KiwiLean.R418.Assembly": {
      "source_sha256": "69389aa8d956de342b50059172078ee15b2965ef23f7335dcc005cadddb4383a",
      "object_sha256": "56997db37fda339372c15fd7ddade9d424d5ccd110475a704d15097e38f078d9"
    },
    "KiwiLean.R418.FinitePalette": {
      "source_sha256": "a30b580049d053d229baafa8fb41c40e6e8109c815669eb2baaf8a5d46756ae7",
      "object_sha256": "eba24c8e16c255f1d930cdede6e2d82000320cc152f4e4dd418fcac92154ec76"
    },
    "KiwiLean.R052.Ramsey": {
      "source_sha256": "7e7a50913e9c7947dcc992542150427ae716f79b5a0144781f390a5fd1d0771d",
      "object_sha256": "b7f015bb2f81f4c1f8a9b322925664c5defb2a91565af309c674ca02bc3f6a76"
    },
    "KiwiLean.R418.ExteriorRamsey": {
      "source_sha256": "e59e395ff4c66dccef5ec2834a026f217d140b664b11a4d52b110a39a73641bb",
      "object_sha256": "c7edf637988c7bb0c26c005b53d00bb78f3123afea6661eca794dba97bf7f3c7"
    },
    "KiwiLean.R418.CanonicalOrbitTypes": {
      "source_sha256": "4dbbe9447f9cf5318c7837a79ae6ddd6a4f5e837753e1c64aa916c5b5a63c79f",
      "object_sha256": "2eb7de90345049861dc46dc97750cea0507aa794621c3faa05532264e949accf"
    },
    "KiwiLean.R418.CutProfileBase": {
      "source_sha256": "b23734b5758c57675ee3928282204af40ce25bc1cd2be6b08ed0f3598919bef0",
      "object_sha256": "d4a5f2ef8501f559a789a8c856379cf4b1b94edca1ad4e690eed337bdfdb1f06"
    },
    "KiwiLean.R418.MutualCutBridge": {
      "source_sha256": "6a5a6fdaabe2d1b339495cfb7ba4e199ec272c959cc00f4939bdc97696c6c68b",
      "object_sha256": "5078ebc1749d53115da4d9b949c7b468aecb359e308ff22e07e47dc112da43fa"
    },
    "KiwiLean.R418.SingletonCutBase": {
      "source_sha256": "b6078e4ed2a8360bb238cc5b9ebb8ad868eed22395a18ca38f2e83d0288f179d",
      "object_sha256": "179d95f92b88acaa65a739c1fa5504fbf855d4f7eb12e20cfd517d1b3b3ea53e"
    },
    "KiwiLean.R418.SingletonCriteriaBase": {
      "source_sha256": "ea8fc5e24c03d8196c8e36b450de09dd79d6734d2f2fb9872cf17b1622619420",
      "object_sha256": "0a4c73dff4d9c3683cbd401607cdf59fcb41a1fa2345d25aea182990061e4cad"
    },
    "KiwiLean.R418.ActualOrbitExtension": {
      "source_sha256": "1b66d7c99756e265b4b5f1252b04d5b74c389834e4fb6b1716b7c714cc419147",
      "object_sha256": "f9221af06a3f135f72c879f3570d5c49eb17be550b924f5734218ec4ed7c56c8"
    },
    "KiwiLean.R418.TupleCodingGrid": {
      "source_sha256": "d3fc2bf3a66dbe2be0e85469b165c081ad8693803ba6e435aa16faf75cbc8e9d",
      "object_sha256": "78ee2be6542e469295554bdcc80d68f11da9eb26dc63304b49519d7025c8a0ae"
    },
    "KiwiLean.R418.HiddenParameterOrder": {
      "source_sha256": "6100c8a90c8876e6fc61c69d08712da4fc0713a0f79931210d5b14c47ad46997",
      "object_sha256": "4d767012618b400322f0edbbd5adefe4699faa060a975f275b11fc8bcec16d6a"
    },
    "KiwiLean.R418.MarkerEntropy": {
      "source_sha256": "bbbe3f9ea265d88282424a1765d0eaa2caeeb24719cb0a00c9e326bd6dceacd0",
      "object_sha256": "d51682ce981916d644ff81b62af79a286daf3caee262fed9caba7d1d8a4234ac"
    },
    "KiwiLean.R418.GrowthLimit": {
      "source_sha256": "2098a8524abe1b2fc49892c770dad8bf65ce144831add736ddd3821334ddcf46",
      "object_sha256": "b49532af52fd0feffea5129b3ccebc5a66d317b03bd313f40418281a3b26e34e"
    },
    "KiwiLean.R418.StrideLowerRate": {
      "source_sha256": "df288550e15ac215d44389b9fb08f1967c16bcca1506de50bdbf44ff1c2962e2",
      "object_sha256": "c13a5d769f3fc6e8a8f6c92eed79cb8d155ebd84a40755beb598259052c15a6b"
    },
    "KiwiLean.R418.AnchoredShuffle": {
      "source_sha256": "88a70c35b13f354f357b6cc086fd6037fe5503567ff425cc268ef882198c8440",
      "object_sha256": "c1d3d64610872fcc1ab440d2316ee4a6c29ee787ea523a7186f078d9331ece32"
    },
    "KiwiLean.R418.NormalizedOrbitBounds": {
      "source_sha256": "e34523cf3554484e84b36665de2d206f79cbaa2938c87e9d89758b74777ecf1a",
      "object_sha256": "69e5df3d655b87098a8b3ec87d391e56e09a93d5c42c0b5c435079c512fe0f47"
    },
    "KiwiLean.R418.HiddenOrderGrowth": {
      "source_sha256": "d1af369dba1cc122c7df78b0b6a8b189dc7191a60362025a81774b73a1ac559c",
      "object_sha256": "ed1b9d956fb96e6d248b03b5c2e97a861e22d12e4ee99f5263fba181149e72d5"
    },
    "KiwiLean.R418.TupleCodingGrowth": {
      "source_sha256": "3de1ae7454c58549bae52d26954186ccb0fe41d6fd03a4a49429688d7d188233",
      "object_sha256": "24829217e90bd0b5b6b738a442eae6f8e6a8d77dba060aa0e8cb7b3c35001ae6"
    },
    "KiwiLean.R418.SingletonCutTools": {
      "source_sha256": "2932e00c3c200a4ce639a1cac79d919129f65dc3dc6a6f31c8c5318c230b4b27",
      "object_sha256": "d9ea27c2edc6c93a5a4af750c506d600444d2068ca95dea638551cc584742431"
    },
    "KiwiLean.R418.SingletonCut": {
      "source_sha256": "b350b18f0794eed7bdf799a03c9dba579a924c50413131cd8ce3ac585ced6f5a",
      "object_sha256": "891433d7ee1d11796c73fb6c159223691a3cfe48fc4f3240276c5ff3714e86a7"
    },
    "KiwiLean.R418.DiagonalMarkerData": {
      "source_sha256": "c55c6681ab3cc346f7d7120a7138be48e913e96ad1b78459428d692dc867c7d6",
      "object_sha256": "86e3a7bda4443859dafc3de85bfcb74e947e743bfa1ff419e85ee85675aec888"
    },
    "KiwiLean.R418.FiniteInvariantFormulas": {
      "source_sha256": "0bb5ca65648f620be3acf8bdbe7a3d8bef387d82383fb3555a002d8d51394985",
      "object_sha256": "16bff3ae674a4767505aff5a204ead78cb4de4118053d16e08df741889d1f877"
    },
    "KiwiLean.R418.OrbitCompactness": {
      "source_sha256": "0cf80ab4c124e9a228729893d8cfa5f944e8e1725594107d0e7d696dc18f314e",
      "object_sha256": "cf7beb5cd83b901b96cea8b698fd79322f797c4d8acda8972683aae3272c9d78"
    },
    "KiwiLean.R418.DenseIndiscernibleCopy": {
      "source_sha256": "5c427d59c8a44c145c9593feddf735ae46431bed7d374e0e4667126632b0278e",
      "object_sha256": "999a93a3458baeaf929cb01f842c8e594f1a8e344ae4913652510e8076b8a888"
    },
    "KiwiLean.R418.NamedTupleDenseStretch": {
      "source_sha256": "9303b2b315c997487a8e702bbbd0383a3890cda734dedd74f7a063a6da959ea3",
      "object_sha256": "15acee99380eeb4b9e7210213dcfde35430cb0b06a1c2cd50acd2e0fe289ae24"
    },
    "KiwiLean.R418.DiagonalCrossedShifts": {
      "source_sha256": "f66fa939646947ae99496f156fa307c71cb9963211810d2f4921af8d8135874c",
      "object_sha256": "849fdf289699d08cee1f2ce6240c72ae05dc1f0baa4611fcf65d3dfc35a34ee6"
    },
    "KiwiLean.R418.SingletonSwitches": {
      "source_sha256": "d265b9df51ca59d721b1cd97c5a8a4b89c79e68f76acca2f531539b77f5580ff",
      "object_sha256": "0102bafb04abc9e90cd3b01186370b9a1ce01d29fd78977928459674a4a495cc"
    },
    "KiwiLean.R418.MarkerFamilyExtraction": {
      "source_sha256": "ea678fc36d2e2aa9f2a05c2e2bdd5f6f6de45d43c3064df6d464581e547d287b",
      "object_sha256": "948a860ec8343308c6d989af8c5c1494df3a4859587f5271b623ae67a98f6a31"
    },
    "KiwiLean.R418.SingletonDichotomy": {
      "source_sha256": "714ba0bb56129d1843b1088e35828620e475fe3175912e5f130faba8272505d4",
      "object_sha256": "9ee7da1f89d8386805634083a4112c5b5d6fd736cb8ec4866b6abf0eddb8fb52"
    },
    "KiwiLean.R418.EndlessTriviality": {
      "source_sha256": "9a3c5a8121339a61a71466bea3239878d2be610e9fbf9ac1a91d94b47800336c",
      "object_sha256": "53af0f4970c731f08595be824f7c239b439a0f379d2d80ea23c4ad963e0c3f27"
    }
  }
}
```

### Six reported stages

```json
{
  "as_of": "2026-12-23T02:06:11.077549+00:00",
  "complete_named_criteria": true,
  "scope": "Only the three singleton consequences for actual oligomorphic groups of finite labelled liminf; not the BBH structure theorem, unlabelled growth or end-to-end Cameron.",
  "checks": [
    {
      "module": "SingletonDichotomy",
      "terminal": "finite_labelled_liminf_no_double_break",
      "source_sha256": "714ba0bb56129d1843b1088e35828620e475fe3175912e5f130faba8272505d4",
      "olean_sha256": "9ee7da1f89d8386805634083a4112c5b5d6fd736cb8ec4866b6abf0eddb8fb52",
      "log": "R418-SingletonDichotomy-singleton.log"
    },
    {
      "module": "SingletonCut",
      "terminal": "finite_labelled_liminf_one_cut",
      "source_sha256": "b350b18f0794eed7bdf799a03c9dba579a924c50413131cd8ce3ac585ced6f5a",
      "olean_sha256": "891433d7ee1d11796c73fb6c159223691a3cfe48fc4f3240276c5ff3714e86a7",
      "log": "R418-SingletonCut-singleton.log"
    },
    {
      "module": "NamedTupleDenseStretch",
      "terminal": "hereditary_tuple_row_em",
      "source_sha256": "9303b2b315c997487a8e702bbbd0383a3890cda734dedd74f7a063a6da959ea3",
      "olean_sha256": "15acee99380eeb4b9e7210213dcfde35430cb0b06a1c2cd50acd2e0fe289ae24",
      "log": "R418-NamedTupleDenseStretch-singleton.log"
    },
    {
      "module": "MarkerFamilyExtraction",
      "terminal": "nontrivial_endless_gives_diagonal",
      "source_sha256": "ea678fc36d2e2aa9f2a05c2e2bdd5f6f6de45d43c3064df6d464581e547d287b",
      "olean_sha256": "948a860ec8343308c6d989af8c5c1494df3a4859587f5271b623ae67a98f6a31",
      "log": "R418-MarkerFamilyExtraction-mark-r3.log"
    },
    {
      "module": "DiagonalCrossedShifts",
      "terminal": "diagonal_marker_liminf_top",
      "source_sha256": "f66fa939646947ae99496f156fa307c71cb9963211810d2f4921af8d8135874c",
      "olean_sha256": "849fdf289699d08cee1f2ce6240c72ae05dc1f0baa4611fcf65d3dfc35a34ee6",
      "log": "R418-DiagonalCrossedShifts-mark-fresh.log"
    },
    {
      "module": "EndlessTriviality",
      "terminal": "finite_labelled_liminf_singleton_criteria",
      "source_sha256": "9a3c5a8121339a61a71466bea3239878d2be610e9fbf9ac1a91d94b47800336c",
      "olean_sha256": "53af0f4970c731f08595be824f7c239b439a0f379d2d80ea23c4ad963e0c3f27",
      "log": "R418-EndlessTriviality-mark-fresh.log"
    }
  ]
}
```

## `KiwiLean/R418/Compression.lean`

```lean
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Push

/-! Finite connected-patch compression, the combinatorial heart of R418 §5.
The hypothesis `Transfers` is the output of the separate model-theoretic transfer lemma;
this file does not establish that hypothesis for all oligomorphic actions. -/
namespace KiwiLean.R418

open Set

variable {α : Type*}

/-- On any prescribed finite set of points, transport the points in S into T and
fix all points outside S. The permitted transport is an element of G. -/
def Transfers (G : Subgroup (Equiv.Perm α)) (S T : Set α) : Prop :=
  ∀ W : Finset α, ∃ g ∈ G, ∀ x ∈ W, (x ∈ S → g x ∈ T) ∧ (x ∉ S → g x = x)

/-- Edges of the finite patch-intersection graph. -/
def PatchEdge (F : Finset (Set α)) (S T : Set α) : Prop :=
  S ∈ F ∧ T ∈ F ∧ (S ∩ T).Nonempty

def PatchConnected (F : Finset (Set α)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, Relation.ReflTransGen (PatchEdge F) S T

lemma edge_ne_of_two {F : Finset (Set α)} (hF : PatchConnected F)
    {S T : Set α} (hS : S ∈ F) (hT : T ∈ F) (hne : S ≠ T) :
    ∃ P Q, P ≠ Q ∧ PatchEdge F P Q := by
  have h := hF S hS T hT
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail b c hab hbc ih =>
    by_cases hne' : b = c
    · subst c; exact ih hbc.1 hne
    · exact ⟨b, c, hne', hbc⟩

lemma image_patch_connected {F F' : Finset (Set α)} (hF : PatchConnected F)
    (φ : Set α → Set α)
    (hsurj : ∀ Q ∈ F', ∃ P ∈ F, φ P = Q)
    (hedge : ∀ P Q, PatchEdge F P Q →
      φ P = φ Q ∨ PatchEdge F' (φ P) (φ Q)) : PatchConnected F' := by
  intro S hS T hT
  obtain ⟨P, hP, rfl⟩ := hsurj S hS
  obtain ⟨Q, hQ, rfl⟩ := hsurj T hT
  exact Relation.ReflTransGen.lift' (p := PatchEdge F') φ (fun x y hxy => by
    change Relation.ReflTransGen (PatchEdge F') (φ x) (φ y)
    rcases hedge x y hxy with e | e
    · rw [e]
    · exact Relation.ReflTransGen.single e) P Q (hF P hP Q hQ)


/-- The oriented contraction step from R418, Lemma 4. Every edge is witnessed
by a selected point; transfer all selected points in one operation. -/
lemma contract {G : Subgroup (Equiv.Perm α)} {patches : Set (Set α)}
    (hinv : ∀ g ∈ G, ∀ P ∈ patches, g '' P ∈ patches)
    {F : Finset (Set α)} (hF : PatchConnected F)
    (hpatch : ∀ P ∈ F, P ∈ patches)
    {U D : Finset α}
    (hcover : ∀ x ∈ U, ∃ P ∈ F, x ∈ P)
    (hD : ∀ P ∈ F, ∀ d ∈ D, d ∉ P)
    {S T : Set α} (hST : PatchEdge F S T) (hne : S ≠ T)
    (htr : Transfers G S T) :
    ∃ (F' : Finset (Set α)) (g : Equiv.Perm α),
      g ∈ G ∧ F'.Nonempty ∧ F'.card < F.card ∧ PatchConnected F' ∧
      (∀ P ∈ F', P ∈ patches) ∧
      (∀ x ∈ U, ∃ P ∈ F', g x ∈ P) ∧
      (∀ P ∈ F', ∀ d ∈ D, d ∉ P) ∧
      (∀ d ∈ D, g d = d) := by
  classical
  let E := (F.product F).filter (fun pq => (pq.1 ∩ pq.2).Nonempty)
  let w : Set α × Set α → α := fun pq =>
    if h : (pq.1 ∩ pq.2).Nonempty then h.some else hST.2.2.some
  let W := (U ∪ D) ∪ E.image w
  obtain ⟨g, hg, hmove⟩ := htr W
  let φ : Set α → Set α := fun P => if P = S ∨ P = T then T else g '' P
  let F' := F.image φ
  have hφS : φ S = T := by simp [φ]
  have hφT : φ T = T := by simp [φ]
  have hφmem : ∀ P ∈ F, φ P ∈ F' := fun P hP => Finset.mem_image_of_mem φ hP
  have hφW : ∀ P : Set α, ∀ x ∈ W, x ∈ P → g x ∈ φ P := by
    intro P x hx hxP
    by_cases hPS : P = S
    · subst P; rw [hφS]; exact (hmove x hx).1 hxP
    by_cases hPT : P = T
    · subst P; rw [hφT]
      by_cases hxS : x ∈ S
      · exact (hmove x hx).1 hxS
      · rw [(hmove x hx).2 hxS]; exact hxP
    · simpa [φ, hPS, hPT] using hxP
  have hdFix : ∀ d ∈ D, g d = d := by
    intro d hd
    exact (hmove d (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hd))))).2
      (hD S hST.1 d hd)
  refine ⟨F', g, hg, ⟨T, hφS ▸ hφmem S hST.1⟩, ?_, ?_, ?_, ?_, ?_, hdFix⟩
  · apply lt_of_le_of_ne (Finset.card_image_le)
    intro heq
    have hinj := Finset.card_image_iff.mp heq
    exact hne (hinj hST.1 hST.2.1 (hφS.trans hφT.symm))
  · apply image_patch_connected hF φ
    · intro P hP
      exact Finset.mem_image.mp hP
    · intro P Q hedge
      right
      have he : (P,Q) ∈ E := by
        simp [E, hedge.1, hedge.2.1, hedge.2.2]
      have hw : w (P,Q) ∈ P ∩ Q := by
        simp only [w, hedge.2.2, dite_true]
        exact hedge.2.2.some_mem
      have hW : w (P,Q) ∈ W :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem w he))
      exact ⟨hφmem P hedge.1, hφmem Q hedge.2.1,
        ⟨g (w (P,Q)), hφW P _ hW hw.1, hφW Q _ hW hw.2⟩⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    by_cases h : Q = S ∨ Q = T
    · simpa [φ, h] using hpatch T hST.2.1
    · simpa [φ, h] using hinv g hg Q (hpatch Q hQ)
  · intro x hx
    obtain ⟨P, hP, hxP⟩ := hcover x hx
    exact ⟨φ P, hφmem P hP, hφW P x
      (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))) hxP⟩
  · intro P hP d hd
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    by_cases h : Q = S ∨ Q = T
    · simpa [φ, h] using hD T hST.2.1 d hd
    · intro hmem
      obtain ⟨x, hxQ, hxd⟩ := (show d ∈ g '' Q by simpa [φ, h] using hmem)
      have hxd' : x = d := g.injective (hxd.trans (hdFix d hd).symm)
      exact hD Q hQ d hd (hxd' ▸ hxQ)

/-- A finite connected cover of data by patches can be compressed into a single
patch while fixing prescribed points outside the cover. No global splitting of
stabilizers is needed. This is precisely the finite compression statement in
R418 Lemma 4 after a finite cover is chosen. -/
theorem finite_connected_compression (G : Subgroup (Equiv.Perm α))
    (patches : Set (Set α))
    (hinv : ∀ g ∈ G, ∀ P ∈ patches, g '' P ∈ patches)
    (htransfer : ∀ S T, S ∈ patches → T ∈ patches → (S ∩ T).Nonempty →
      Transfers G S T ∨ Transfers G T S)
    (F : Finset (Set α)) (hFne : F.Nonempty) (hF : PatchConnected F)
    (hpatch : ∀ P ∈ F, P ∈ patches) (U D : Finset α)
    (hcover : ∀ x ∈ U, ∃ P ∈ F, x ∈ P)
    (hD : ∀ P ∈ F, ∀ d ∈ D, d ∉ P) :
    ∃ (P : Set α) (g : Equiv.Perm α), P ∈ patches ∧ g ∈ G ∧
      (∀ x ∈ U, g x ∈ P) ∧ (∀ d ∈ D, d ∉ P) ∧ (∀ d ∈ D, g d = d) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F U with
  | h n ih =>
    obtain ⟨S, hS⟩ := hFne
    by_cases hall : ∀ T ∈ F, S = T
    · refine ⟨S, 1, hpatch S hS, G.one_mem, ?_, hD S hS, by simp⟩
      intro x hx
      obtain ⟨T, hT, hxT⟩ := hcover x hx
      simpa [← hall T hT] using hxT
    · push Not at hall
      obtain ⟨T, hT, hne⟩ := hall
      obtain ⟨A,B,hABne,hAB⟩ := edge_ne_of_two hF hS hT hne
      have hBA : PatchEdge F B A := ⟨hAB.2.1, hAB.1, by simpa [Set.inter_comm] using hAB.2.2⟩
      obtain ⟨F',g,hg,hne',hcard,hconn,hpatch',hcov',hD',hfix⟩ :=
        (htransfer A B (hpatch A hAB.1) (hpatch B hAB.2.1) hAB.2.2).elim
          (fun ht => contract hinv hF hpatch hcover hD hAB hABne ht)
          (fun ht => contract hinv hF hpatch hcover hD hBA hABne.symm ht)
      have hnewcov : ∀ y ∈ U.image g, ∃ P ∈ F', y ∈ P := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hcov' x hx
      obtain ⟨P,k,hP,hk,hkU,hkD,hkfix⟩ := ih F'.card (hn ▸ hcard) F' hne' hconn hpatch'
        (U.image g) hnewcov hD' rfl
      refine ⟨P,k*g,hP,G.mul_mem hk hg,?_,hkD,?_⟩
      · intro x hx
        simpa using hkU (g x) (Finset.mem_image_of_mem g hx)
      · intro d hd
        change k (g d) = d
        rw [hfix d hd, hkfix d hd]

end KiwiLean.R418
```

## `KiwiLean/R418/Assembly.lean`

```lean
import KiwiLean.R418.Compression
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic

/-! Simultaneous local-to-global orbit matching for R418 §§7–8.
Local types are compared over every finite part of the exterior; no element of
the group fixing the entire exterior is presumed to exist. -/
namespace KiwiLean.R418

variable {α ι : Type*} [Fintype ι]

/-- The exact equivalence tested over finite exterior sets, for tuples. -/
def ExteriorTupleTypeEq (G : Subgroup (Equiv.Perm α)) (C : Set α) {n : ℕ}
    (x y : Fin n → α) : Prop :=
  ∀ D : Finset α, (∀ d ∈ D, d ∉ C) → ∃ g ∈ G,
    (∀ d ∈ D, g d = d) ∧ (∀ j, g (x j) = y j)

/-- The exact equivalence tested over finite exterior sets, for unordered
finite sets. -/
def ExteriorSetTypeEq (G : Subgroup (Equiv.Perm α)) (C : Set α)
    (x y : Finset α) : Prop :=
  ∀ D : Finset α, (∀ d ∈ D, d ∉ C) → ∃ g ∈ G,
    (∀ d ∈ D, g d = d) ∧ (∀ z : α, (∃ w ∈ x, g w = z) ↔ z ∈ y)

/-- Matching one component at a time proves that agreement of exterior tuple
types on every component implies agreement of the global labelled orbit. -/
theorem assemble_tuple_types (G : Subgroup (Equiv.Perm α)) (C : ι → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (n : ι → ℕ) (x y : ∀ i, Fin (n i) → α)
    (hx : ∀ i j, x i j ∈ C i) (hy : ∀ i j, y i j ∈ C i)
    (he : ∀ i, ExteriorTupleTypeEq G (C i) (x i) (y i)) :
    ∃ g ∈ G, ∀ i j, g (x i j) = y i j := by
  classical
  have step (S : Finset ι) : ∃ g ∈ G, ∀ i j,
      g (x i j) = if i ∈ S then y i j else x i j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      let D := (Finset.univ.erase a).biUnion (fun i =>
        Finset.univ.image (x i) ∪ Finset.univ.image (y i))
      have hd : ∀ d ∈ D, d ∉ C a := by
        intro d h hdC
        obtain ⟨i,hi,hd'⟩ := Finset.mem_biUnion.mp h
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        rcases Finset.mem_union.mp hd' with hd' | hd'
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd'
          exact Set.disjoint_left.mp (hdisj i a hia) (hx i j) hdC
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd'
          exact Set.disjoint_left.mp (hdisj i a hia) (hy i j) hdC
      have hxD : ∀ i, i ≠ a → ∀ j, x i j ∈ D := by
        intro i hi j
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      have hyD : ∀ i, i ≠ a → ∀ j, y i j ∈ D := by
        intro i hi j
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      obtain ⟨k,hk,hfix,hmatch⟩ := he a D hd
      refine ⟨k*g,G.mul_mem hk hg,?_⟩
      intro i j
      change k (g (x i j)) = _
      rw [hg']
      by_cases hia : i = a
      · subst i; simp [ha,hmatch]
      · simp only [Finset.mem_insert,hia,false_or]
        by_cases hiS : i ∈ S
        · simp only [hiS,ite_true]; exact hfix _ (hyD i hia j)
        · simp only [hiS,ite_false]; exact hfix _ (hxD i hia j)
  obtain ⟨g,hg,hg'⟩ := step Finset.univ
  exact ⟨g,hg,by simpa using hg'⟩

/-- Matching one component at a time also works for unordered finite sets,
where the automorphism need only carry each set onto its partner. -/
theorem assemble_set_types (G : Subgroup (Equiv.Perm α)) (C : ι → Set α)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (x y : ι → Finset α)
    (hx : ∀ i z, z ∈ x i → z ∈ C i) (hy : ∀ i z, z ∈ y i → z ∈ C i)
    (he : ∀ i, ExteriorSetTypeEq G (C i) (x i) (y i)) :
    ∃ g ∈ G, ∀ i z, (∃ w ∈ x i, g w = z) ↔ z ∈ y i := by
  classical
  have step (S : Finset ι) : ∃ g ∈ G, ∀ i z,
      (∃ w ∈ x i, g w = z) ↔ z ∈ if i ∈ S then y i else x i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,G.one_mem,by simp⟩
    | @insert a S ha ih =>
      obtain ⟨g,hg,hg'⟩ := ih
      let D := (Finset.univ.erase a).biUnion (fun i => x i ∪ y i)
      have hd : ∀ d ∈ D, d ∉ C a := by
        intro d h hdC
        obtain ⟨i,hi,hd'⟩ := Finset.mem_biUnion.mp h
        have hia : i ≠ a := (Finset.mem_erase.mp hi).1
        rcases Finset.mem_union.mp hd' with hd' | hd'
        · exact Set.disjoint_left.mp (hdisj i a hia) (hx i d hd') hdC
        · exact Set.disjoint_left.mp (hdisj i a hia) (hy i d hd') hdC
      have hxD : ∀ i, i ≠ a → ∀ z ∈ x i, z ∈ D := by
        intro i hi z hz
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_left _ hz⟩
      have hyD : ∀ i, i ≠ a → ∀ z ∈ y i, z ∈ D := by
        intro i hi z hz
        exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩,
          Finset.mem_union_right _ hz⟩
      obtain ⟨k,hk,hfix,hmatch⟩ := he a D hd
      refine ⟨k*g,G.mul_mem hk hg,?_⟩
      intro i z
      have hcomposition : (∃ w ∈ x i, (k*g) w = z) ↔
        (∃ w ∈ if i ∈ S then y i else x i, k w = z) := by
        constructor
        · rintro ⟨w,hw,heq⟩
          exact ⟨g w,(hg' i _).mp ⟨w,hw,rfl⟩,heq⟩
        · rintro ⟨w,hw,heq⟩
          obtain ⟨u,hu,egu⟩ := (hg' i _).mpr hw
          exact ⟨u,hu,by change k (g u) = z; rw [egu,heq]⟩
      rw [hcomposition]
      by_cases hia : i = a
      · subst i; simpa [ha] using hmatch z
      · simp only [Finset.mem_insert,hia,false_or]
        by_cases hiS : i ∈ S
        · simp only [hiS,ite_true]
          constructor
          · rintro ⟨w,hw,rfl⟩
            simpa [hfix w (hyD i hia w hw)] using hw
          · intro hz
            exact ⟨z,hz,hfix z (hyD i hia z hz)⟩
        · simp only [hiS,ite_false]
          constructor
          · rintro ⟨w,hw,rfl⟩
            simpa [hfix w (hxD i hia w hw)] using hw
          · intro hz
            exact ⟨z,hz,hfix z (hxD i hia z hz)⟩
  obtain ⟨g,hg,hg'⟩ := step Finset.univ
  exact ⟨g,hg,by simpa using hg'⟩

end KiwiLean.R418
```

## `KiwiLean/R418/FinitePalette.lean`

```lean
import KiwiLean.R418.Assembly
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Push


/-! R418 §§5 and 7: an upper bound uniform in every *finite* parameter
set bounds the full exterior palette. This does not assert an automorphism
fixing an infinite exterior. -/
namespace KiwiLean.R418

variable {X E α γ : Type*}

private def jointRelation (R : Finset E → Setoid X) : Setoid X where
  r x y := ∀ D, (R D).r x y
  iseqv := ⟨fun x D => (R D).refl x, fun h D => (R D).symm (h D),
    fun h k D => (R D).trans (h D) (k D)⟩

/-- Pairwise distinguishability over possibly different finite parameter
sets implies distinguishability over a *single* finite parameter set. Thus
one bound K on all finite quotients gives a K-colouring of their intersection
which detects exactly the complete exterior type. -/
theorem finite_exterior_palette (R : Finset E → Setoid X)
    (restrict : ∀ D D' : Finset E, D ⊆ D' → ∀ {x y}, (R D').r x y → (R D).r x y)
    (K : ℕ) (bound : ∀ D, ∀ f : Fin (K+1) → X,
      ∃ i j, i ≠ j ∧ (R D).r (f i) (f j)) :
    ∃ c : X → Fin K, ∀ x y, c x = c y ↔ ∀ D, (R D).r x y := by
  classical
  let Q := Quotient (jointRelation R)
  have fine (f : Fin (K+1) → X) : ∃ i j, i ≠ j ∧ ∀ D, (R D).r (f i) (f j) := by
    by_contra! hn
    have witnesses (i j : Fin (K+1)) :
        ∃ D : Finset E, i ≠ j → ¬(R D).r (f i) (f j) := by
      by_cases h : i = j
      · exact ⟨∅,fun hij => (hij h).elim⟩
      · exact (hn i j h).imp (fun _ hw _ => hw)
    choose d hd using witnesses
    let U : Finset E := Finset.univ.biUnion (fun i => Finset.univ.biUnion (d i))
    have cover (i j : Fin (K+1)) : d i j ⊆ U := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hv⟩⟩
    obtain ⟨i,j,hij,hU⟩ := bound U f
    exact hd i j hij (restrict _ _ (cover i j) hU)
  have noembed : ∀ f : Fin (K+1) → Q, ¬Function.Injective f := by
    intro f hf
    obtain ⟨i,j,hij,h⟩ := fine (fun i => (f i).out)
    have hq : Quotient.mk (jointRelation R) (f i).out =
        Quotient.mk (jointRelation R) (f j).out := Quotient.sound h
    exact hij (hf (by simpa only [Quotient.out_eq] using hq))
  have : Finite Q := not_infinite_iff_finite.mp (by
    intro hinf
    let : Infinite Q := hinf
    exact (noembed (fun i => Infinite.natEmbedding Q i.val))
      ((Infinite.natEmbedding Q).injective.comp Fin.val_injective))
  let : Fintype Q := Fintype.ofFinite _
  have small : Fintype.card Q ≤ K := by
    by_contra! h
    let f := (Fin.castLEEmb h).trans (Fintype.equivFin Q).symm.toEmbedding
    exact noembed f f.injective
  let e := (Fintype.equivFin Q).toEmbedding.trans (Fin.castLEEmb small)
  refine ⟨fun x => e (Quotient.mk (jointRelation R) x), fun x y => ?_⟩
  exact e.injective.eq_iff.trans Quotient.eq

/-- Two indexed tuples lie in the same pointwise-stabilizer orbit of D. -/
def MatchOrbit (G : Subgroup (Equiv.Perm α)) (D : Finset α) (x y : γ → α) : Prop :=
  ∃ g ∈ G, (∀ a ∈ D, g a = a) ∧ ∀ i, g (x i) = y i

theorem MatchOrbit.refl (G : Subgroup (Equiv.Perm α)) (D : Finset α) (x : γ → α) :
    MatchOrbit G D x x := ⟨1,G.one_mem,by simp,by simp⟩

theorem MatchOrbit.symm {G : Subgroup (Equiv.Perm α)} {D : Finset α} {x y : γ → α}
    (h : MatchOrbit G D x y) : MatchOrbit G D y x := by
  obtain ⟨g,hg,hD,hy⟩ := h
  refine ⟨g⁻¹,G.inv_mem hg,?_,?_⟩
  · intro a ha
    apply g.injective
    change g (g.symm a) = g a
    rw [Equiv.apply_symm_apply]
    exact (hD a ha).symm
  · intro i
    rw [← hy i]; simp

theorem MatchOrbit.trans {G : Subgroup (Equiv.Perm α)} {D : Finset α} {x y z : γ → α}
    (h : MatchOrbit G D x y) (k : MatchOrbit G D y z) : MatchOrbit G D x z := by
  obtain ⟨g,hg,hD,hy⟩ := h
  obtain ⟨g',hg',hD',hz⟩ := k
  exact ⟨g'*g,G.mul_mem hg' hg,fun a ha => (congrArg g' (hD a ha)).trans (hD' a ha),
    fun i => (congrArg g' (hy i)).trans (hz i)⟩

theorem MatchOrbit.mono {G : Subgroup (Equiv.Perm α)} {D D' : Finset α} {x y : γ → α}
    (sub : D ⊆ D') (h : MatchOrbit G D' x y) : MatchOrbit G D x y := by
  obtain ⟨g,hg,hfix,hmatch⟩ := h
  exact ⟨g,hg,fun a ha => hfix a (sub ha),hmatch⟩

/-- Injective n-tuples in the target patch. -/
abbrev PatchTuples (T : Set α) (n : ℕ) := {v : Fin n ↪ α // ∀ j, v j ∈ T}

/-- This is the pigeonhole formulation of the finite exterior orbit bound
on injective tuples in R418 (1); the constant must not depend on D. -/
def PatchBound (G : Subgroup (Equiv.Perm α)) (T : Set α) (n K : ℕ) : Prop :=
  ∀ D : Finset α, (∀ a ∈ D, a ∉ T) → ∀ f : Fin (K+1) → PatchTuples T n,
    ∃ i j, i ≠ j ∧ MatchOrbit G D (f i).val (f j).val

/-- Code complete exterior tuple types by at most K colours, using only
the finite exterior estimates. -/
theorem patch_palette {G : Subgroup (Equiv.Perm α)} {T : Set α} {n K : ℕ}
    (h : PatchBound G T n K) :
    ∃ c : PatchTuples T n → Fin K, ∀ x y, c x = c y ↔
      ExteriorTupleTypeEq G T x.val y.val := by
  classical
  let E := {a : α // a ∉ T}
  let inc : E ↪ α := Function.Embedding.subtype _
  let r (D : Finset E) : Setoid (PatchTuples T n) :=
    { r := fun x y => MatchOrbit G (D.map inc) x.val y.val
      iseqv := ⟨fun x => MatchOrbit.refl .., fun h => h.symm, fun h k => h.trans k⟩ }
  have bounds (D : Finset E) (f : Fin (K+1) → PatchTuples T n) :
      ∃ i j, i ≠ j ∧ (r D).r (f i) (f j) :=
    h (D.map inc) (fun a ha => by
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ha; exact v.property) f
  obtain ⟨c,hc⟩ := finite_exterior_palette r
    (fun D D' hD x y hh => MatchOrbit.mono (Finset.map_subset_map.mpr hD) hh) K bounds
  refine ⟨c,fun x y => (hc x y).trans ⟨?_,?_⟩⟩
  · intro hall D hD
    let D' : Finset E := D.attach.image (fun a => (⟨a.val,hD _ a.property⟩ : E))
    exact MatchOrbit.mono (D' := D'.map inc) (by
      intro a ha
      apply Finset.mem_map.mpr
      exact ⟨⟨a,hD a ha⟩,Finset.mem_image.mpr ⟨⟨a,ha⟩,D.mem_attach _,rfl⟩,rfl⟩) (hall D')
  · intro he D
    apply he
    intro a ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ha
    exact v.property

end KiwiLean.R418
```

## `KiwiLean/R052/Ramsey.lean`

```lean
module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset
/-! Finite Ramsey extraction for the ambient hull counts in R052. -/

namespace KiwiLean.R052
variable {α : Type*}

def MonoLevel (c : Finset α → ℕ) (k : ℕ) (S : Finset α) :=
  ∃ i, ∀ T ⊆ S, T.card = k → c T = i

/-- Thin the tail at each selected point until the color of a tuple can
be read from one of its members. One last pigeonhole step suffices. -/
theorem ramsey (α : Type*) (b k m : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset α), N ≤ S.card → ∀ c : Finset α → ℕ,
      (∀ T ⊆ S, T.card = k → c T ≤ b) →
      ∃ U ⊆ S, m ≤ U.card ∧ MonoLevel c k U := by
  classical
  induction k generalizing m with
  | zero =>
    exact ⟨m, fun S h c _ => ⟨S, Subset.rfl, h, c ∅, fun T _ ht => by
      rw [card_eq_zero.mp ht]⟩⟩
  | succ k ih =>
    have fan (l : ℕ) : ∃ N : ℕ, ∀ (S : Finset α), N ≤ S.card → ∀ c : Finset α → ℕ,
        (∀ T ⊆ S, T.card = k+1 → c T ≤ b) →
        ∃ U ⊆ S, l ≤ U.card ∧ ∃ f : α → ℕ, (∀ x ∈ U, f x ≤ b) ∧
          ∀ T ⊆ U, T.card = k+1 → ∃ x ∈ T, c T = f x := by
      induction l with
      | zero => exact ⟨0, fun _ _ _ _ => ⟨∅, empty_subset _, le_rfl, fun _ => 0,
          fun _ _ => Nat.zero_le _, fun T h ht => by simp [subset_empty.mp h] at ht⟩⟩
      | succ l step =>
        obtain ⟨n,hn⟩ := step
        obtain ⟨N,hN⟩ := ih n
        refine ⟨N+1, fun S h c hc => ?_⟩
        obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
        have tail := hN (S.erase x) (by rw [card_erase_of_mem hx]; omega)
          (fun T => c (insert x T)) (fun T ht he =>
            hc _ (insert_subset hx (ht.trans (erase_subset ..)))
              (by rw [card_insert_of_notMem (fun g => notMem_erase x S (ht g)),he]))
        obtain ⟨V,hV,hv,i,hi⟩ := tail
        have vs := hV.trans (erase_subset x S)
        obtain ⟨U,hu,hcard,f,hf,hs⟩ := hn V hv c (fun T ht => hc T (ht.trans vs))
        have xu : x ∉ U := fun g => notMem_erase x S (hV (hu g))
        refine ⟨insert x U, insert_subset hx (hu.trans vs), by
          rw [card_insert_of_notMem xu]; omega, fun y => if y = x then min i b else f y, ?_, ?_⟩
        · intro y hy
          dsimp only
          split
          · exact min_le_right ..
          · exact hf y ((mem_insert.mp hy).resolve_left ‹_›)
        intro T ht he
        by_cases hxt : x ∈ T
        · refine ⟨x,hxt,?_⟩
          have cut : T.erase x ⊆ U := fun y hy =>
            (mem_insert.mp (ht (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
          have eq := hi (T.erase x) (cut.trans hu) (by rw [card_erase_of_mem hxt]; omega)
          dsimp only at eq
          rw [insert_erase hxt] at eq
          simp only [ite_true, eq, min_eq_left (eq ▸ hc T (ht.trans
            (insert_subset hx (hu.trans vs))) he : i ≤ b)]
        · obtain ⟨y,hy,ey⟩ := hs T (fun y hy =>
            (mem_insert.mp (ht hy)).resolve_left (fun e => hxt (e ▸ hy))) he
          exact ⟨y,hy,by dsimp only; rw [ite_eq_right (show y ≠ x from fun e => hxt (e ▸ hy)), ey]⟩
    obtain ⟨N,hN⟩ := fan ((b+1)*m)
    refine ⟨N, fun S h c hc => ?_⟩
    obtain ⟨U,hu,hcard,f,hf,hs⟩ := hN S h c hc
    obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := U) (t := range (b+1)) (f := f) (n := m)
      (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hf x hx)))
      (by simp) (by simpa using hcard)
    refine ⟨_, (filter_subset _ U).trans hu, hi, i, fun T ht he => ?_⟩
    obtain ⟨x,hx,eq⟩ := hs T (ht.trans (filter_subset ..)) he
    exact eq.trans (mem_filter.mp (ht hx)).2

def Uniform (c : Finset α → ℕ) (S : Finset α) (l : ℕ) :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.card = B.card → A.card ≤ l → c A = c B

theorem uniform_ramsey (α : Type*) (b l m : ℕ) :
    ∃ N : ℕ, ∀ (S : Finset α), N ≤ S.card → ∀ c : Finset α → ℕ,
      (∀ T ⊆ S, T.card ≤ l → c T ≤ b) →
      ∃ U ⊆ S, m ≤ U.card ∧ Uniform c U l := by
  induction l generalizing m with
  | zero =>
    refine ⟨m, fun S h c _ => ⟨S, Subset.rfl, h, ?_⟩⟩
    intro A _ B _ he ha
    rw [card_eq_zero.mp (show A.card = 0 by omega), card_eq_zero.mp (show B.card = 0 by omega)]
  | succ l ih =>
    obtain ⟨n,hn⟩ := ih m
    obtain ⟨N,hN⟩ := ramsey α b (l+1) n
    refine ⟨N, fun S h c hc => ?_⟩
    obtain ⟨V,hv,hcard,i,hi⟩ := hN S h c (fun T ht e => hc T ht e.le)
    obtain ⟨U,hu,hU,hg⟩ := hn V hcard c (fun T ht e => hc T (ht.trans hv) (by omega))
    refine ⟨U,hu.trans hv,hU,?_⟩
    intro A ha B hb he e
    by_cases h : A.card ≤ l
    · exact hg _ ha _ hb he h
    · exact (hi A (ha.trans hu) (by omega)).trans (hi B (hb.trans hu) (by omega)).symm

end KiwiLean.R052
```

## `KiwiLean/R418/ExteriorRamsey.lean`

```lean
import KiwiLean.R418.FinitePalette
import KiwiLean.R052.Ramsey
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! R418 Lemma 3: Ramsey thinning by the types over the *whole* exterior.
Uses the repository's existing simultaneous-arity finite Ramsey theorem
(R052), not an assumed indiscernible subsequence. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]

/-- Every two increasing lists of a fixed length in the indicated index
set are matched by an automorphism fixing the finite parameters. -/
def OrbitIndiscernibleOn (G : Subgroup (Equiv.Perm α)) (I : ι → α)
    (J : Set ι) (D : Finset α) : Prop :=
  ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
    MatchOrbit G D (I ∘ p) (I ∘ q)

/-- Membership in the persistent patch is literal: deleting any finite set
of indices still leaves a pair of finite increasing lists which cannot be
matched over the point. -/
def PersistentPatch (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Set α :=
  {y | ∀ E : Finset ι, ¬ OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ {y}}

/-- The domain of an increasing finite index list. -/
def indexBlock {n : ℕ} (p : Fin n ↪o ι) : Finset ι := univ.map p.toEmbedding

@[simp] theorem indexBlock_card {n : ℕ} (p : Fin n ↪o ι) : (indexBlock p).card = n := by
  simp [indexBlock]

theorem indexBlock_mem {n : ℕ} (p : Fin n ↪o ι) (j : Fin n) : p j ∈ indexBlock p :=
  mem_map.mpr ⟨j,mem_univ _,rfl⟩

theorem indexBlock_subset {n : ℕ} {p : Fin n ↪o ι} {J : Set ι}
    (h : ∀ j, p j ∈ J) : (↑(indexBlock p) : Set ι) ⊆ J := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact h j

private def patchTuple {n : ℕ} {T : Set α} (I : ι ↪ α) (p : Fin n ↪o ι)
    (ht : ∀ j, I (p j) ∈ T) : PatchTuples T n := ⟨p.toEmbedding.trans I, ht⟩

private noncomputable def colourAt (I : ι ↪ α) (T : Set α) (K : ℕ → ℕ)
    (c : ∀ n, PatchTuples T n → Fin (K n)) (n : ℕ) (s : Finset ι) : ℕ := by
  classical
  exact if h : s.card = n ∧ ∀ j ∈ s, I j ∈ T then
    (c n (patchTuple I (s.orderEmbOfFin h.1) (fun j => h.2 _ (s.orderEmbOfFin_mem h.1 j)))).val
  else 0

private lemma colourAt_indexBlock {n : ℕ} {T : Set α} {I : ι ↪ α} {K : ℕ → ℕ}
    (c : ∀ n, PatchTuples T n → Fin (K n)) (p : Fin n ↪o ι)
    (ht : ∀ j, I (p j) ∈ T) :
    colourAt I T K c (indexBlock p).card (indexBlock p) = (c n (patchTuple I p ht)).val := by
  classical
  rw [indexBlock_card]
  have h : (indexBlock p).card = n ∧ ∀ j ∈ indexBlock p, I j ∈ T :=
    ⟨indexBlock_card p, fun _ hj => indexBlock_subset (J := I ⁻¹' T) ht hj⟩
  rw [colourAt,dite_eq_left h]
  apply congrArg Fin.val
  apply congrArg (c n)
  apply Subtype.ext
  exact congrArg (fun (t : Fin n ↪o ι) => t.toEmbedding.trans I)
    (Finset.orderEmbOfFin_unique' h.1 (indexBlock_mem p)).symm

/-- An infinite supply of indices in T gives a finite list of *any requested
length* such that all equal-length increasing sublists have the same T-exterior
type. The palette bounds concern only finite parameter sets. -/
theorem exterior_homogeneous_list {G : Subgroup (Equiv.Perm α)} (I : ι ↪ α) (T : Set α)
    (K : ℕ → ℕ) (hK : ∀ n, PatchBound G T n (K n))
    {J : Set ι} (hJ : J.Infinite) (hT : ∀ j ∈ J, I j ∈ T) (m : ℕ) :
    ∃ H : Finset ι, (↑H : Set ι) ⊆ J ∧ H.card = m ∧
      ∀ D : Finset α, (∀ a ∈ D, a ∉ T) → OrbitIndiscernibleOn G I (↑H : Set ι) D := by
  classical
  choose c hc using fun n => patch_palette (hK n)
  let col (s : Finset ι) := colourAt I T K c s.card s
  let b := (Finset.range (m+1)).sup K
  obtain ⟨N,hN⟩ := KiwiLean.R052.uniform_ramsey ι b m m
  obtain ⟨V,hV,hVn⟩ := hJ.exists_subset_card_eq N
  obtain ⟨U,hU,hu,hmono⟩ := hN V hVn.ge col (by
    intro s _ hcard
    have le : K s.card ≤ b := Finset.le_sup (f := K) (Finset.mem_range.mpr (by omega))
    unfold col colourAt
    split
    · exact (Fin.isLt _).le.trans le
    · exact Nat.zero_le _)
  obtain ⟨H,hHU,hcard⟩ := Finset.exists_subset_card_eq hu
  have inside : (↑H : Set ι) ⊆ J := fun _ h => hV (hU (hHU h))
  refine ⟨H,inside,hcard,?_⟩
  intro D hD n p q hp hq
  have hpH : indexBlock p ⊆ H := indexBlock_subset hp
  have hqH : indexBlock q ⊆ H := indexBlock_subset hq
  have pn : n ≤ m := by simpa only [indexBlock_card,hcard] using card_le_card hpH
  have ep := hmono (indexBlock p) (hpH.trans hHU) (indexBlock q) (hqH.trans hHU)
    ((indexBlock_card p).trans (indexBlock_card q).symm) (by rwa [indexBlock_card])
  have pt := fun j => hT _ (inside (hp j))
  have qt := fun j => hT _ (inside (hq j))
  change colourAt I T K c _ _ = colourAt I T K c _ _ at ep
  rw [colourAt_indexBlock c p pt,colourAt_indexBlock c q qt] at ep
  exact ((hc n (patchTuple I p pt) (patchTuple I q qt)).mp (Fin.ext ep)) D hD

end KiwiLean.R418
```

## `KiwiLean/R418/CanonicalOrbitTypes.lean`

```lean
import KiwiLean.R418.ExteriorRamsey
import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Fintype.EquivFin

/-! The canonical relational language for a permutation action, including
the exact compatibility between full first-order types over a *finite*
set and the pointwise-stabilizer transport used by the patch argument.
No homogeneity, saturation, simplicity of the action or closure assumption
is needed here: a single atomic formula already recognizes each orbit. -/
namespace KiwiLean.R418

open FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u
variable {α : Type u} (G : Subgroup (_root_.Equiv.Perm α))

def actionTupleSetoid (τ : Type*) : Setoid (τ → α) where
  r := MatchOrbit G ∅
  iseqv := ⟨MatchOrbit.refl G ∅,fun h => h.symm,fun h k => h.trans k⟩

/-- All tuple orbits are named; repeated coordinates are allowed. Naming
these additional equality patterns is harmless, and handles parameters
overlapping the tuple without a case split. -/
def actionLanguage : FirstOrder.Language.{0,u} where
  Functions _ := Empty
  Relations n := Quotient (actionTupleSetoid G (Fin n))

def orbitName {n : ℕ} (a : Fin n → α) : (actionLanguage G).Relations n :=
  Quotient.mk (actionTupleSetoid G (Fin n)) a

instance canonicalActionStructure : (actionLanguage G).Structure α where
  funMap f := nomatch f
  RelMap r x := orbitName G x = r

/-- Each element of the given group defines a genuine first-order
automorphism; the converse is not required for finite matching. -/
def actionLanguageEquiv (g : G) : α ≃[actionLanguage G] α where
  toEquiv := g.val
  map_fun' := by intro n f; exact nomatch f
  map_rel' := by
    intro n r x
    change orbitName G (g.val ∘ x) = r ↔ orbitName G x = r
    have H : orbitName G x = orbitName G (g.val ∘ x) :=
      Quotient.sound (show MatchOrbit G ∅ x (g.val ∘ x) from ⟨g.val,g.property,by simp,fun _ => rfl⟩)
    rw [H]

variable {τ : Type*} [Fintype τ]

/-- Every orbit of finite indexed assignments is isolated by this *one*
positive atomic formula in the canonical language. -/
noncomputable def orbitAtom (v : τ → α) : (actionLanguage G).Formula τ :=
  (orbitName G (v ∘ (Fintype.equivFin τ).symm)).formula
    (fun i => Term.var ((Fintype.equivFin τ).symm i))

theorem realize_orbitAtom (v w : τ → α) :
    (orbitAtom G v).Realize w ↔ MatchOrbit G ∅ v w := by
  classical
  let e := Fintype.equivFin τ
  rw [orbitAtom,Formula.realize_rel]
  change orbitName G (w ∘ e.symm) = orbitName G (v ∘ e.symm) ↔ _
  constructor
  · intro h
    obtain ⟨g,hg,hD,hm⟩ := Quotient.exact h.symm
    refine ⟨g,hg,hD,fun i => ?_⟩
    simpa only [Function.comp_apply,e.symm_apply_apply] using hm (e i)
  · rintro ⟨g,hg,hD,hm⟩
    exact (Quotient.sound (show MatchOrbit G ∅ (v ∘ e.symm) (w ∘ e.symm) from
      ⟨g,hg,hD,fun i => hm (e.symm i)⟩)).symm

theorem same_formulas_iff_match (v w : τ → α) :
    (∀ φ : (actionLanguage G).Formula τ, φ.Realize v ↔ φ.Realize w) ↔ MatchOrbit G ∅ v w := by
  constructor
  · intro h
    exact (realize_orbitAtom G v w).mp ((h (orbitAtom G v)).mp
      ((realize_orbitAtom G v v).mpr (MatchOrbit.refl ..)))
  · rintro ⟨g,hg,_,hm⟩ φ
    have he : (actionLanguageEquiv G ⟨g,hg⟩) ∘ v = w := funext hm
    rw [← he]
    exact (StrongHomClass.realize_formula (actionLanguageEquiv G ⟨g,hg⟩) φ).symm

/-- Parameter constants are represented as extra free variables with their
values fixed. This is equivalent to equality of all formulas over D, not
just equality of parameter-free types. -/
def SameFormulasOver (D : Finset α) (v w : τ → α) : Prop :=
  ∀ φ : (actionLanguage G).Formula (τ ⊕ D),
    φ.Realize (Sum.elim v (fun d : D => d.val)) ↔
      φ.Realize (Sum.elim w (fun d : D => d.val))

theorem same_formulas_over_iff (D : Finset α) (v w : τ → α) :
    SameFormulasOver G D v w ↔ MatchOrbit G D v w := by
  classical
  unfold SameFormulasOver
  rw [same_formulas_iff_match]
  constructor
  · rintro ⟨g,hg,_,hm⟩
    exact ⟨g,hg,fun d hd => hm (Sum.inr ⟨d,hd⟩),fun i => hm (Sum.inl i)⟩
  · rintro ⟨g,hg,hD,hm⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (i|d)
    · exact hm i
    · exact hD d d.property

/-- The semantics of indiscernibility over parameters in the canonical
structure feeds the exact finite-orbit predicate already used by the
order tests, cut tests, thinning and exterior-palette arguments. -/
theorem orbit_indiscernible_iff_formulas {ι : Type*} [LinearOrder ι]
    (I : ι → α) (S : Set ι) (D : Finset α) :
    OrbitIndiscernibleOn G I S D ↔
      ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ S) → (∀ j, q j ∈ S) →
        SameFormulasOver G D (I ∘ p) (I ∘ q) := by
  constructor
  · intro h n p q hp hq
    exact (same_formulas_over_iff G D _ _).mpr (h n p q hp hq)
  · intro h n p q hp hq
    exact (same_formulas_over_iff G D _ _).mp (h n p q hp hq)

#print axioms same_formulas_over_iff
#print axioms orbit_indiscernible_iff_formulas
end KiwiLean.R418
```

## `KiwiLean/R418/CutProfileBase.lean`

```lean
import KiwiLean.R418.ExteriorRamsey

/-! The finite-order profiles of a singleton cut. Used independently by the
first-order mutual-indiscernibility bridge and the robust moving-marker test. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]

/-- The number of indices of an increasing list on the left of the cut. -/
noncomputable def leftCount (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) : ℕ := by
  classical exact ((indexBlock p).filter (· ∈ L)).card

/-- The orbit formulation of the BL cut conclusion: fixing a singleton,
increasing lists in `J` of the same left count can be matched. -/
def CutProfileInvariant (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) (J L : Set ι) : Prop :=
  ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ J) → (∀ j, q j ∈ J) → leftCount L p = leftCount L q →
    MatchOrbit G {y} (I ∘ p) (I ∘ q)

end KiwiLean.R418
```

## `KiwiLean/R418/MutualCutBridge.lean`

```lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.CutProfileBase
import Mathlib.Data.Finset.Sort

/-! A same-left-count orbit match is *derived* from literal first-order
mutual indiscernibility of the two sides over a singleton. First change
the left subtuple fixing the old right-side points, then change the right
subtuple fixing the new left-side points. No automorphism fixing the
whole opposite infinite side is required. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι]
variable {G : Subgroup (Equiv.Perm α)}

noncomputable def leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) : Finset (Fin n) := by
  classical exact univ.filter fun j => p j ∈ L

@[simp] theorem mem_leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) (i : Fin n) :
    i ∈ leftSlots L p ↔ p i ∈ L := by classical simp [leftSlots]

theorem card_leftSlots (L : Set ι) {n : ℕ} (p : Fin n ↪o ι) :
    (leftSlots L p).card = leftCount L p := by
  classical
  simp only [leftCount,indexBlock,filter_map,card_map,leftSlots]
  rfl

/-- Initial subsets of a finite linear order are determined by their
cardinality. In particular equal left counts identify the actual slots,
not just a bijection between unnamed sets of slots. -/
theorem equal_leftSlots {L : Set ι} (hL : IsLowerSet L) {n : ℕ}
    (p q : Fin n ↪o ι) (h : leftCount L p = leftCount L q) :
    leftSlots L p = leftSlots L q := by
  classical
  have hc : (leftSlots L p).card = (leftSlots L q).card := by simpa only [card_leftSlots] using h
  by_cases hsub : leftSlots L p ⊆ leftSlots L q
  · exact eq_of_subset_of_card_le hsub hc.ge
  · obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp hsub
    have H : leftSlots L q ⊆ leftSlots L p := by
      intro b hb
      rcases le_total b a with hba | hab
      · exact (mem_leftSlots ..).mpr (hL (p.monotone hba) ((mem_leftSlots ..).mp ha))
      · exact False.elim (ha' ((mem_leftSlots ..).mpr (hL (q.monotone hab) ((mem_leftSlots ..).mp hb))))
    exact (eq_of_subset_of_card_le H hc.le).symm

/-- Literal formula-indiscernibility on S over the named point and all
entries of T; each formula has only finitely many parameters. -/
def FormulaSideIndiscernible (G : Subgroup (Equiv.Perm α)) (I : ι → α)
    (S T : Set ι) (y : α) : Prop :=
  ∀ D : Finset α, (∀ a ∈ D, a = y ∨ a ∈ I '' T) →
    ∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ S) → (∀ j, q j ∈ S) →
      SameFormulasOver G D (I ∘ p) (I ∘ q)

private lemma partial_row_match {I : ι → α} {S : Set ι} {D : Finset α}
    (ind : OrbitIndiscernibleOn G I S D) {n : ℕ} (p q : Fin n ↪o ι) (U : Finset (Fin n))
    (hp : ∀ j ∈ U, p j ∈ S) (hq : ∀ j ∈ U, q j ∈ S) :
    ∃ g ∈ G, (∀ a ∈ D, g a = a) ∧ ∀ j ∈ U, g (I (p j)) = I (q j) := by
  classical
  let e := U.orderEmbOfFin rfl
  have hm := ind U.card (e.trans p) (e.trans q)
    (fun j => hp (e j) (U.orderEmbOfFin_mem rfl j)) (fun j => hq (e j) (U.orderEmbOfFin_mem rfl j))
  obtain ⟨g,hg,hD,hg'⟩ := hm
  refine ⟨g,hg,hD,?_⟩
  intro j hj
  have Hr : j ∈ Set.range e := by simpa [e,range_orderEmbOfFin] using hj
  obtain ⟨i,rfl⟩ := Hr
  exact hg' i

theorem cutProfile_of_mutual_formula_indiscernibility (I : ι → α) (y : α) (L R : Set ι)
    (lower : IsLowerSet L) (left : FormulaSideIndiscernible G I L R y)
    (right : FormulaSideIndiscernible G I R L y) :
    CutProfileInvariant G I y (L ∪ R) L := by
  classical
  intro n p q hp hq counts
  let A := leftSlots L p
  let B := univ \ A
  have HA := equal_leftSlots lower p q counts
  have haP (j : Fin n) : j ∈ A ↔ p j ∈ L := mem_leftSlots ..
  have haQ (j : Fin n) : j ∈ A ↔ q j ∈ L := by rw [show A=leftSlots L q from HA]; exact mem_leftSlots ..
  have hb (j : Fin n) : j ∈ B ↔ j ∉ A := by simp [B]
  have hbP (j : Fin n) (hj : j ∈ B) : p j ∈ R := (hp j).resolve_left (fun H => (hb j).mp hj ((haP j).mpr H))
  have hbQ (j : Fin n) (hj : j ∈ B) : q j ∈ R := (hq j).resolve_left (fun H => (hb j).mp hj ((haQ j).mpr H))
  let D := insert y (B.image (I ∘ p))
  have hD : ∀ a ∈ D, a=y ∨ a∈I '' R := by
    intro a ha
    rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨p j,hbP j hj,rfl⟩
  let E := insert y (A.image (I ∘ q))
  have hE : ∀ a ∈ E, a=y ∨ a∈I '' L := by
    intro a ha
    rcases mem_insert.mp ha with h | h
    · exact Or.inl h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact Or.inr ⟨q j,(haQ j).mp hj,rfl⟩
  obtain ⟨g,hg,hfix,hmove⟩ := partial_row_match
    ((orbit_indiscernible_iff_formulas G I L D).mpr (left D hD)) p q A
    (fun j => (haP j).mp) (fun j => (haQ j).mp)
  obtain ⟨f,hf,ffix,fmove⟩ := partial_row_match
    ((orbit_indiscernible_iff_formulas G I R E).mpr (right E hE)) p q B hbP hbQ
  refine ⟨f*g,G.mul_mem hf hg,?_,?_⟩
  · intro a ha
    have e : a=y := Finset.mem_singleton.mp ha
    subst a
    change f (g y)=y
    rw [hfix y (mem_insert_self ..),ffix y (mem_insert_self ..)]
  · intro j
    change f (g (I (p j)))=I (q j)
    by_cases hj : j ∈ A
    · rw [hmove j hj]
      exact ffix _ (mem_insert_of_mem (mem_image_of_mem (I ∘ q) hj))
    · have hB := (hb j).mpr hj
      have hgfix : g (I (p j)) = I (p j) := hfix _ (mem_insert_of_mem (mem_image_of_mem (I ∘ p) hB))
      rw [hgfix]
      exact fmove j hB

#print axioms cutProfile_of_mutual_formula_indiscernibility
end KiwiLean.R418
```

## `KiwiLean/R418/SingletonCutBase.lean`

```lean
import KiwiLean.R418.CutProfileBase

/-! The exact one-exception orbit profiles needed for the singleton cut
and their weaker finite-exception component form. -/
namespace KiwiLean.R418
variable {ι α : Type*} [LinearOrder ι]
/-- The order-theoretic and orbit content of a singleton BL cut. Even
finitely many omitted indices are allowed, rather than a unique cut term. -/
structure SplitProfile (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) where
  L : Set ι
  R : Set ι
  lower : IsLowerSet L
  upper : IsUpperSet R
  separated : Disjoint L R
  omitted : (L ∪ R)ᶜ.Finite
  same : CutProfileInvariant G I y (L ∪ R) L

/-- Actual BL supplies at most one cut term. Any index except this single
term belongs to one of the two cut parts. This strength is needed in
Lemma 2 even though finite exceptions are enough for Lemma 1. -/
def OneCutProfiles (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∀ x, ∃ (C : SplitProfile G I x) (e : Option ι), ∀ j, some j ≠ e → j ∈ C.L ∪ C.R

end KiwiLean.R418
```

## `KiwiLean/R418/SingletonCriteriaBase.lean`

```lean
import KiwiLean.R418.ExteriorRamsey

/-! Literal singleton criteria on finite parameter sets and endless
ordered subsequences in a permutation action. Shared independently by
the contact proof and the direct finite-growth obstruction. -/
namespace KiwiLean.R418
variable {ι κ α : Type*} [LinearOrder ι] [LinearOrder κ]
def Endless (S : Set ι) : Prop := S.Nonempty ∧
  ∀ x ∈ S, (∃ z ∈ S, z < x) ∧ (∃ z ∈ S, x < z)

/-- Indiscernibility over an arbitrary set means over each *finite*
parameter subset, not matching by an automorphism fixing the entire set. -/
def IndiscOverSet (G : Subgroup (Equiv.Perm α)) (I : ι → α) (S : Set ι) (params : Set α) : Prop :=
  ∀ D : Finset α, (D : Set α) ⊆ params → OrbitIndiscernibleOn G I S D

/-- The singleton-specialized BL triviality on arbitrary endless
subsequences. Cofinite triviality alone would not justify this step. -/
def EndlessTrivial (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∀ S : Set ι, Endless S → ∀ D : Finset α, (∀ x ∈ D, OrbitIndiscernibleOn G I S {x}) → OrbitIndiscernibleOn G I S D

/-- Two mutually indiscernible sequences are not both broken by a singleton. -/
def NoDoubleBreak (G : Subgroup (Equiv.Perm α)) (I : ι → α) (J : κ → α) : Prop :=
  ∀ (T : Set ι) (S : Set κ), Endless T → Endless S → IndiscOverSet G I T (J '' S) →
    IndiscOverSet G J S (I '' T) → ∀ y, OrbitIndiscernibleOn G I T {y} ∨ OrbitIndiscernibleOn G J S {y}

end KiwiLean.R418
```

## `KiwiLean/R418/ActualOrbitExtension.lean`

```lean
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.SetTheory.Cardinal.Finite

/-! R418 §4, interpolation for actual permutation-group orbits. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise

variable {α G : Type*} [Group G] [MulAction G α]

abbrev TupleOrbits (G α : Type*) [Group G] [MulAction G α] (n : ℕ) :=
  MulAction.orbitRel.Quotient G (Fin n ↪ α)
abbrev SetOrbits (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] (n : ℕ) :=
  MulAction.orbitRel.Quotient G (Set.powersetCard α n)

/-- On an infinite underlying set, forgetting the last entry surjects
the larger orbit set onto the smaller; oligomorphicity supplies finiteness. -/
theorem labelled_orbits_mono [Infinite α] (hfin : ∀ n : ℕ, Finite (TupleOrbits G α n)) :
    Monotone (fun n => Nat.card (TupleOrbits G α n)) := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  let : Finite (TupleOrbits G α (n+1)) := hfin _
  let drop : TupleOrbits G α (n+1) → TupleOrbits G α n :=
    Quotient.map (Fin.Embedding.init (α := α)) (by
      intro x y he
      obtain ⟨g,hg⟩ := he
      exact ⟨g,by ext j; exact DFunLike.congr_fun hg j.castSucc⟩)
  apply Nat.card_le_card_of_surjective drop
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    obtain ⟨v,hv⟩ := (Set.finite_range (x : Fin n → α)).exists_notMem
    refine ⟨Quotient.mk _ (Fin.Embedding.snoc x hv),?_⟩
    change Quotient.mk _ (Fin.Embedding.init (Fin.Embedding.snoc x hv)) = _
    rw [Fin.Embedding.init_snoc]

/-- Every n-set extends to an m-set on an infinite domain. After transporting
an extension to a chosen representative of its orbit, there are at most
m.choose n possible subobjects. No extension is assumed to be canonical. -/
theorem unlabelled_orbits_extend [Infinite α] [DecidableEq α] {n m : ℕ} (hm : n ≤ m)
    [Finite (SetOrbits G α m)] :
    Nat.card (SetOrbits G α n) ≤ Nat.card (SetOrbits G α m) * m.choose n := by
  classical
  let O := SetOrbits G α m
  let : Fintype O := Fintype.ofFinite _
  let Z (q : O) := (q.out.val.powersetCard n : Finset (Finset α))
  let send (p : Σ q : O, ↑(Z q)) : SetOrbits G α n :=
    Quotient.mk _ (⟨p.2.val, (Finset.mem_powersetCard.mp p.2.property).2⟩ : Set.powersetCard α n)
  have onto : Function.Surjective send := by
    intro qn
    induction qn using Quotient.inductionOn with
    | _ s =>
      obtain ⟨t,hst,ht⟩ := Infinite.exists_superset_card_eq s.val m (s.property.trans_le hm)
      let T : Set.powersetCard α m := ⟨t,ht⟩
      let q : O := Quotient.mk _ T
      have hh : Quotient.mk (MulAction.orbitRel G (Set.powersetCard α m)) q.out =
          Quotient.mk _ T := q.out_eq
      obtain ⟨g,hg⟩ := Quotient.exact hh
      have hg' : g • T = q.out := hg
      let S : Set.powersetCard α n := g • s
      have hinc : S.val ⊆ q.out.val := by
        rw [← hg']
        change (g • s : Set.powersetCard α n).val ⊆ (g • T : Set.powersetCard α m).val
        rw [Set.powersetCard.coe_smul,Set.powersetCard.coe_smul]
        exact Finset.smul_finset_subset_smul_finset hst
      let p : Σ q : O, ↑(Z q) := ⟨q,⟨S.val,mem_powersetCard.mpr ⟨hinc,S.property⟩⟩⟩
      refine ⟨p,?_⟩
      change Quotient.mk _ S = Quotient.mk _ s
      exact Quotient.sound ⟨g,rfl⟩
  have HC (q : O) : Nat.card (Z q) = m.choose n := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (Finset.card_powersetCard n q.out.val).trans (congrArg (fun r : ℕ => r.choose n) q.out.property)
  calc Nat.card (SetOrbits G α n) ≤ Nat.card (Σ q : O, ↑(Z q)) := Nat.card_le_card_of_surjective send onto
       _ = Nat.card O * m.choose n := by
         rw [Nat.card_sigma]
         simp only [HC, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.cast_id]

end KiwiLean.R418
```

## `KiwiLean/R418/TupleCodingGrid.lean`

```lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension
import Mathlib.Data.Fintype.CardEmbedding

/-! R418 §2. Distinct tuples, not tuples with repetitions, exhibit the
superfactorial obstruction from BL's relational coding tables. Anchor
entries need not be distinct from each other or any cell. -/
namespace KiwiLean.R418
open Finset

/-- Once a finite anchor list is fixed coordinate by coordinate, each
remaining cell of a rigid palette supplies a distinguishable entry of a
distinct tuple. Only its genuinely distinct anchor entries are paid. -/
theorem anchored_cell_orbit_count {α : Type*} (G : Subgroup (Equiv.Perm α)) (D C : Finset α)
    {n : ℕ} (size : D.card ≤ n) [Finite (TupleOrbits G α n)]
    (rigid : ∀ g : G, (∀ a ∈ D, g.val a = a) → ∀ x ∈ C, ∀ y ∈ C, g.val x=y → x=y) :
    (C.card-n)^(n-D.card) ≤ Nat.card (TupleOrbits G α n) := by
  classical
  let r := n-D.card
  let P := C\D
  let W := Fin r ↪ P
  let row (w : W) : (D ⊕ Fin r) → α := Sum.elim Subtype.val (fun i => (w i).val)
  have inj (w : W) : Function.Injective (row w) := by
    rintro (a|i) (b|j) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · change a.val=(w j).val at e
      exact False.elim ((mem_sdiff.mp (w j).property).2 (e ▸ a.property))
    · change (w i).val = b.val at e
      exact False.elim ((mem_sdiff.mp (w i).property).2 (e.symm ▸ b.property))
    · exact congrArg Sum.inr (w.injective (Subtype.ext e))
  have eqsize : Fintype.card (D ⊕ Fin r) = n := by simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin]; dsimp [r]; omega
  let e := (Fintype.equivFinOfCardEq eqsize).symm
  let word (w : W) : Fin n ↪ α := e.toEmbedding.trans ⟨row w,inj w⟩
  let key (w : W) : TupleOrbits G α n := Quotient.mk _ (word w)
  have keyinj : Function.Injective key := by
    intro u v eq
    obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel G (Fin n ↪ α)) (word v) = Quotient.mk _ (word u) from eq.symm)
    have trans (z : D ⊕ Fin r) : g.val (row u z) = row v z := by
      have H : g.val (row u (e (e.symm z))) = row v (e (e.symm z)) := DFunLike.congr_fun hg (e.symm z)
      simpa only [e.apply_symm_apply] using H
    have fix (x : α) (hx : x∈D) : g.val x=x := trans (Sum.inl ⟨x,hx⟩)
    apply Function.Embedding.ext
    intro j
    apply Subtype.ext
    exact rigid g fix _ (mem_sdiff.mp (u j).property).1 _ (mem_sdiff.mp (v j).property).1 (trans (Sum.inr j))
  have card : Nat.card W = P.card.descFactorial r := by
    rw [Nat.card_eq_fintype_card]
    simp only [W,Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin]
  have pool : C.card ≤ P.card+D.card := Finset.card_le_card_sdiff_add_card
  calc (C.card-n)^(n-D.card) ≤ (P.card+1-r)^r := Nat.pow_le_pow_left (by dsimp [r]; omega) _
       _ ≤ P.card.descFactorial r := Nat.pow_sub_le_descFactorial _ _
       _ = Nat.card W := card.symm
       _ ≤ Nat.card (TupleOrbits G α n) := Nat.card_le_card_of_injective key keyinj

abbrev GridVariables (p a b : ℕ) := Fin p ⊕ (Fin a ⊕ (Fin b ⊕ Unit))

def gridTuple {α : Type*} {p a b : ℕ} (params : Fin p → α) (left : Fin a → α) (right : Fin b → α) (cell : α) :
    GridVariables p a b → α := Sum.elim params (Sum.elim left (Sum.elim right (fun _ => cell)))

/-- A literal finite instance of unary-valued tuple coding in the
canonical structure, as delivered by failures of monadic NIP. -/
structure FormulaGrid {α : Type*} (G : Subgroup (Equiv.Perm α)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (GridVariables p a b)) (m : ℕ) where
  params : Fin p → α
  left : Fin m → Fin a → α
  right : Fin m → Fin b → α
  cell : Fin m × Fin m → α
  detects : ∀ (i j : Fin m) (z : Fin m × Fin m),
    φ.Realize (gridTuple params (left i) (right j) (cell z)) ↔ z=(i,j)

/-- At least (m²-n)^(n-d) actual injective n-tuple orbits, with
d ≤ p + m(a+b) the number of distinct anchors. -/
theorem formula_grid_tuple_bound {α : Type*} (G : Subgroup (Equiv.Perm α)) {p a b m n : ℕ}
    {φ : (actionLanguage G).Formula (GridVariables p a b)} (grid : FormulaGrid G φ m)
    (room : p+m*(a+b) ≤ n) [Finite (TupleOrbits G α n)] :
    ∃ d ≤ p+m*(a+b), (m^2-n)^(n-d) ≤ Nat.card (TupleOrbits G α n) := by
  classical
  let row : Fin p ⊕ ((Fin m × Fin a) ⊕ (Fin m × Fin b)) → α :=
    Sum.elim grid.params (Sum.elim (Function.uncurry grid.left) (Function.uncurry grid.right))
  let D := univ.image row
  let C := univ.image grid.cell
  have dcap : D.card ≤ p+m*(a+b) := (card_image_le (s := univ) (f := row)).trans (by simp [Nat.mul_add])
  have distinct : Function.Injective grid.cell := by
    intro u v eq
    have H := (grid.detects u.1 u.2 u).mpr rfl
    rw [eq] at H
    exact ((grid.detects u.1 u.2 v).mp H).symm
  have ccard : C.card = m^2 := by simp only [C,Finset.card_image_of_injective _ distinct,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  refine ⟨D.card,dcap,?_⟩
  rw [← ccard]
  apply anchored_cell_orbit_count G D C (dcap.trans room)
  intro g hfix x hx y hy he
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  have anchor (z) : g.val (row z) = row z := hfix _ (mem_image_of_mem row (mem_univ z))
  let source := gridTuple grid.params (grid.left u.1) (grid.right u.2) (grid.cell u)
  let target := gridTuple grid.params (grid.left u.1) (grid.right u.2) (grid.cell v)
  have eqv : actionLanguageEquiv G g ∘ source = target := by
    funext j
    rcases j with i|(i|(i|i))
    · exact anchor (Sum.inl i)
    · exact anchor (Sum.inr (Sum.inl (u.1,i)))
    · exact anchor (Sum.inr (Sum.inr (u.2,i)))
    · exact he
  have H := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv G g) φ (v := source)
  rw [eqv] at H
  exact congrArg grid.cell ((grid.detects u.1 u.2 v).mp (H.mpr ((grid.detects u.1 u.2 u).mpr rfl))).symm

#print axioms anchored_cell_orbit_count
#print axioms formula_grid_tuple_bound
end KiwiLean.R418
```

## `KiwiLean/R418/HiddenParameterOrder.lean`

```lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Hom.Set

/-! R418 §6: explicit lower bound forced by a parameter-defined order
on an indiscernible set. There is no assumption about orbit growth or
separation of the independent orders. The parameters may coincide with
each other, with chosen points, and across the different copies. -/
namespace KiwiLean.R418
open Finset

/-- Extend the distinct entries of an arbitrary (possibly repeated)
finite tuple to an injective q-tuple, then keep the q-valued address of
every original slot. Choices need not be equivariant. -/
theorem repeated_tuple_key_bound {α G W τ : Type*} [Group G] [MulAction G α]
    [Infinite α] [Fintype τ] {q : ℕ} (size : Fintype.card τ = q)
    [Finite (TupleOrbits G α q)] (row : W → τ → α)
    (apart : ∀ a b (g : G), (∀ j, g • row a j = row b j) → a=b) :
    Nat.card W ≤ Nat.card (TupleOrbits G α q) * q^q := by
  classical
  let S (w : W) := univ.image (row w)
  have cap (w : W) : (S w).card ≤ q := (card_image_le (s := univ) (f := row w)).trans (by simpa only [card_univ] using size.le)
  choose U includes hu using fun w => Infinite.exists_superset_card_eq (S w) q (cap w)
  let e (w : W) := (U w).equivFinOfCardEq (hu w)
  let u (w : W) : Fin q ↪ α := (e w).symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U w))
  let addr (w : W) (j : τ) : Fin q := e w ⟨row w j,includes w (mem_image_of_mem (row w) (mem_univ j))⟩
  have atAddr (w : W) (j : τ) : u w (addr w j) = row w j :=
    congrArg Subtype.val ((e w).symm_apply_apply _)
  let key (w : W) : TupleOrbits G α q × (τ → Fin q) := (Quotient.mk _ (u w),addr w)
  have inj : Function.Injective key := by
    intro a b hab
    have H : Quotient.mk (MulAction.orbitRel G (Fin q ↪ α)) (u b) = Quotient.mk _ (u a) := (congrArg Prod.fst hab).symm
    obtain ⟨g,hg⟩ := Quotient.exact H
    have ix : addr a = addr b := congrArg Prod.snd hab
    apply apart a b g
    intro j
    rw [← atAddr a j,← atAddr b j,←ix]
    exact DFunLike.congr_fun hg _
  calc Nat.card W ≤ Nat.card (TupleOrbits G α q × (τ → Fin q)) := Nat.card_le_card_of_injective key inj
       _ = Nat.card (TupleOrbits G α q) * q^q := by rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := τ),size]

private theorem eq_of_same_pullback_order {m : ℕ} (f g : Equiv.Perm (Fin m))
    (rows : ∀ i j, f i < f j ↔ g i < g j) : f=g := by
  let h := g ∘ f.symm
  have mono : StrictMono h := by
    intro i j hij
    exact (rows (f.symm i) (f.symm j)).mp (by simpa only [f.apply_symm_apply] using hij)
  have hr : Set.range h = Set.range (id : Fin m → Fin m) :=
    (g.surjective.comp f.symm.surjective).range_eq.trans Function.surjective_id.range_eq.symm
  have hh : h = id := mono.eq_of_range_eq strictMono_id hr
  apply Equiv.ext
  intro i
  have v := congrFun hh (f i)
  simpa only [h,Function.comp_apply,f.symm_apply_apply,id_eq] using v.symm

/-- Interpret a genuine first-order formula with k parameter slots and
two singleton variable slots (false=left, true=right). -/
def comparisonAt {α : Type*} (G : Subgroup (Equiv.Perm α)) {k : ℕ}
    (φ : (actionLanguage G).Formula (Fin k ⊕ Bool)) (b : Fin k → α) (x y : α) : Prop :=
  φ.Realize (Sum.elim b (fun t => cond t y x))

theorem comparisonAt_transport {α : Type*} (G : Subgroup (Equiv.Perm α)) {k : ℕ}
    (φ : (actionLanguage G).Formula (Fin k ⊕ Bool)) (b : Fin k → α) (x y : α) (g : G) :
    comparisonAt G φ (g.val ∘ b) (g.val x) (g.val y) ↔ comparisonAt G φ b x y := by
  let v : Fin k ⊕ Bool → α := Sum.elim b (fun t => cond t y x)
  have he : (actionLanguageEquiv G g) ∘ v = Sum.elim (g.val ∘ b) (fun t => cond t (g.val y) (g.val x)) := by
    funext j
    rcases j with i|u
    · rfl
    · cases u <;> rfl
  have H := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv G g) φ (v := v)
  rw [he] at H
  exact H

/-- A parameter-defined order on a freely reorderable set gives exactly
the obstruction used in the quotient stability proof: for q=m(1+k),
(m!)^m ≤ F_q q^q for the genuine distinct-tuple orbit count F_q. -/
theorem hidden_parameter_order_bound {α : Type*} [Infinite α] (G : Subgroup (Equiv.Perm α))
    {m k : ℕ} [Finite (TupleOrbits G α (m*(1+k)))] (b : Fin k → α) (t : Fin m → α)
    (φ : (actionLanguage G).Formula (Fin k ⊕ Bool))
    (sorted : ∀ i j, comparisonAt G φ b (t i) (t j) ↔ i < j)
    (freely : ∀ σ : Equiv.Perm (Fin m), MatchOrbit G ∅ t (t ∘ σ)) :
    m.factorial^m ≤ Nat.card (TupleOrbits G α (m*(1+k))) * (m*(1+k))^(m*(1+k)) := by
  classical
  have realize (σ : Equiv.Perm (Fin m)) : ∃ g : G, ∀ i, g.val (t (σ i)) = t i := by
    obtain ⟨g,hg,_,hg'⟩ := freely σ.symm
    exact ⟨⟨g,hg⟩,fun i => by simpa only [Function.comp_apply,σ.symm_apply_apply] using hg' (σ i)⟩
  choose act hact using realize
  let tag (σ : Equiv.Perm (Fin m)) := (act σ).val ∘ b
  have decode (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
      comparisonAt G φ (tag σ) (t i) (t j) ↔ σ i < σ j := by
    have H := comparisonAt_transport G φ b (t (σ i)) (t (σ j)) (act σ)
    rw [hact,hact] at H
    exact H.trans (sorted _ _)
  let row (u : Fin m → Equiv.Perm (Fin m)) : (Fin m ⊕ (Fin m × Fin k)) → α :=
    Sum.elim t (fun p => tag (u p.1) p.2)
  have apart (u v : Fin m → Equiv.Perm (Fin m)) (g : G) (hg : ∀ j, g • row u j = row v j) : u=v := by
    have fix (i : Fin m) : g.val (t i) = t i := hg (Sum.inl i)
    have transports (r : Fin m) : g.val ∘ tag (u r) = tag (v r) := funext (fun j => hg (Sum.inr (r,j)))
    funext r
    apply eq_of_same_pullback_order
    intro i j
    have H := comparisonAt_transport G φ (tag (u r)) (t i) (t j) g
    rw [transports,fix,fix] at H
    exact (decode (u r) i j).symm.trans (H.symm.trans (decode (v r) i j))
  have size : Fintype.card (Fin m ⊕ (Fin m × Fin k)) = m*(1+k) := by simp [Nat.mul_add]
  have bound := repeated_tuple_key_bound (G := G) size row apart
  rw [Nat.card_eq_fintype_card (α := Fin m → Equiv.Perm (Fin m)),Fintype.card_fun,Fintype.card_perm,Fintype.card_fin] at bound
  exact bound

#print axioms repeated_tuple_key_bound
#print axioms hidden_parameter_order_bound
end KiwiLean.R418
```

## `KiwiLean/R418/MarkerEntropy.lean`

```lean
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! R418 §4: explicit control of the unlabelled marker count with exactly
the exponential constant of Lemma 1. No Stirling input is needed for the
upper bound used by the manuscript. -/
namespace KiwiLean.R418

open Finset Filter
open scoped Topology

/-- Cost per replica of placing one marker among n data entries. -/
noncomputable def markerEntropy (n : ℕ) : ℝ := ((n:ℝ)+1)^(n+1)/(n:ℝ)^n

/-- A single term of the nonnegative binomial expansion. -/
private lemma binomial_weight_le (x : ℝ) (hx : 0 ≤ x) (N m : ℕ) (hm : m ≤ N) :
    x^(N-m) * N.choose m ≤ (1+x)^N := by
  rw [add_pow]
  simpa only [one_pow,one_mul] using
    (Finset.single_le_sum (f := fun i : ℕ => (1:ℝ)^i * x^(N-i) * N.choose i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

/-- At sizes N=k(n+1)+b+1, the number of ways to select the k+1 markers is
at most C(n,b) times the k-th power of the exact manuscript entropy constant.
The prefactor is independent of k. -/
theorem marker_count_bound {n : ℕ} (hn : 0 < n) (k b : ℕ) :
    (((k*(n+1)+b+1).choose (k+1) : ℕ) : ℝ) ≤
      (((n:ℝ)+1)^(b+1)/(n:ℝ)^b) * markerEntropy n ^ k := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  let N := k*(n+1)+b+1
  have hm : k+1 ≤ N := by dsimp [N]; rw [Nat.mul_add,Nat.mul_one]; omega
  have e : N-(k+1) = n*k+b := by
    dsimp [N]; rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k n]; omega
  have eN : N = (n+1)*k+(b+1) := by dsimp [N]; ring
  have h := binomial_weight_le (n:ℝ) hnR.le N (k+1) hm
  rw [e, pow_add, pow_mul,add_comm (1:ℝ) n] at h
  have H : ((n:ℝ)^n)^k * (n:ℝ)^b * N.choose (k+1) ≤
      (((n:ℝ)+1)^(n+1))^k * ((n:ℝ)+1)^(b+1) := by
    calc
      _ = ((n:ℝ)^n)^k * (n:ℝ)^b * N.choose (k+1) := by rfl
      _ ≤ ((n:ℝ)+1)^N := h
      _ = _ := by rw [eN,pow_add,pow_mul]
  change ((N.choose (k+1):ℕ):ℝ) ≤ _
  rw [markerEntropy, div_pow,div_mul_div_comm,le_div_iff₀ (by positivity)]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using H

/-- The factor left by Lemma 1 grows only linearly with n, as needed to
sum the component generating series within its prescribed disk. -/
theorem marker_entropy_le_exp {n : ℕ} (hn : 0 < n) :
    markerEntropy n ≤ Real.exp 1 * ((n:ℝ)+1) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hbase : ((n:ℝ)+1)/(n:ℝ) = 1+(n:ℝ)⁻¹ := by
    rw [add_div,div_self hnR.ne',one_div]
  calc markerEntropy n = ((((n:ℝ)+1)/(n:ℝ))^n) * ((n:ℝ)+1) := by
         unfold markerEntropy; rw [div_pow,pow_succ]; ring
       _ = (1 + (n:ℝ)⁻¹)^n * ((n:ℝ)+1) := by rw [hbase]
       _ ≤ _ := mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp (by positivity)

end KiwiLean.R418
```

## `KiwiLean/R418/GrowthLimit.lean`

```lean
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity

/-! Analytic endpoint of R418 §§7–8: if the orbit series converges throughout
its lower-rate disk, the lower root-growth rate is an actual limit (including
infinite rate and zero rate). This applies to both ordinary and normalized
exponential orbit counts. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal Topology

noncomputable def rootRate (a : ℕ → ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  ((a n ^ (1 / (n : ℝ)) : ℝ≥0) : ℝ≥0∞)

/-- Convergence of a nonnegative series at reciprocal radius forces an eventual
root bound at that reciprocal radius. -/
lemma eventually_root_le_of_summable {a : ℕ → ℝ≥0} {r : ℝ≥0} (hr : 0 < r)
    (h : Summable (fun n : ℕ => a n / r^n)) :
    ∀ᶠ n in atTop, rootRate a n ≤ (r : ℝ≥0∞) := by
  have ht := NNReal.tendsto_atTop_zero_of_summable h
  have hsmall : ∀ᶠ n in atTop, a n / r^n < 1 := (tendsto_order.1 ht).2 1 zero_lt_one
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
  have hn' : a n ≤ r^n := by
    have H := (div_lt_iff₀ (pow_pos hr n)).mp hn
    simpa only [one_mul] using H.le
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnpos
  unfold rootRate
  rw [ENNReal.coe_le_coe]
  calc
    a n ^ (1 / (n : ℝ)) ≤ (r^n) ^ (1 / (n : ℝ)) := NNReal.rpow_le_rpow hn' (by positivity)
    _ = r := by rw [← NNReal.rpow_natCast_mul, mul_one_div_cancel (ne_of_gt hnp), NNReal.rpow_one]

/-- If the lower rate is A and the series converges at every reciprocal radius
r > A, then the upper rate is no larger than A. The limit therefore exists in
[0,∞], with no assumed finiteness of A. -/
theorem root_rate_limit_of_series (a : ℕ → ℝ≥0)
    (h : ∀ r : ℝ≥0, liminf (rootRate a) atTop < (r : ℝ≥0∞) →
      Summable (fun n : ℕ => a n / r^n)) :
    Tendsto (rootRate a) atTop (𝓝 (liminf (rootRate a) atTop)) := by
  apply tendsto_of_le_liminf_of_limsup_le le_rfl
  apply (limsup_le_iff).mpr
  intro b hb
  obtain ⟨r, hr₁, hr₂⟩ := exists_between hb
  have hrTop : r ≠ ⊤ := ne_of_lt (hr₂.trans_le le_top)
  have hrPos : 0 < r.toNNReal := by
    rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal hrTop]
    exact bot_le.trans_lt hr₁
  have hsum : Summable (fun n : ℕ => a n / (r.toNNReal)^n) :=
    h r.toNNReal (by rwa [ENNReal.coe_toNNReal hrTop])
  filter_upwards [eventually_root_le_of_summable hrPos hsum] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal hrTop])

end KiwiLean.R418
```

## `KiwiLean/R418/StrideLowerRate.lean`

```lean
import KiwiLean.R418.GrowthLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! R418 §4. Polynomial factors have no effect on a root-growth lower
bound, even when the shuffle provides estimates only at multiples of a
fixed stride plus a fixed offset. The lower rate is the full liminf, not
a liminf along a preferred progression. -/
namespace KiwiLean.R418

open Filter
open scoped Topology NNReal ENNReal

/-- A fixed polynomial cannot hide a strictly larger exponential base on
any cofinal subsequence. -/
private theorem le_of_frequent_poly_exp {u v C : ℝ} (hv : 0 < v) (p : ℕ)
    (h : ∃ᶠ k : ℕ in atTop, u^k ≤ C * (k:ℝ)^p * v^k) : u ≤ v := by
  by_contra! hlt
  have hr : 1 < u/v := (one_lt_div hv).2 hlt
  have ht : Tendsto (fun k : ℕ => C * ((k:ℝ)^p / (u/v)^k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_const_div_const_pow_of_one_lt p hr)
  have he := (tendsto_order.1 ht).2 1 zero_lt_one
  obtain ⟨k,hk,hsk⟩ := (h.and_eventually he).exists
  have hk' : (u/v)^k ≤ C * (k:ℝ)^p := by
    rw [div_pow,div_le_iff₀ (pow_pos hv k)]; exact hk
  change C * ((k:ℝ)^p / (u/v)^k) < 1 at hsk
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) k),one_mul] at hsk
  exact (not_lt_of_ge hk') hsk

/-- Cofinal terms of the full sequence can always be taken in intervals
of width L following k*L+b, with k arbitrarily large. -/
private theorem frequent_arithmetic_blocks {P : ℕ → Prop} (h : ∃ᶠ m : ℕ in atTop, P m)
    {L : ℕ} (hL : 0 < L) (b : ℕ) :
    ∃ᶠ k : ℕ in atTop, ∃ j < L, P (k*L+b+j) := by
  apply frequently_atTop.2
  intro k
  obtain ⟨m,hm,hpm⟩ := frequently_atTop.1 h (k*L+b)
  refine ⟨(m-b)/L,(Nat.le_div_iff_mul_le hL).2 (by omega),(m-b)%L,Nat.mod_lt _ hL,?_⟩
  have e := Nat.div_add_mod (m-b) L
  rw [Nat.mul_comm L ((m-b)/L)] at e
  have : (m-b)/L*L+b+(m-b)%L=m := by omega
  rwa [this]

/-- Quantitative lower-rate bridge shared by labelled and unlabelled
shuffle estimates. The input is the finite counting inequality after
bounded-gap interpolation. For every r approached by the full sequence
on its exponential scale, the local colour count s is at most H*r^L. -/
theorem shuffle_bound_of_frequent_radius (a : ℕ → ℝ) {s C H r : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) (hr : 0 < r) {L : ℕ} (hL : 0 < L) (b p : ℕ)
    (lower : ∀ k j : ℕ, 0 < k → j < L → s^k ≤ C*(k:ℝ)^p * H^k * a (k*L+b+j))
    (small : ∃ᶠ m : ℕ in atTop, a m ≤ r^m) : s ≤ H*r^L := by
  let R := max 1 r
  have hR : 1 ≤ R := le_max_left _ _
  have hRr : r ≤ R := le_max_right _ _
  have bound (j : ℕ) (hj : j < L) : r^(b+j) ≤ R^(b+L) :=
    (pow_le_pow_left₀ hr.le hRr _).trans (pow_le_pow_right₀ hR (Nat.add_le_add_left hj.le _))
  apply le_of_frequent_poly_exp (C := C * R^(b+L)) (mul_pos hH (pow_pos hr L)) p
  apply ((frequent_arithmetic_blocks small hL b).and_eventually (eventually_gt_atTop 0)).mono
  rintro k ⟨⟨j,hj,hsmall⟩,hk⟩
  calc s^k ≤ C*(k:ℝ)^p * H^k * a (k*L+b+j) := lower k j hk hj
       _ ≤ C*(k:ℝ)^p * H^k * r^(k*L+b+j) := mul_le_mul_of_nonneg_left hsmall (by positivity)
       _ = (C*(k:ℝ)^p * (H*r^L)^k) * r^(b+j) := by
         rw [show k*L+b+j = L*k+(b+j) by ring,pow_add,pow_mul,mul_pow]; ring
       _ ≤ (C*(k:ℝ)^p * (H*r^L)^k) * R^(b+L) :=
         mul_le_mul_of_nonneg_left (bound j hj) (by positivity)
       _ = _ := by ring

/-- Reading a finite lower root rate on an arbitrary subsequence gives
arbitrarily large low coefficients, with no stride restriction. -/
theorem frequently_le_pow_of_root_liminf_lt (a : ℕ → ℝ≥0) (r : ℝ≥0)
    (h : liminf (rootRate a) atTop < (r : ℝ≥0∞)) :
    ∃ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (r:ℝ)^n := by
  have hf : ∃ᶠ n in atTop, rootRate a n < (r : ℝ≥0∞) := frequently_lt_of_liminf_lt (by isBoundedDefault) h
  apply (hf.and_eventually (eventually_gt_atTop (0 : ℕ))).mono
  rintro n ⟨hl,hn⟩
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hl' : a n ^ ((n : ℝ)⁻¹) < r := by
    simpa only [rootRate, ENNReal.coe_lt_coe,one_div] using hl
  have ha := (NNReal.rpow_inv_lt_iff hnR).1 hl'
  rw [NNReal.rpow_natCast] at ha
  exact_mod_cast ha.le

/-- After finite shuffle counting, this yields precisely a bound in terms
of the full lower exponential root rate A. Both zero and positive finite
A are covered; when A is infinite the desired bound is vacuous. -/
theorem shuffle_bound_of_liminf (a : ℕ → ℝ≥0) {s C H : ℝ}
    (hC : 0 ≤ C) (hH : 0 < H) {L : ℕ} (hL : 0 < L) (b p : ℕ)
    (lower : ∀ k j : ℕ, 0 < k → j < L → s^k ≤ C*(k:ℝ)^p * H^k * (a (k*L+b+j) : ℝ))
    (hfinite : liminf (rootRate a) atTop ≠ ⊤) :
    s ≤ H * ((liminf (rootRate a) atTop).toNNReal : ℝ)^L := by
  let A := (liminf (rootRate a) atTop).toNNReal
  have hc : Continuous (fun r : ℝ≥0 => H*(r:ℝ)^L) := continuous_const.mul (NNReal.continuous_coe.pow L)
  apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi A)))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hAr : A < r := hr
  have hrr : liminf (rootRate a) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hfinite,ENNReal.coe_lt_coe]; exact hAr
  have hpos : (0:ℝ) < r := by exact_mod_cast (bot_le.trans_lt hAr : 0 < r)
  exact shuffle_bound_of_frequent_radius (fun m => (a m : ℝ)) hC hH hpos hL b p lower
    (frequently_le_pow_of_root_liminf_lt a r hrr)

end KiwiLean.R418
```

## `KiwiLean/R418/AnchoredShuffle.lean`

```lean
import KiwiLean.R418.MarkerEntropy
import KiwiLean.R418.StrideLowerRate

/-! R418 §4: complete analytic deduction from the finite anchored-shuffle
and bounded-gap extension estimates to the sharp patch bound (1). The
finite shuffles themselves, which require the model-theoretic cut/order
tests, are not assumed as axioms and are not asserted by this module. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal

/-- Size of k blocks, each of n data points and one marker, together with
one end marker and b permanently distinguished points. -/
def shuffleSize (n b k : ℕ) := k*(n+1)+(b+1)

/-- For either tuple counts already divided by n! or unlabelled set counts,
deduce the exact coefficient in Lemma 1 from the finite marking count and
the usual polynomial loss between consecutive admissible sizes. No
subsequence is substituted for the full lower rate. -/
theorem anchored_shuffle_liminf (a : ℕ → ℝ≥0) (s : ℝ) {n : ℕ} (hn : 0 < n) (b : ℕ)
    (anchor : ∀ k : ℕ, 0 < k → s^k ≤ (a (shuffleSize n b k) : ℝ) * (shuffleSize n b k:ℝ)^b *
       ((shuffleSize n b k).choose (k+1) : ℝ))
    (extend : ∀ k j : ℕ, 0 < k → j ≤ n → (a (shuffleSize n b k) : ℝ) ≤
      ((shuffleSize n b k+j : ℕ) : ℝ)^n * (a (shuffleSize n b k+j) : ℝ))
    (finite : liminf (rootRate a) atTop ≠ ⊤) :
    s ≤ markerEntropy n * ((liminf (rootRate a) atTop).toNNReal : ℝ)^(n+1) := by
  let T := n+1+(b+1+n)
  let C := ((n:ℝ)+1)^(b+1)/(n:ℝ)^b
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hEntropy : 0 < markerEntropy n := by dsimp [markerEntropy]; positivity
  apply shuffle_bound_of_liminf a (C := C * (T:ℝ)^(b+n)) (by positivity)
    hEntropy (Nat.succ_pos n) (b+1) (b+n) _ finite
  intro k j hk hj
  let N := shuffleSize n b k
  have hbase : N+j ≤ k*T := by
    change k*(n+1)+(b+1)+j ≤ k*(n+1+(b+1+n))
    rw [Nat.mul_add k (n+1) (b+1+n)]
    have hl := Nat.le_mul_of_pos_left (b+1+n) hk
    omega
  have hb : (N:ℝ)^b ≤ ((k:ℝ)*(T:ℝ))^b := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (Nat.le_add_right N j).trans hbase
  have hn' : ((N+j : ℕ):ℝ)^n ≤ ((k:ℝ)*(T:ℝ))^n := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hbase
  have hc : ((N.choose (k+1):ℕ):ℝ) ≤ C * markerEntropy n^k := by
    simpa only [N, shuffleSize,Nat.add_assoc,C] using marker_count_bound hn k b
  have he : (a N:ℝ) ≤ ((k:ℝ)*(T:ℝ))^n * (a (N+j):ℝ) :=
    (extend k j hk (Nat.le_of_lt_succ hj)).trans
      (mul_le_mul_of_nonneg_right hn' (a (N+j)).property)
  calc s^k ≤ (a N : ℝ) * (N:ℝ)^b * ((N.choose (k+1):ℕ):ℝ) := anchor k hk
       _ ≤ (((k:ℝ)*(T:ℝ))^n * (a (N+j):ℝ)) * (((k:ℝ)*(T:ℝ))^b) * (C * markerEntropy n^k) := by
         apply mul_le_mul _ hc (by positivity) (by positivity)
         exact mul_le_mul he hb (by positivity) (by positivity)
       _ = (C*(T:ℝ)^(b+n)) * (k:ℝ)^(b+n) * markerEntropy n^k * (a (N+j):ℝ) := by
         rw [pow_add,pow_add,mul_pow,mul_pow]; ring
       _ = _ := rfl

end KiwiLean.R418
```

## `KiwiLean/R418/NormalizedOrbitBounds.lean`

```lean
import KiwiLean.R418.AnchoredShuffle
import KiwiLean.R418.ActualOrbitExtension
import Mathlib.Data.Nat.Choose.Bounds

/-! R418 §4: specialize the sharp analytic inequality to the *actual* finite
tuple and set orbit spaces of an oligomorphic action. The anchored shuffle
inequalities (2) and (3) are the remaining substantive inputs. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal

variable {α G : Type*} [Group G] [MulAction G α]

noncomputable def setOrbitSeq (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] (n : ℕ) : ℝ≥0 :=
  (Nat.card (SetOrbits G α n) : ℝ≥0)
noncomputable def tupleOrbitSeq (G α : Type*) [Group G] [MulAction G α] (n : ℕ) : ℝ≥0 :=
  (Nat.card (TupleOrbits G α n) : ℝ≥0) / (n.factorial:ℝ≥0)

private lemma factorial_gap (N j : ℕ) : (N+j).factorial ≤ N.factorial * (N+j)^j := by
  have E := Nat.factorial_mul_descFactorial (Nat.le_add_left j N)
  rw [Nat.add_sub_cancel_right] at E
  exact E ▸ Nat.mul_le_mul_left N.factorial (Nat.descFactorial_le_pow (N+j) j)

private lemma marking_factorial (n b k : ℕ) :
    (shuffleSize n b k).factorial ≤ ((k+1).factorial*(k*n).factorial) *
    (shuffleSize n b k)^b * (shuffleSize n b k).choose (k+1) := by
  let N := shuffleSize n b k
  have E : N = k+1+(k*n+b) := by dsimp [N,shuffleSize]; ring
  have hmk : k+1 ≤ N := by rw [E]; omega
  have hleft : k*n+b ≤ N := by rw [E]; omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hmk
  have hsub : N-(k+1) = k*n+b := by rw [E]; omega
  rw [hsub] at hfac
  have hd : (k*n+b).factorial ≤ (k*n).factorial * N^b :=
    (factorial_gap _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hleft b))
  calc N.factorial = N.choose (k+1) * (k+1).factorial * (k*n+b).factorial := hfac.symm
       _ ≤ N.choose (k+1) * (k+1).factorial * ((k*n).factorial * N^b) := Nat.mul_le_mul_left _ hd
       _ = _ := by ring

/-- Equation (3) alone, in the original orbit spaces, implies the unlabelled
half of Lemma 1. In particular no bounded-gap extension axiom is taken. -/
theorem set_patch_bound_of_shuffle [Infinite α] [DecidableEq α]
    (oligo : ∀ m : ℕ, Finite (SetOrbits G α m)) (s : ℝ) {n : ℕ} (hn : 0 < n) (b : ℕ)
    (raw : ∀ k : ℕ, 0 < k → s^k ≤ (setOrbitSeq G α (shuffleSize n b k) : ℝ) *
      (shuffleSize n b k:ℝ)^b * ((shuffleSize n b k).choose (k+1) : ℝ))
    (hfin : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) :
    s ≤ markerEntropy n * ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply anchored_shuffle_liminf (setOrbitSeq G α) s hn b raw _ hfin
  intro k j hk hj
  let N := shuffleSize n b k
  let : Finite (SetOrbits G α (N+j)) := oligo _
  have ext := unlabelled_orbits_extend (G := G) (α := α) (Nat.le_add_right N j)
  have hpos : 0 < N+j := by dsimp [N,shuffleSize]; omega
  have marks : (N+j).choose N ≤ (N+j)^n := calc
    _ = (N+j).choose j := Nat.choose_symm_add
    _ ≤ (N+j)^j := Nat.choose_le_pow _ _
    _ ≤ _ := Nat.pow_le_pow_right hpos hj
  have := ext.trans (Nat.mul_le_mul_left (Nat.card (SetOrbits G α (N+j))) marks)
  rw [Nat.mul_comm] at this
  change ((Nat.card (SetOrbits G α N):ℕ):ℝ) ≤ ((N+j : ℕ):ℝ)^n * ((Nat.card (SetOrbits G α (N+j)):ℕ):ℝ)
  exact_mod_cast this

/-- Equation (2), already expressed with the local normalized count u=t_n/n!,
implies the labelled half of Lemma 1 for the original group. It has no
extraneous crossing-marker factorial and no assumption on growth at nearby
ranks: monotonicity of the actual tuple orbit counts supplies interpolation. -/
theorem tuple_patch_bound_of_shuffle [Infinite α]
    (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m)) {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n) (b : ℕ)
    (raw : ∀ k : ℕ, 0 < k → ((k+1).factorial:ℝ) * ((k*n).factorial:ℝ) * u^k ≤
      (Nat.card (TupleOrbits G α (shuffleSize n b k)):ℝ))
    (hfin : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) :
    u ≤ markerEntropy n * ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply anchored_shuffle_liminf (tupleOrbitSeq G α) u hn b _ _ hfin
  · intro k hk
    let N := shuffleSize n b k
    have hN : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hw : (N.factorial:ℝ) ≤ (((k+1).factorial:ℝ)*((k*n).factorial:ℝ))*(N:ℝ)^b*(N.choose (k+1):ℝ) := by
      exact_mod_cast marking_factorial n b k
    change u^k ≤ ((Nat.card (TupleOrbits G α N):ℝ)/(N.factorial:ℝ))*(N:ℝ)^b*(N.choose (k+1):ℝ)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hN]
    calc u^k*(N.factorial:ℝ) ≤ u^k * ((((k+1).factorial:ℝ)*((k*n).factorial:ℝ))*(N:ℝ)^b*(N.choose (k+1):ℝ)) :=
           mul_le_mul_of_nonneg_left hw (pow_nonneg hu _)
         _ = (((k+1).factorial:ℝ)*((k*n).factorial:ℝ)*u^k)*(N:ℝ)^b*(N.choose (k+1):ℝ) := by ring
         _ ≤ _ := by gcongr; exact raw k hk
  · intro k j hk hj
    let N := shuffleSize n b k
    have hM : (0:ℝ) < (N+j).factorial := by exact_mod_cast Nat.factorial_pos (N+j)
    have hN : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hpos : 0 < N+j := by dsimp [N,shuffleSize]; omega
    have hwN := (factorial_gap N j).trans (Nat.mul_le_mul_left N.factorial (Nat.pow_le_pow_right hpos hj))
    have hw : ((N+j).factorial:ℝ) ≤ (N.factorial:ℝ)*((N+j : ℕ):ℝ)^n := by exact_mod_cast hwN
    have hm : (Nat.card (TupleOrbits G α N):ℝ) ≤ (Nat.card (TupleOrbits G α (N+j)):ℝ) := by
      exact_mod_cast (labelled_orbits_mono oligo (Nat.le_add_right N j))
    change (Nat.card (TupleOrbits G α N):ℝ)/(N.factorial:ℝ) ≤
      ((N+j : ℕ):ℝ)^n * ((Nat.card (TupleOrbits G α (N+j)):ℝ)/((N+j).factorial:ℝ))
    rw [← mul_div_assoc,div_le_div_iff₀ hN hM]
    calc _ ≤ (Nat.card (TupleOrbits G α (N+j)):ℝ) * ((N.factorial:ℝ) * ((N+j : ℕ):ℝ)^n) :=
           mul_le_mul hm hw (by positivity) (by positivity)
         _ = _ := by ring

end KiwiLean.R418
```

## `KiwiLean/R418/HiddenOrderGrowth.lean`

```lean
import KiwiLean.R418.HiddenParameterOrder
import KiwiLean.R418.NormalizedOrbitBounds

/-! From the finite parameter-order tables to the infinite *lower*
labelled rate. The interpolation below proves dominance at every
sufficiently large n, not just at multiples of the parameter width. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal

private theorem factorial_dominates_scaled_power (c p m : ℕ) (large : 4*(p+1+c) ≤ m) :
    (c*m)^p < m.factorial := by
  let h := m/2
  have hm : h ≤ m := Nat.div_le_self _ _
  have cap : m ≤ 2*(h+1) := by dsimp [h]; omega
  have hc : 2*c ≤ h+1 := by dsimp [h]; omega
  have gap : 2*p < m-h := by dsimp [h]; omega
  have hh : 1 < h+1 := by dsimp [h]; omega
  have base : c*m ≤ (h+1)^2 := calc
    c*m ≤ c*(2*(h+1)) := Nat.mul_le_mul_left _ cap
    _ = (2*c)*(h+1) := by ring
    _ ≤ (h+1)*(h+1) := Nat.mul_le_mul_right _ hc
    _ = _ := by ring
  calc (c*m)^p ≤ ((h+1)^2)^p := Nat.pow_le_pow_left base p
       _ = (h+1)^(2*p) := by rw [pow_mul]
       _ < (h+1)^(m-h) := Nat.pow_lt_pow_right hh gap
       _ ≤ h.factorial*(h+1)^(m-h) := Nat.le_mul_of_pos_left _ h.factorial_pos
       _ ≤ m.factorial := by
         simpa only [show h+(m-h)=m by omega] using (Nat.factorial_mul_pow_le_factorial (m := h) (n := m-h))

/-- On every large size, not only the aligned packet sizes, the orbit
count F exceeds n! times any preassigned exponential. -/
theorem factorial_escape_of_order_tables (F : ℕ → ℕ) {d : ℕ} (width : 0 < d)
    (mono : Monotone F) (bound : ∀ m : ℕ, m.factorial^m ≤ F (m*d) * (m*d)^(m*d)) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let C := (2*d)*(c+1)
  let p := 4*d
  let T := 4*(p+1+C)
  filter_upwards [eventually_ge_atTop ((T+1)*d)] with n hn
  let m := n/d
  let q := m*d
  have hT : T+1 ≤ m := (Nat.le_div_iff_mul_le width).2 hn
  have hm : 0 < m := by omega
  have hq : q ≤ n := Nat.div_mul_le_self n d
  have hpos : 0 < q := Nat.mul_pos hm width
  have hn' : 0 < n := hpos.trans_le hq
  have len : n ≤ 2*q := by
    have H : d*m+n%d=n := Nat.div_add_mod n d
    have He : q+n%d=n := by simpa only [q,Nat.mul_comm d m] using H
    have hdq : d ≤ q := Nat.le_mul_of_pos_left _ hm
    have hr := Nat.mod_lt n width
    omega
  have scaled : n*(c+1) ≤ C*m := calc
    n*(c+1) ≤ (2*q)*(c+1) := Nat.mul_le_mul_right _ len
    _ = C*m := by dsimp [C,q]; ring
  have nbase : n ≤ C*m := (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)).trans scaled
  have ncbase : n*c ≤ C*m := (Nat.mul_le_mul_left n (Nat.le_succ c)).trans scaled
  have powSize : 2*n ≤ p*m := (Nat.mul_le_mul_left 2 len).trans_eq (by dsimp [p,q]; ring)
  have posBase : 0 < C*m := hn'.trans_le nbase
  by_contra! small
  have hi := (mono hq).trans small
  have hqq : q^q ≤ n^n := (Nat.pow_le_pow_left hq q).trans (Nat.pow_le_pow_right hn' hq)
  have contradiction : m.factorial^m ≤ (C*m)^(p*m) := calc
    m.factorial^m ≤ F q*q^q := bound m
    _ ≤ (n.factorial*c^n)*n^n := Nat.mul_le_mul hi hqq
    _ ≤ (n*c)^n*n^n := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ n.factorial_le_pow)
    _ ≤ (C*m)^n*(C*m)^n := Nat.mul_le_mul (Nat.pow_le_pow_left ncbase n) (Nat.pow_le_pow_left nbase n)
    _ = (C*m)^(2*n) := by rw [two_mul,pow_add]
    _ ≤ (C*m)^(p*m) := Nat.pow_le_pow_right posBase powSize
  have H := Nat.pow_lt_pow_left (factorial_dominates_scaled_power C p m (show T ≤ m by omega)) hm.ne'
  rw [←pow_mul] at H
  exact contradiction.not_gt H

/-- A fixed first-order formula ordering arbitrarily long freely
reorderable finite sets forces the actual normalized labelled root
liminf to equal infinity in the original group action. b may even vary
with the finite configuration; no Stirling asymptotics are assumed. -/
theorem hidden_parameter_order_liminf_top {α : Type*} [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) {k : ℕ} (φ : (actionLanguage G).Formula (Fin k ⊕ Bool))
    (ordered : ∀ m : ℕ, ∃ (b : Fin k → α) (t : Fin m → α),
      (∀ i j, comparisonAt G φ b (t i) (t j) ↔ i < j) ∧
      ∀ σ : Equiv.Perm (Fin m), MatchOrbit G ∅ t (t ∘ σ)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  have raw (m : ℕ) : m.factorial^m ≤ F (m*(1+k)) * (m*(1+k))^(m*(1+k)) := by
    let : Finite (TupleOrbits G α (m*(1+k))) := oligo _
    obtain ⟨b,t,hs,hf⟩ := ordered m
    exact hidden_parameter_order_bound G b t φ hs hf
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_order_tables F (show 0<1+k by omega) (labelled_orbits_mono oligo) raw c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

#print axioms factorial_escape_of_order_tables
#print axioms hidden_parameter_order_liminf_top
end KiwiLean.R418
```

## `KiwiLean/R418/TupleCodingGrowth.lean`

```lean
import KiwiLean.R418.TupleCodingGrid
import KiwiLean.R418.HiddenOrderGrowth

/-! A fixed-size tuple-coding configuration forces the lower labelled
rate to infinity. A table of side floor(n/D) for a fixed sufficiently
large D already suffices: after paying the anchors the squared cell
supply still defeats the one-factorial normalization. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal

theorem factorial_escape_of_grid_counts (F : ℕ → ℕ) (p l : ℕ)
    (tables : ∀ m n, p+m*l ≤ n → ∃ d ≤ p+m*l, (m^2-n)^(n-d) ≤ F n) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let D := 8*(p+l+1)
  let K := 6*D*(c+1)
  let T := 2*(K^2+2*D+1)
  filter_upwards [eventually_ge_atTop (T*D)] with n hn
  let m := n/D
  let w := m/2
  have hwid : 0 < D := by dsimp [D]; positivity
  have hT : T ≤ m := (Nat.le_div_iff_mul_le hwid).2 hn
  have hm : 0 < m := by dsimp [T] at hT; omega
  have hw : 0 < w := by dsimp [T] at hT; dsimp [w]; omega
  have hK : K^2 ≤ w := by dsimp [T] at hT; dsimp [w]; omega
  have hD : 2*D ≤ w := by dsimp [T] at hT; dsimp [w]; omega
  have hq : m*D ≤ n := Nat.div_mul_le_self n D
  have hn' : 0 < n := (Nat.mul_pos hm hwid).trans_le hq
  have ncap : n ≤ 2*(m*D) := by
    have H : D*m+n%D=n := Nat.div_add_mod n D
    rw [Nat.mul_comm D m] at H
    have hdq := Nat.le_mul_of_pos_left D hm
    have hr := Nat.mod_lt n hwid
    omega
  have mcap : m ≤ 3*w := by dsimp [w]; omega
  have upper : n ≤ 6*D*w := calc
    n ≤ 2*(m*D) := ncap
    _ ≤ 2*((3*w)*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mcap)
    _ = _ := by ring
  have anchor : 4*(p+m*l) ≤ n := calc
    4*(p+m*l) ≤ 4*((p+l+1)*m) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.le_mul_of_pos_right p hm])
    _ ≤ m*D := by dsimp [D]; nlinarith only [Nat.zero_le ((p+l+1)*m)]
    _ ≤ n := hq
  obtain ⟨d,hanc,grid⟩ := tables m n (by omega)
  have high : n+w^2 ≤ m^2 := calc
    n+w^2 ≤ (6*D)*w+w^2 := Nat.add_le_add_right upper _
    _ ≤ (3*w)*w+w^2 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ = (2*w)^2 := by ring
    _ ≤ m^2 := Nat.pow_le_pow_left (by dsimp [w]; omega) _
  have core : w^2 ≤ m^2-n := by omega
  have pos : 0 < m^2-n := (Nat.pow_pos hw).trans_le core
  have base : (c+1)*n ≤ K*w := calc
    (c+1)*n ≤ (c+1)*(6*D*w) := Nat.mul_le_mul_left _ upper
    _ = K*w := by dsimp [K]; ring
  have four : ((c+1)*n)^4 ≤ (m^2-n)^3 := calc
    ((c+1)*n)^4 ≤ (K*w)^4 := Nat.pow_le_pow_left base _
    _ = (K^2)^2*w^4 := by ring
    _ ≤ w^2*w^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK _)
    _ = (w^2)^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left core _
  have product : ((c+1)*n)^n ≤ (m^2-n)^(n-d) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc (((c+1)*n)^n)^4 = (((c+1)*n)^4)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n 4]
         _ ≤ ((m^2-n)^3)^n := Nat.pow_le_pow_left four _
         _ = (m^2-n)^(3*n) := (pow_mul ..).symm
         _ ≤ (m^2-n)^(4*(n-d)) := Nat.pow_le_pow_right pos (by omega)
         _ = ((m^2-n)^(n-d))^4 := by rw [pow_mul']
  calc n.factorial*c^n ≤ n^n*c^n := Nat.mul_le_mul_right _ n.factorial_le_pow
       _ = (n*c)^n := (mul_pow ..).symm
       _ < ((c+1)*n)^n := Nat.pow_lt_pow_left (by nlinarith only [hn']) hn'.ne'
       _ ≤ F n := product.trans grid

/-- An actual quadratic supply of distinguishable singleton cells after
a linear anchor cost forces the normalized labelled lower rate to infinity.
This applies to literal formula grids and to independent finite switches. -/
theorem anchored_grids_liminf_top {α : Type*} (G : Subgroup (Equiv.Perm α)) (p l : ℕ)
    (counts : ∀ m n, p+m*l ≤ n → ∃ d ≤ p+m*l,
      (m^2-n)^(n-d) ≤ Nat.card (TupleOrbits G α n)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_grid_counts F p l counts c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

/-- The non-model-theoretic half of the reduction to monadic NIP:
actual finite instances of the tuple-coding formula contradict finite
lower labelled growth. The implication from failure of monadic NIP to
those finite instances is the distinct BL theorem, not assumed as an
axiom of this file. -/
theorem formula_grids_liminf_top {α : Type*} (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (GridVariables p a b))
    (grids : ∀ m, Nonempty (FormulaGrid G φ m)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  have counts (m n : ℕ) (room : p+m*(a+b) ≤ n) :
      ∃ d ≤ p+m*(a+b), (m^2-n)^(n-d) ≤ F n := by
    let : Finite (TupleOrbits G α n) := oligo _
    exact formula_grid_tuple_bound G (grids m).some room
  exact anchored_grids_liminf_top G p (a+b) counts

#print axioms factorial_escape_of_grid_counts
#print axioms formula_grids_liminf_top
end KiwiLean.R418
```

## `KiwiLean/R418/SingletonCutTools.lean`

```lean
import KiwiLean.R418.MutualCutBridge
import KiwiLean.R418.SingletonCutBase
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Prod.Lex.Basic
import KiwiLean.R418.SingletonCriteriaBase
import Mathlib.Order.Interval.Set.OrdConnected
import KiwiLean.R418.TupleCodingGrowth

/-! Reconstruction of the exact one-exception cut from local coordinate
changes in a linear index order. An interval is bad when changing one
coordinate of an increasing tuple between its endpoints changes the orbit
over the singleton, with arbitrary unchanged finite padding. The
hypothesis that no two such intervals are disjoint is explicitly
separate from its finite-growth proof. No density/completion needed. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

def BadSingletonInterval (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) (a b : ι) : Prop :=
  a < b ∧ ∃ (n : ℕ) (p q : Fin n ↪o ι) (i : Fin n), p i = a ∧ q i = b ∧
    (∀ j, j ≠ i → p j = q j) ∧ ¬ MatchOrbit G {y} (I ∘ p) (I ∘ q)

private def minPrefix {n : ℕ} (p q : Fin n ↪o ι) (r : ℕ) : Fin n ↪o ι :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun j : Fin n => if j.val < r then min (p j) (q j) else p j) by
    intro i j h
    dsimp only
    split_ifs with hi hj hj
    · exact lt_min ((min_le_left ..).trans_lt (p.strictMono h)) ((min_le_right ..).trans_lt (q.strictMono h))
    · exact (min_le_left ..).trans_lt (p.strictMono h)
    · exact False.elim (hi (lt_trans h hj))
    · exact p.strictMono h)

private theorem match_minPrefix {I : ι → α} {y : α} {n : ℕ} (p q : Fin n ↪o ι)
    (agree : ∀ i, ¬ BadSingletonInterval G I y (min (p i) (q i)) (p i)) (r : ℕ) :
    MatchOrbit G {y} (I ∘ p) (I ∘ minPrefix p q r) := by
  induction r with
  | zero =>
    have e : (I ∘ minPrefix p q 0) = I ∘ p := by
      funext i; simp [minPrefix,Function.comp_apply]
    rw [e]; exact MatchOrbit.refl ..
  | succ r ih =>
    apply ih.trans
    have same (j : Fin n) (hj : j.val ≠ r) : minPrefix p q r j = minPrefix p q (r+1) j := by
      change (if j.val < r then _ else _) = (if j.val < r+1 then _ else _)
      by_cases h : j.val < r <;> simp [h,show j.val < r+1 ↔ j.val < r by omega]
    by_cases hr : r < n
    · let i : Fin n := ⟨r,hr⟩
      have ha : minPrefix p q (r+1) i = min (p i) (q i) := ite_eq_left (by dsimp [i]; omega)
      have hb : minPrefix p q r i = p i := ite_eq_right (by dsimp [i]; omega)
      rcases (min_le_left (p i) (q i)).lt_or_eq with h|h
      · by_contra no
        apply agree i
        refine ⟨h,n,minPrefix p q (r+1),minPrefix p q r,i,ha,hb,?_,fun hm => no hm.symm⟩
        intro j hj
        exact (same j (fun he => hj (Fin.ext he))).symm
      · have he : I ∘ minPrefix p q r = I ∘ minPrefix p q (r+1) := by
          funext j
          by_cases hj : j=i
          · subst j; exact congrArg I ((hb.trans h.symm).trans ha.symm)
          · exact congrArg I (same j (fun eq => hj (Fin.ext eq)))
        rw [he]; exact MatchOrbit.refl ..
    · have he : I ∘ minPrefix p q r = I ∘ minPrefix p q (r+1) := by
        funext j; exact congrArg I (same j (by have := j.isLt; omega))
      rw [he]; exact MatchOrbit.refl ..

/-- A pairwise-intersecting collection of actual bad coordinate intervals
produces a Dedekind cut with at most one omitted index and the exact joint
left/right orbit-profile property needed downstream. -/
theorem one_exception_cut_of_intersecting_intervals (I : ι → α) (y : α)
    (cross : ∀ a b c d, BadSingletonInterval G I y a b → BadSingletonInterval G I y c d → ¬ b < c) :
    ∃ (C : SplitProfile G I y) (e : Option ι), ∀ j, some j ≠ e → j ∈ C.L ∪ C.R := by
  classical
  let L : Set ι := {s | ∃ a b, BadSingletonInterval G I y a b ∧ s < a}
  let R : Set ι := {s | ∃ u, u < s ∧ u ∉ L}
  have lower : IsLowerSet L := by
    rintro a b hab ⟨c,d,hc,ha⟩
    exact ⟨c,d,hc,hab.trans_lt ha⟩
  have upper : IsUpperSet R := by
    rintro a b hab ⟨u,hu,hn⟩; exact ⟨u,hu.trans_le hab,hn⟩
  have dis : Disjoint L R := Set.disjoint_left.mpr (by rintro x hx ⟨u,hu,hn⟩; exact hn (lower hu.le hx))
  have miss (x z : ι) (hx : x ∉ L ∪ R) (hz : z ∉ L ∪ R) : x=z := by
    rcases lt_trichotomy x z with h|h|h
    · exact False.elim (hz (Or.inr ⟨x,h,fun H => hx (Or.inl H)⟩))
    · exact h
    · exact False.elim (hx (Or.inr ⟨z,h,fun H => hz (Or.inl H)⟩))
  obtain ⟨e,he⟩ : ∃ e : Option ι, ∀ j, some j ≠ e → j ∈ L ∪ R := by
    by_cases all : ∀ x, x ∈ L ∪ R
    · exact ⟨none,fun j _ => all j⟩
    · obtain ⟨x,hx⟩ := Classical.not_forall.mp all
      exact ⟨some x,fun j h => by by_contra no; exact h (congrArg some (miss j x no hx))⟩
  have hfinite : (L ∪ R)ᶜ.Finite := by
    cases e with
    | none => exact Set.finite_empty.subset (fun x hx => False.elim (hx (he x (by simp))))
    | some x =>
      apply (Set.finite_singleton x).subset
      intro a ha
      by_contra no
      exact ha (he a (fun h => no (Set.mem_singleton_iff.mpr (Option.some.inj h))))
  have notL {a b : ι} (hb : b ∈ L) : ¬ BadSingletonInterval G I y a b := by
    obtain ⟨c,d,bad,lt⟩ := hb
    exact fun h => cross a b c d h bad lt
  have notR {a b : ι} (ha : a ∈ R) : ¬ BadSingletonInterval G I y a b := by
    obtain ⟨s,lt,out⟩ := ha
    exact fun bad => out ⟨a,b,bad,lt⟩
  refine ⟨⟨L,R,lower,upper,dis,hfinite,?_⟩,e,he⟩
  intro n p q hp hq cnt
  have slots := equal_leftSlots lower p q cnt
  have agree (i : Fin n) : p i ∈ L ↔ q i ∈ L := by
    rw [← mem_leftSlots L p i,← mem_leftSlots L q i,slots]
  have no (x z : ι) (hx : x∈L ∪ R) (hz : z∈L ∪ R) (iffL : x∈L ↔ z∈L) :
      ¬ BadSingletonInterval G I y (min x z) x := by
    rcases hx with hx|hx
    · exact notL hx
    · have hnot := fun h => (Set.disjoint_left.mp dis) h hx
      have hr := hz.resolve_left (fun H => hnot (iffL.mpr H))
      rcases le_total x z with h|h
      · rw [min_eq_left h]; exact notR hx
      · rw [min_eq_right h]; exact notR hr
  have h1 := match_minPrefix p q (fun i => no _ _ (hp i) (hq i) (agree i)) n
  have h2 := match_minPrefix q p (fun i => no _ _ (hq i) (hp i) (agree i).symm) n
  have eq : I ∘ minPrefix p q n = I ∘ minPrefix q p n := by
    funext j
    change I (if j.val < n then min _ _ else _) = I (if j.val < n then min _ _ else _)
    rw [ite_eq_left j.isLt,ite_eq_left j.isLt,min_comm]
  exact h1.trans (eq.symm ▸ h2.symm)

#print axioms one_exception_cut_of_intersecting_intervals
end KiwiLean.R418

/-! Two families of windows can be made monochromatic in their active
coordinate *simultaneously for all possible opposite tuples*, including
anchor entries that lie inside the other test's interval. The second
reservoir is made large enough first, the first is then thinned against
that entire finite reservoir, and only then is the second one thinned
against the now bounded first family. -/
namespace KiwiLean.R418
open Finset
variable {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

abbrev WingSlots (m w : ℕ) := Fin m ×ₗ Fin w
abbrev WingKeys (m w : ℕ) := Fin w ⊕ Fin 2 × WingSlots m w

/-- Labels for entries of either the center or one of the neutral wings. -/
def wingValue {σ : Type*} [LinearOrder σ] {m w : ℕ} (center : Fin w → σ)
    (wings : Fin 2 → WingSlots m w ↪o σ) : WingKeys m w → σ :=
  Sum.elim center (fun z => wings z.1 z.2)

private theorem ordered_infinite_color {σ c : Type*} [LinearOrder σ] [Finite c] (S : Set σ)
    (hs : S.Infinite) (color : σ → c) (τ : Type*) [Fintype τ] [LinearOrder τ] :
    ∃ e : τ ↪o σ, (∀ a, e a ∈ S) ∧ ∀ a b, color (e a)=color (e b) := by
  let : Infinite S := hs.to_subtype
  obtain ⟨col,hc⟩ := Finite.exists_infinite_fiber (color ∘ (Subtype.val : S → σ))
  let T := (color ∘ (Subtype.val : S → σ)) ⁻¹' ({col} : Set c)
  let : Infinite T := hc
  let f := (nonempty_orderEmbedding_of_finite_infinite τ T).some
  let g : T ↪o σ := (OrderEmbedding.subtype (· ∈ T)).trans (OrderEmbedding.subtype (· ∈ S))
  exact ⟨f.trans g,fun a => (f a).val.property,fun a b => (f a).property.trans (f b).property.symm⟩

private theorem ordered_finite_color {σ c : Type*} [LinearOrder σ] [Fintype c] [Nonempty c]
    (pool : Finset σ) (color : σ → c) (τ : Type*) [Fintype τ] [LinearOrder τ]
    (room : Fintype.card c * Fintype.card τ ≤ pool.card) :
    ∃ e : τ ↪o σ, (∀ a, e a ∈ pool) ∧ ∀ a b, color (e a)=color (e b) := by
  classical
  obtain ⟨col,_,hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=pool) (t:=(univ : Finset c)) (f:=color) (fun _ _ => mem_univ _) univ_nonempty
    (by simpa only [card_univ] using room)
  obtain ⟨V,hV,hv⟩ := exists_subset_card_eq hc
  let e := (Fintype.orderIsoFinOfCardEq τ rfl).symm.toOrderEmbedding.trans (V.orderEmbOfFin hv)
  have he (j : τ) := mem_filter.mp (hV (V.orderEmbOfFin_mem hv ((Fintype.orderIsoFinOfCardEq τ rfl).symm j)))
  exact ⟨e,fun j => (he j).1,fun i j => (he i).2.trans (he j).2.symm⟩

theorem coupled_neutral_wings (A : Fin 2 → Set ι) (B : Fin 2 → Set κ)
    (aInf : ∀ s, (A s).Infinite) (bInf : ∀ s, (B s).Infinite) {w v : ℕ}
    (cA : Fin w → ι) (cB : Fin v → κ) (testA : ι → (Fin v → κ) → Prop)
    (testB : κ → (Fin w → ι) → Prop) (m : ℕ) :
    ∃ (l : Fin 2 → WingSlots m w ↪o ι) (r : Fin 2 → WingSlots m v ↪o κ),
      (∀ s t, l s t ∈ A s) ∧ (∀ s t, r s t ∈ B s) ∧
      (∀ s a b (z : Fin v → WingKeys m v),
        testA (l s a) (wingValue cB r ∘ z) ↔ testA (l s b) (wingValue cB r ∘ z)) ∧
      (∀ s a b (z : Fin w → WingKeys m w),
        testB (r s a) (wingValue cA l ∘ z) ↔ testB (r s b) (wingValue cA l ∘ z)) := by
  classical
  let C := (Fin w → WingKeys m w) → Prop
  let n := Fintype.card C * Fintype.card (WingSlots m v)
  choose P hP hn using fun s => (bInf s).exists_subset_card_eq n
  let R := univ.image cB ∪ univ.biUnion P
  let colA (x : ι) (addr : Fin v → R) : Prop := testA x (Subtype.val ∘ addr)
  choose l hl monoL using fun s => ordered_infinite_color (A s) (aInf s) colA (WingSlots m w)
  let colB (x : κ) (addr : Fin w → WingKeys m w) : Prop := testB x (wingValue cA l ∘ addr)
  choose r hr monoR using fun s => ordered_finite_color (P s) colB (WingSlots m v)
    (show Fintype.card C * Fintype.card (WingSlots m v) ≤ (P s).card from (hn s).ge)
  have covered (x : WingKeys m v) : wingValue cB r x ∈ R := by
    rcases x with t|⟨s,t⟩
    · exact mem_union_left _ (mem_image_of_mem cB (mem_univ t))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨s,mem_univ _,hr s t⟩)
  refine ⟨l,r,hl,fun s t => hP s (hr s t),?_,?_⟩
  · intro s a b z
    let addr (t : Fin v) : R := ⟨wingValue cB r (z t),covered _⟩
    exact Iff.of_eq (congrFun (monoL s a b) addr)
  · intro s a b z
    exact Iff.of_eq (congrFun (monoR s a b) z)

#print axioms coupled_neutral_wings
end KiwiLean.R418

/-! Any finite order-preserving relabelling of an indiscernible row
transports its entries. A convex open gap therefore remains indiscernible
over arbitrary named exterior entries, and disjoint gaps may be moved
independently while fixing common finite padding. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

theorem indisc_finite_order_transport {I : ι → α} {D : Finset α}
    (ind : OrbitIndiscernibleOn G I Set.univ D) {τ : Type*} [Fintype τ]
    (p q : τ → ι) (pinj : Function.Injective p) (ord : ∀ i j, p i < p j → q i < q j) :
    MatchOrbit G D (I ∘ p) (I ∘ q) := by
  let : LinearOrder τ := LinearOrder.lift' p pinj
  let P : τ ↪o ι := .ofStrictMono p (fun _ _ h => h)
  let Q : τ ↪o ι := .ofStrictMono q (fun a b h => ord a b h)
  let e := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨g,hg,fix,move⟩ := ind _ (e.toOrderEmbedding.trans P) (e.toOrderEmbedding.trans Q)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨g,hg,fix,fun j => ?_⟩
  have H := move (e.symm j)
  change g (I (p (e (e.symm j))))=I (q (e (e.symm j))) at H
  change g (I (p j))=I (q j)
  simpa only [e.apply_symm_apply] using H

theorem convex_gap_indiscernible [DecidableEq α] {I : ι → α} {D E : Finset α} (ind : OrbitIndiscernibleOn G I Set.univ D)
    {S : Set ι} (conv : S.OrdConnected) (outside : ∀ a ∈ E, ∃ t ∉ S, I t=a) :
    OrbitIndiscernibleOn G I S (D ∪ E) := by
  classical
  choose t out ht using fun a : E => outside a.val a.property
  have inj : Function.Injective t := fun a b eq => Subtype.ext ((ht a).symm.trans ((congrArg I eq).trans (ht b)))
  intro n p q hp hq
  let u := Sum.elim (p : Fin n → ι) t
  let v := Sum.elim (q : Fin n → ι) t
  have ui : Function.Injective u := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (p.injective he)
    · exact False.elim (out b ((show p a = t b from he) ▸ hp a))
    · exact False.elim (out a ((show t a = p b from he).symm ▸ hp b))
    · exact congrArg Sum.inr (inj he)
  have ord : ∀ a b, u a < u b → v a < v b := by
    rintro (i|i) (j|j) h
    · exact q.strictMono (p.lt_iff_lt.mp h)
    · by_contra! no
      exact out j (conv.out (hp i) (hq i) ⟨le_of_lt (show p i<t j from h),no⟩)
    · by_contra! no
      exact out i (conv.out (hq j) (hp j) ⟨no,le_of_lt (show t i<p j from h)⟩)
    · exact h
  obtain ⟨g,hg,fix,mv⟩ := indisc_finite_order_transport ind u v ui ord
  refine ⟨g,hg,?_,fun i => mv (Sum.inl i)⟩
  intro z hz
  rcases mem_union.mp hz with h|h
  · exact fix z h
  · have H : g (I (t ⟨z,h⟩))=I (t ⟨z,h⟩) := mv (Sum.inr ⟨z,h⟩)
    rwa [ht] at H

private theorem match_finite_in_gap {I : ι → α} {S : Set ι} {τ : Type*} [LinearOrder τ] [Fintype τ] {P : Finset α}
    (h : OrbitIndiscernibleOn G I S P) (f g : τ ↪o ι) (hf : ∀j, f j∈S) (hg : ∀j, g j∈S) :
    MatchOrbit G P (I ∘ f) (I ∘ g) := by
  let o := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨u,hu,fix,mv⟩ := h _ (o.toOrderEmbedding.trans f) (o.toOrderEmbedding.trans g)
    (fun j => hf _) (fun j => hg _)
  refine ⟨u,hu,fix,fun j => ?_⟩
  have H := mv (o.symm j)
  change u (I (f (o (o.symm j))))=I (g (o (o.symm j))) at H
  change u (I (f j))=I (g j)
  simpa only [o.apply_symm_apply] using H

/-- Two ordered gaps of the *same* original indiscernible sequence may
be spliced separately at any finite positions, without paying for an
automorphism fixing an infinite opposite segment. -/
theorem move_two_convex_gaps [DecidableEq α] {I : ι → α} {D E : Finset α} (ind : OrbitIndiscernibleOn G I Set.univ D)
    {S T : Set ι} (sconv : S.OrdConnected) (tconv : T.OrdConnected)
    (dis : Disjoint S T) (outside : ∀ a ∈ E, ∃ t ∉ S ∪ T, I t=a)
    {u v : Type*} [Fintype u] [Fintype v] [LinearOrder u] [LinearOrder v]
    (a a' : u ↪o ι) (b b' : v ↪o ι) (ha : ∀j, a j ∈ S) (ha' : ∀j, a' j ∈ S)
    (hb : ∀j, b j ∈ T) (hb' : ∀j, b' j ∈ T) :
    ∃ g : G, (∀x∈D ∪ E, g.val x=x) ∧ (∀i, g.val (I (a i))=I (a' i)) ∧ ∀j, g.val (I (b j))=I (b' j) := by
  classical
  let A := univ.image (I ∘ a')
  let B := univ.image (I ∘ b)
  have ai : OrbitIndiscernibleOn G I S (D ∪ (E ∪ B)) := convex_gap_indiscernible ind sconv (by
    intro x hx
    rcases mem_union.mp hx with he|h
    · obtain ⟨t,nt,rfl⟩ := outside x he; exact ⟨t,fun z => nt (Or.inl z),rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ⟨b j,fun z => Set.disjoint_left.mp dis z (hb j),rfl⟩)
  have bi : OrbitIndiscernibleOn G I T (D ∪ (E ∪ A)) := convex_gap_indiscernible ind tconv (by
    intro x hx
    rcases mem_union.mp hx with he|h
    · obtain ⟨t,nt,rfl⟩ := outside x he; exact ⟨t,fun z => nt (Or.inr z),rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact ⟨a' j,fun z => Set.disjoint_left.mp dis (ha' j) z,rfl⟩)
  obtain ⟨f,hf,ff,fm⟩ := match_finite_in_gap ai a a' ha ha'
  obtain ⟨g,hg,gf,gm⟩ := match_finite_in_gap bi b b' hb hb'
  refine ⟨⟨g*f,G.mul_mem hg hf⟩,?_,?_,?_⟩
  · intro x hx
    change g (f x)=x
    rw [ff x (by simpa only [← union_assoc] using (mem_union_left B hx)),
      gf x (by simpa only [← union_assoc] using (mem_union_left A hx))]
  · intro j
    change g (f (I (a j)))=I (a' j)
    rw [show f (I (a j))=I (a' j) from fm j]
    exact gf _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem (I ∘ a') (mem_univ j))))
  · intro j
    change g (f (I (b j)))=I (b' j)
    rw [show f (I (b j))=I (b j) from ff _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem (I ∘ b) (mem_univ j))))]
    exact gm j

#print axioms move_two_convex_gaps
end KiwiLean.R418

/-! A quantitative actual-action obstruction which descends through a
finite-coordinate coding, even if the coded tuple sort itself has
superfactorial growth. The counted cells remain actual singletons. -/
namespace KiwiLean.R418
open Finset Filter
variable {α β : Type*}

structure RigidSquare (G : Subgroup (Equiv.Perm α)) (y : α) (m : ℕ) where
  anchors : Finset α
  cell : Fin m × Fin m → α
  mobile : ∀u, ∃g : G, g.val y=cell u
  separate : ∀f : G, (∀x∈anchors,f.val x=x) → ∀u v, f.val (cell u)=cell v → u=v

theorem rigid_squares_liminf_top (G : Subgroup (Equiv.Perm α)) (y : α)
    (oligo : ∀n, Finite (TupleOrbits G α n)) (p l : ℕ)
    (tables : ∀m, ∃table : RigidSquare G y m, table.anchors.card ≤ p+m*l) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  classical
  apply anchored_grids_liminf_top G p l
  intro m n room
  let : Finite (TupleOrbits G α n) := oligo n
  obtain ⟨T,ht⟩ := tables m
  have ci : Function.Injective T.cell := fun u v h => T.separate 1 (by simp) u v h
  let C := univ.image T.cell
  have cc : C.card=m^2 := by simp only [C,card_image_of_injective _ ci,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  refine ⟨T.anchors.card,ht,?_⟩
  rw [← cc]
  apply anchored_cell_orbit_count G T.anchors C (ht.trans room)
  intro f fix a ha b hb eq
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  exact congrArg T.cell (T.separate f fix u v eq)

/-- Passing to a group acting on points and tuplified points may inflate
the growth of its ambient action. A rigid square on the point sort
nevertheless descends with just a bounded anchor-width loss; fixed base
parameters cost a fixed additive term. -/
theorem rigid_square_coordinate_descent (G : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β))
    (point : α ↪ β) (named : Finset α) (support : β → Finset α) (width : ℕ)
    (size : ∀b, (support b).card ≤ width)
    (lift : ∀g : G, (∀x∈named,g.val x=x) → ∃h : H,
      (∀x, h.val (point x)=point (g.val x)) ∧ ∀b, (∀x∈support b,g.val x=x) → h.val b=b)
    (real : ∀h : H, ∃g : G, ∀x, h.val (point x)=point (g.val x))
    (y : α) {m : ℕ} (T : RigidSquare H (point y) m) :
    ∃ S : RigidSquare G y m, S.anchors.card ≤ named.card + width*T.anchors.card := by
  classical
  choose h cell using T.mobile
  choose g track using fun u => real (h u)
  let c (u : Fin m × Fin m) := (g u).val y
  have key (u : Fin m × Fin m) : point (c u)=T.cell u := (track u y).symm.trans (cell u)
  let D := named ∪ T.anchors.biUnion support
  have cap : D.card ≤ named.card+width*T.anchors.card := (card_union_le ..).trans (Nat.add_le_add_left
    ((card_biUnion_le ..).trans (calc
      ∑ b ∈ T.anchors, (support b).card ≤ ∑ _b ∈ T.anchors, width := sum_le_sum (fun b _ => size b)
      _ = width*T.anchors.card := by simp [Nat.mul_comm])) _)
  refine ⟨⟨D,c,fun u => ⟨g u,rfl⟩,?_⟩,cap⟩
  intro f fix u v eq
  obtain ⟨k,kg,ks⟩ := lift f (fun x hx => fix x (mem_union_left _ hx))
  apply T.separate k (fun b hb => ks b (fun x hx => fix x (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hx⟩)))) u v
  rw [← key,← key,kg,eq]

#print axioms rigid_square_coordinate_descent
end KiwiLean.R418
```

## `KiwiLean/R418/SingletonCut.lean`

```lean
import KiwiLean.R418.SingletonCutTools
import Mathlib.Order.Interval.Set.Infinite

/-! A direct obstruction to two disjoint singleton-cut intervals.
Unlike two independent broken rows, each marker test can use an entire
tuple from the opposite moving window. Coupled finite thinning handles
exactly this two-way dependence. -/
namespace KiwiLean.R418
open Finset Filter
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

structure BufferedWindow (ι : Type*) [LinearOrder ι] where
  width : ℕ
  gap : Set ι
  convex : gap.OrdConnected
  center : Fin width ↪o ι
  lo : Fin width
  hi : Fin width
  center_mem : ∀j, center j ∈ gap
  bounds : ∀j, center lo ≤ center j ∧ center j ≤ center hi
  wings : Fin 2 → Set ι
  infinite : ∀s, (wings s).Infinite
  wing_mem : ∀s, wings s ⊆ gap
  below : ∀x∈wings 0, x < center lo
  above : ∀x∈wings 1, center hi < x

def slidingKey {m w : ℕ} (i k : Fin m) (t : Fin w) : WingKeys m w :=
  if k < i then Sum.inr (0,toLex (k,t)) else if k=i then Sum.inl t else Sum.inr (1,toLex (k,t))

def BufferedWindow.slide (C : BufferedWindow ι) {m : ℕ}
    (l : Fin 2 → WingSlots m C.width ↪o ι) (ins : ∀s t, l s t ∈ C.wings s)
    (i : Fin m) : WingSlots m C.width ↪o ι :=
  .ofStrictMono (fun a : WingSlots m C.width => if (ofLex a).1 < i then l 0 a else
    if (ofLex a).1=i then C.center (ofLex a).2 else l 1 a) (by
    intro a b hab
    have H := Prod.Lex.lt_iff.mp hab
    change (if (ofLex a).1 < i then l 0 a else if (ofLex a).1 = i then C.center (ofLex a).2 else l 1 a) <
      (if (ofLex b).1 < i then l 0 b else if (ofLex b).1=i then C.center (ofLex b).2 else l 1 b)
    have hL z := C.below _ (ins 0 z)
    have hR z := C.above _ (ins 1 z)
    split_ifs <;> first
      | exact (l 0).strictMono hab
      | exact (l 1).strictMono hab
      | exact (hL a).trans_le (C.bounds _).1
      | exact ((hL a).trans_le (C.bounds C.hi).1).trans (hR b)
      | exact (C.bounds _).2.trans_lt (hR b)
      | exact C.center.strictMono (H.resolve_left (by omega)).2
      | exfalso; rcases H with H|⟨H,_⟩ <;> omega)

theorem BufferedWindow.slide_mem (C : BufferedWindow ι) {m : ℕ}
    (l : Fin 2 → WingSlots m C.width ↪o ι) (ins : ∀s t, l s t ∈ C.wings s) (i : Fin m) (z) :
    C.slide l ins i z ∈ C.gap := by
  change (if (ofLex z).1 < i then l 0 z else if (ofLex z).1=i then C.center (ofLex z).2 else l 1 z) ∈ C.gap
  split_ifs <;> first | exact C.wing_mem _ (ins _ _) | exact C.center_mem _

structure DoubleWindowSystem (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) where
  L : BufferedWindow ι
  R : BufferedWindow ι
  disjoint : Disjoint L.gap R.gap
  fixed : Finset α
  exterior : ∀a∈fixed, ∃t ∉ L.gap ∪ R.gap, I t=a
  leftTest : α → (Fin R.width → α) → α → Prop
  rightTest : α → (Fin L.width → α) → α → Prop
  leftInv : ∀ (g : G), (∀a∈fixed,g.val a=a) → ∀x r z, leftTest (g.val x) (g.val ∘ r) (g.val z) ↔ leftTest x r z
  rightInv : ∀ (g : G), (∀a∈fixed,g.val a=a) → ∀x l z, rightTest (g.val x) (g.val ∘ l) (g.val z) ↔ rightTest x l z
  leftBad : ¬ (leftTest (I (L.center L.lo)) (I ∘ R.center) y ↔ leftTest (I (L.center L.hi)) (I ∘ R.center) y)
  rightBad : ¬ (rightTest (I (R.center R.lo)) (I ∘ L.center) y ↔ rightTest (I (R.center R.hi)) (I ∘ L.center) y)

theorem double_window_rigid_square (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α)
    (ind : OrbitIndiscernibleOn G I Set.univ ∅) (W : DoubleWindowSystem G I y) (m : ℕ) :
    ∃ table : RigidSquare G y m, table.anchors.card ≤ W.fixed.card+m*(W.L.width+W.R.width) := by
  classical
  let P (x : ι) (r : Fin W.R.width → ι) := W.leftTest (I x) (I ∘ r) y
  let Q (x : ι) (l : Fin W.L.width → ι) := W.rightTest (I x) (I ∘ l) y
  obtain ⟨l,r,lin,rin,lneutral,rneutral⟩ := coupled_neutral_wings W.L.wings W.R.wings W.L.infinite W.R.infinite
    W.L.center W.R.center P Q m
  let A (i : Fin m) := W.L.slide l lin i
  let B (i : Fin m) := W.R.slide r rin i
  have move (i j : Fin m) : ∃g : G, (∀x∈W.fixed,g.val x=x) ∧
      (∀s, g.val (I (A i s))=I (l 0 s)) ∧ ∀t, g.val (I (B j t))=I (r 0 t) := by
    obtain ⟨g,fg,la,rb⟩ := move_two_convex_gaps ind W.L.convex W.R.convex W.disjoint W.exterior
      (A i) (l 0) (B j) (r 0) (W.L.slide_mem l lin i) (fun s => W.L.wing_mem 0 (lin 0 s))
      (W.R.slide_mem r rin j) (fun s => W.R.wing_mem 0 (rin 0 s))
    exact ⟨g,fun x hx => fg x (mem_union_right _ hx),la,rb⟩
  choose g gf gl gr using move
  let cell (z : Fin m × Fin m) := (g z.1 z.2).val y
  let a (s : Fin m) (t : Fin W.L.width) := I (l 0 (toLex (s,t)))
  let b (s : Fin m) (t : Fin W.R.width) := I (r 0 (toLex (s,t)))
  let a' (i s : Fin m) (t : Fin W.L.width) := A i (toLex (s,t))
  let b' (i s : Fin m) (t : Fin W.R.width) := B i (toLex (s,t))
  have Akey (i s) : a' i s=wingValue W.L.center l ∘ slidingKey i s := by
    funext t
    change (if s < i then _ else if s=i then _ else _) = wingValue _ _ (if s < i then _ else if s=i then _ else _)
    split_ifs <;> rfl
  have Bkey (i s) : b' i s=wingValue W.R.center r ∘ slidingKey i s := by
    funext t
    change (if s < i then _ else if s=i then _ else _) = wingValue _ _ (if s < i then _ else if s=i then _ else _)
    split_ifs <;> rfl
  let row (s t : Fin m) (z : α) := ¬ (W.leftTest (a s W.L.lo) (b t) z ↔ W.leftTest (a s W.L.hi) (b t) z)
  let col (s t : Fin m) (z : α) := ¬ (W.rightTest (b t W.R.lo) (a s) z ↔ W.rightTest (b t W.R.hi) (a s) z)
  have readA (z : Fin m × Fin m) (s t : Fin m) :
      row s t (cell z) ↔ ¬ (P (a' z.1 s W.L.lo) (b' z.2 t) ↔ P (a' z.1 s W.L.hi) (b' z.2 t)) := by
    have right : (g z.1 z.2).val ∘ (I ∘ b' z.2 t)=b t := funext (fun k => gr z.1 z.2 _)
    have each (k) : W.leftTest (a s k) (b t) (cell z) ↔ P (a' z.1 s k) (b' z.2 t) := by
      have H := W.leftInv (g z.1 z.2) (gf z.1 z.2) (I (a' z.1 s k)) (I ∘ b' z.2 t) y
      rw [right,show (g z.1 z.2).val (I (a' z.1 s k))=a s k from gl _ _ _] at H
      exact H
    exact not_congr (iff_congr (each _) (each _))
  have readB (z : Fin m × Fin m) (s t : Fin m) :
      col s t (cell z) ↔ ¬ (Q (b' z.2 t W.R.lo) (a' z.1 s) ↔ Q (b' z.2 t W.R.hi) (a' z.1 s)) := by
    have left : (g z.1 z.2).val ∘ (I ∘ a' z.1 s)=a s := funext (fun k => gl z.1 z.2 _)
    have each (k) : W.rightTest (b t k) (a s) (cell z) ↔ Q (b' z.2 t k) (a' z.1 s) := by
      have H := W.rightInv (g z.1 z.2) (gf z.1 z.2) (I (b' z.2 t k)) (I ∘ a' z.1 s) y
      rw [left,show (g z.1 z.2).val (I (b' z.2 t k))=b t k from gr _ _ _] at H
      exact H
    exact not_congr (iff_congr (each _) (each _))
  have detect (u : Fin m × Fin m) : row u.1 u.2 (cell u) ∧ col u.1 u.2 (cell u) := by
    have la : a' u.1 u.1 = W.L.center := by funext t; simp [Akey,slidingKey,wingValue]
    have rb : b' u.2 u.2 = W.R.center := by funext t; simp [Bkey,slidingKey,wingValue]
    rw [readA,readB,la,rb]
    exact ⟨W.leftBad,W.rightBad⟩
  have separate (u v : Fin m × Fin m) (h : row u.1 u.2 (cell v) ∧ col u.1 u.2 (cell v)) : u=v := by
    apply Prod.ext
    · by_contra neq
      apply (readA ..).mp h.1
      rw [Bkey,Akey]
      by_cases lt : u.1 < v.1
      · simpa only [Function.comp_apply,slidingKey,ite_eq_left lt,wingValue,Sum.elim_inr] using
          lneutral 0 (toLex (u.1,W.L.lo)) (toLex (u.1,W.L.hi)) (slidingKey v.2 u.2)
      · simpa only [Function.comp_apply,slidingKey,ite_eq_right lt,ite_eq_right neq,wingValue,Sum.elim_inr] using
          lneutral 1 (toLex (u.1,W.L.lo)) (toLex (u.1,W.L.hi)) (slidingKey v.2 u.2)
    · by_contra neq
      apply (readB ..).mp h.2
      rw [Akey,Bkey]
      by_cases lt : u.2 < v.2
      · simpa only [Function.comp_apply,slidingKey,ite_eq_left lt,wingValue,Sum.elim_inr] using
          rneutral 0 (toLex (u.2,W.R.lo)) (toLex (u.2,W.R.hi)) (slidingKey v.1 u.1)
      · simpa only [Function.comp_apply,slidingKey,ite_eq_right lt,ite_eq_right neq,wingValue,Sum.elim_inr] using
          rneutral 1 (toLex (u.2,W.R.lo)) (toLex (u.2,W.R.hi)) (slidingKey v.1 u.1)
  let anchors : (Fin m × Fin W.L.width) ⊕ (Fin m × Fin W.R.width) → α :=
    Sum.elim (Function.uncurry a) (Function.uncurry b)
  let D := W.fixed ∪ univ.image anchors
  have cap : D.card ≤ W.fixed.card+m*(W.L.width+W.R.width) := (card_union_le ..).trans
    (Nat.add_le_add_left ((card_image_le (s:=univ) (f:=anchors)).trans (by simp [Nat.mul_add])) _)
  refine ⟨⟨D,cell,fun u => ⟨g u.1 u.2,rfl⟩,?_⟩,cap⟩
  intro f fix u v eq
  have fe (d : α) (hd : d∈W.fixed) := fix d (mem_union_left _ hd)
  have lfix k : f.val (a u.1 k)=a u.1 k :=
    fix _ (mem_union_right _ (mem_image_of_mem anchors (mem_univ (Sum.inl (u.1,k)))))
  have rfix k : f.val (b u.2 k)=b u.2 k :=
    fix _ (mem_union_right _ (mem_image_of_mem anchors (mem_univ (Sum.inr (u.2,k)))))
  have lkeep (k) : W.leftTest (a u.1 k) (b u.2) (cell v) ↔ W.leftTest (a u.1 k) (b u.2) (cell u) := by
    have H := W.leftInv f fe (a u.1 k) (b u.2) (cell u)
    rwa [lfix,show f.val ∘ b u.2=b u.2 from funext rfix,eq] at H
  have rkeep (k) : W.rightTest (b u.2 k) (a u.1) (cell v) ↔ W.rightTest (b u.2 k) (a u.1) (cell u) := by
    have H := W.rightInv f fe (b u.2 k) (a u.1) (cell u)
    rwa [rfix,show f.val ∘ a u.1=a u.1 from funext lfix,eq] at H
  exact separate u v ⟨(not_congr (iff_congr (lkeep _) (lkeep _))).mpr (detect u).1,
    (not_congr (iff_congr (rkeep _) (rkeep _))).mpr (detect u).2⟩

theorem double_window_system_liminf_top (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    (W : DoubleWindowSystem G I y) : liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ :=
  rigid_squares_liminf_top G y oligo W.fixed.card (W.L.width+W.R.width) (double_window_rigid_square G I y ind W)

#print axioms double_window_rigid_square
#print axioms double_window_system_liminf_top
end KiwiLean.R418

/-! Disjoint bad intervals of the actual dense sequence realize the
two interacting windows. All padding of one test in the other interval
is represented by real coordinates of the other window; only padding
outside both is held fixed. This closes the one-exception singleton cut
directly from the finite labelled liminf. -/
namespace KiwiLean.R418
open Finset Filter
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private structure FrameAt (F : Finset ι) (a b : ι) where
  win : BufferedWindow ι
  first : win.center win.lo=a
  last : win.center win.hi=b
  lowPad : ∀t∈F, t<a → ∀x∈win.gap, t<x
  highPad : ∀t∈F, b<t → ∀x∈win.gap, x<t
  iff_inside : ∀t∈F, t∈win.gap ↔ t∈Set.Icc a b
  addr : ∀t∈F, t∈win.gap → Fin win.width
  addr_eq : ∀t ht h, win.center (addr t ht h)=t

private theorem left_fence [NoMinOrder ι] [DenselyOrdered ι] (F : Finset ι) (a : ι) :
    ∃ z<a, ∀t∈F, t<a → t<z := by
  classical
  let S := F.filter (·<a)
  by_cases ne : S.Nonempty
  · have u : S.max' ne<a := (mem_filter.mp (S.max'_mem ne)).2
    obtain ⟨z,hz,za⟩ := exists_between u
    exact ⟨z,za,fun t ht ha => (S.le_max' t (mem_filter.mpr ⟨ht,ha⟩)).trans_lt hz⟩
  · obtain ⟨z,za⟩ := exists_lt a
    exact ⟨z,za,fun t ht ha => (ne ⟨t,mem_filter.mpr ⟨ht,ha⟩⟩).elim⟩

private theorem right_fence [NoMaxOrder ι] [DenselyOrdered ι] (F : Finset ι) (a : ι) :
    ∃ z, a<z ∧ ∀t∈F, a<t → z<t := by
  classical
  let S := F.filter (a<·)
  by_cases ne : S.Nonempty
  · have u : a<S.min' ne := (mem_filter.mp (S.min'_mem ne)).2
    obtain ⟨z,az,hz⟩ := exists_between u
    exact ⟨z,az,fun t ht ha => hz.trans_le (S.min'_le t (mem_filter.mpr ⟨ht,ha⟩))⟩
  · obtain ⟨z,az⟩ := exists_gt a
    exact ⟨z,az,fun t ht ha => (ne ⟨t,mem_filter.mpr ⟨ht,ha⟩⟩).elim⟩

private noncomputable def interval_frame [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (F : Finset ι) (a b : ι) (ha : a∈F) (hb : b∈F) (ab : a≤b) : FrameAt F a b := by
  classical
  let l := (left_fence F a).choose
  let r := (right_fence F b).choose
  have ll := (left_fence F a).choose_spec
  have rr := (right_fence F b).choose_spec
  let S := F.filter (fun t => t∈Set.Icc a b)
  let e := S.orderIsoOfFin rfl
  let u := S.orderEmbOfFin rfl
  let slot (t : ι) (h : t∈S) := e.symm ⟨t,h⟩
  have atSlot (t : ι) (h : t∈S) : u (slot t h)=t := congrArg Subtype.val (e.apply_symm_apply ⟨t,h⟩)
  have ain : a∈S := mem_filter.mpr ⟨ha,le_rfl,ab⟩
  have bin : b∈S := mem_filter.mpr ⟨hb,ab,le_rfl⟩
  have bounds (j : Fin S.card) : a ≤ u j ∧ u j ≤ b := (mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
  let wing (s : Fin 2) := if s=0 then Set.Ioo l a else Set.Ioo b r
  let W : BufferedWindow ι := {
    width := S.card, gap := Set.Ioo l r, convex := Set.ordConnected_Ioo
    center := u, lo := slot a ain, hi := slot b bin
    center_mem := fun j => ⟨ll.1.trans_le (bounds j).1,(bounds j).2.trans_lt rr.1⟩
    bounds := fun j => by simpa only [atSlot] using bounds j
    wings := wing
    infinite := fun s => by by_cases hs : s=0 <;> simp only [wing,hs,ite_true,ite_false] <;> first | exact Set.Ioo_infinite ll.1 | exact Set.Ioo_infinite rr.1
    wing_mem := fun s t ht => by
      by_cases hs : s=0
      · change t∈(if s=0 then Set.Ioo l a else Set.Ioo b r) at ht
        rw [ite_eq_left hs] at ht
        exact ⟨ht.1,(ht.2.trans_le ab).trans rr.1⟩
      · change t∈(if s=0 then Set.Ioo l a else Set.Ioo b r) at ht
        rw [ite_eq_right hs] at ht
        exact ⟨(ll.1.trans_le ab).trans ht.1,ht.2⟩
    below := fun t h => by change t∈(if (0:Fin 2)=0 then Set.Ioo l a else _) at h; rw [ite_eq_left rfl] at h; rw [atSlot]; exact h.2
    above := fun t h => by change t∈(if (1:Fin 2)=0 then Set.Ioo l a else _) at h; rw [ite_eq_right (by decide)] at h; rw [atSlot]; exact h.1 }
  have inside (t : ι) (ht : t∈F) : t∈W.gap ↔ t∈Set.Icc a b := by
    constructor
    · intro h
      exact ⟨le_of_not_gt (fun z => (not_lt_of_ge h.1.le) (ll.2 t ht z)),
        le_of_not_gt (fun z => (not_lt_of_ge h.2.le) (rr.2 t ht z))⟩
    · intro h
      exact ⟨ll.1.trans_le h.1,h.2.trans_lt rr.1⟩
  refine ⟨W,atSlot a ain,atSlot b bin,fun t ht h x hx => (ll.2 t ht h).trans hx.1,
    fun t ht h x hx => hx.2.trans (rr.2 t ht h),inside,?_,?_⟩
  · exact fun t ht h => slot t (mem_filter.mpr ⟨ht,(inside t ht).mp h⟩)
  · exact fun t ht h => atSlot t _

private def pointedLabel (G : Subgroup (Equiv.Perm α)) {n : ℕ} (a : Fin n → α) (y : α)
    (b : Fin n → α) (z : α) : Prop :=
  MatchOrbit G ∅ (Sum.elim a (fun _ : Unit => y)) (Sum.elim b (fun _ : Unit => z))

private theorem point_same {n : ℕ} (a b : Fin n → α) (y : α) :
    pointedLabel G a y b y ↔ MatchOrbit G {y} a b := by
  constructor
  · rintro ⟨g,hg,_,move⟩
    exact ⟨g,hg,fun x hx => (mem_singleton.mp hx) ▸ move (Sum.inr ()),fun j => move (Sum.inl j)⟩
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|u)
    · exact move j
    · exact fix y (mem_singleton_self _)

private theorem point_move {n : ℕ} (a b : Fin n → α) (y z : α) (g : G) :
    pointedLabel G a y (g.val ∘ b) (g.val z) ↔ pointedLabel G a y b z := by
  have H : MatchOrbit G ∅ (Sum.elim b (fun _ : Unit => z)) (Sum.elim (g.val ∘ b) (fun _ : Unit => g.val z)) := by
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (k|u) <;> rfl
  exact ⟨fun h => h.trans H.symm,fun h => h.trans H⟩

/-- Fill the test's own moving coordinate, all crossed padding from the
opposite window, and the still-fixed exterior coordinates. -/
private theorem window_test_of_break (I : ι → α) (y : α) {F : Finset ι} {a b c d : ι}
    (L : FrameAt F a b) (R : FrameAt F c d) (D : Finset α)
    (named : ∀t∈F, t∉L.win.gap → t∉R.win.gap → I t ∈ D)
    {n : ℕ} (p q : Fin n ↪o ι) (i : Fin n) (pIn : ∀j, p j∈F) (pa : p i=a) (qb : q i=b)
    (same : ∀j, j ≠ i → p j=q j) (broken : ¬ MatchOrbit G {y} (I ∘ p) (I ∘ q)) :
    ∃ test : α → (Fin R.win.width → α) → α → Prop,
      (∀g : G, (∀x∈D,g.val x=x) → ∀x r z, test (g.val x) (g.val ∘ r) (g.val z) ↔ test x r z) ∧
      ¬ (test (I (L.win.center L.win.lo)) (I ∘ R.win.center) y ↔ test (I (L.win.center L.win.hi)) (I ∘ R.win.center) y) := by
  classical
  let fill (x : α) (r : Fin R.win.width → α) (j : Fin n) := if j=i then x else
    if h : p j∈R.win.gap then r (R.addr _ (pIn j) h) else I (p j)
  let test (x : α) (r : Fin R.win.width → α) (z : α) := pointedLabel G (I ∘ p) y (fill x r) z
  have outside (j : Fin n) (neq : j ≠ i) : p j ∉ L.win.gap := by
    intro h
    obtain ⟨hl,hr⟩ := (L.iff_inside _ (pIn j)).mp h
    rcases lt_or_gt_of_ne neq with h|h
    · exact (not_lt_of_ge hl) ((p.strictMono h).trans_eq pa)
    · exact (not_lt_of_ge hr) (qb ▸ same j neq ▸ q.strictMono h)
  refine ⟨test,?_,?_⟩
  · intro g fix x r z
    have H : fill (g.val x) (g.val ∘ r)=g.val ∘ fill x r := by
      funext j
      by_cases hi : j=i
      · simp only [fill,ite_eq_left hi,Function.comp_apply]
      · by_cases hw : p j∈R.win.gap
        · simp only [fill,ite_eq_right hi,dite_eq_left hw,Function.comp_apply]
        · simp only [fill,ite_eq_right hi,dite_eq_right hw,Function.comp_apply,fix _ (named _ (pIn j) (outside j hi) hw)]
    change pointedLabel G (I ∘ p) y (fill (g.val x) (g.val ∘ r)) (g.val z) ↔ pointedLabel G (I ∘ p) y (fill x r) z
    rw [H]
    exact point_move _ _ _ _ _
  · have fill_true (x : α) (j : Fin n) (hj : j≠i) : fill x (I ∘ R.win.center) j=I (p j) := by
      by_cases hw : p j∈R.win.gap
      · simp only [fill,ite_eq_right hj,dite_eq_left hw,Function.comp_apply,R.addr_eq]
      · simp only [fill,ite_eq_right hj,dite_eq_right hw]
    have pe : fill (I (L.win.center L.win.lo)) (I ∘ R.win.center)=I ∘ p := by
      funext j; by_cases eq : j=i
      · subst j; simp only [fill,ite_eq_left rfl,Function.comp_apply,L.first,pa]
      · exact fill_true _ _ eq
    have qe : fill (I (L.win.center L.win.hi)) (I ∘ R.win.center)=I ∘ q := by
      funext j; by_cases eq : j=i
      · subst j; simp only [fill,ite_eq_left rfl,Function.comp_apply,L.last,qb]
      · exact (fill_true _ _ eq).trans (congrArg I (same j eq))
    change ¬ (pointedLabel G _ y (fill _ _) y ↔ pointedLabel G _ y (fill _ _) y)
    rw [pe,qe,point_same,point_same]
    exact fun h => broken (h.mp (MatchOrbit.refl ..))

/-- The order type can be any endless dense linear order, not necessarily
the rationals. A genuine finite parameter-free indiscernible row with two
disjoint pointed-orbit change intervals yields an actual double-window
system on its original permutation domain. -/
theorem disjoint_bad_intervals_realize_windows [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (I : ι → α) (y : α) {a b c d : ι} (hA : BadSingletonInterval G I y a b)
    (hB : BadSingletonInterval G I y c d) (sep : b<c) : Nonempty (DoubleWindowSystem G I y) := by
  classical
  obtain ⟨ab,n,p,q,i,pa,qb,si,bi⟩ := hA
  obtain ⟨cd,k,r,s,j,rc,sd,sj,bj⟩ := hB
  obtain ⟨z,bz,zc⟩ := exists_between sep
  let F := insert z ((indexBlock p ∪ indexBlock q) ∪ (indexBlock r ∪ indexBlock s))
  have pIn (u) : p u ∈ F := mem_insert_of_mem (mem_union_left _ (mem_union_left _ (indexBlock_mem p u)))
  have qIn (u) : q u ∈ F := mem_insert_of_mem (mem_union_left _ (mem_union_right _ (indexBlock_mem q u)))
  have rIn (u) : r u ∈ F := mem_insert_of_mem (mem_union_right _ (mem_union_left _ (indexBlock_mem r u)))
  have sIn (u) : s u ∈ F := mem_insert_of_mem (mem_union_right _ (mem_union_right _ (indexBlock_mem s u)))
  let L := interval_frame F a b (pa ▸ pIn i) (qb ▸ qIn i) ab.le
  let R := interval_frame F c d (rc ▸ rIn j) (sd ▸ sIn j) cd.le
  have sepW : Disjoint L.win.gap R.win.gap := by
    apply Set.disjoint_left.mpr
    intro t ht hs
    exact (not_lt_of_ge (L.highPad z (mem_insert_self ..) bz t ht).le) (R.lowPad z (mem_insert_self ..) zc t hs)
  let X := F.filter (fun t => t∉L.win.gap ∧ t∉R.win.gap)
  let D := X.image I
  have named (t : ι) (ht : t∈F) (nL : t∉L.win.gap) (nR : t∉R.win.gap) : I t ∈ D :=
    mem_image_of_mem I (mem_filter.mpr ⟨ht,nL,nR⟩)
  have ext (x : α) (hx : x∈D) : ∃ t∉L.win.gap ∪ R.win.gap, I t=x := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact ⟨t,fun z => z.elim (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2,rfl⟩
  obtain ⟨A,ai,ah⟩ := window_test_of_break I y L R D named p q i pIn pa qb si bi
  obtain ⟨B,bi,bh⟩ := window_test_of_break I y R L D (fun t ht z w => named t ht w z) r s j rIn rc sd sj bj
  exact ⟨⟨L.win,R.win,sepW,D,ext,A,B,ai,bi,ah,bh⟩⟩

/-- Actual one-cut singleton profile, including the at-most-one exceptional
term and the full joint orbit profiles on the two sides. No model-theoretic
characterization, monadic NIP or abstract widening premise. -/
theorem finite_labelled_liminf_one_cut [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι → α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) : OneCutProfiles G I := by
  intro y
  apply one_exception_cut_of_intersecting_intervals
  intro a b c d hA hB sep
  exact growth (double_window_system_liminf_top G I y oligo ind
    (disjoint_bad_intervals_realize_windows I y hA hB sep).some)

#print axioms disjoint_bad_intervals_realize_windows
#print axioms finite_labelled_liminf_one_cut
end KiwiLean.R418

/-! Working with fixed finite parameter sets and finite-tuplified
indiscernible rows still counts the *original real singletons*. We use a
two-sorted action only as an intermediate encoding, never assume that the
growth bound survives on that larger point-and-tuple sort. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι : Type*} [LinearOrder ι]
abbrev PointTupleSort (α : Type*) (w : ℕ) := α ⊕ (Fin w → α)

def namedStabilizer (G : Subgroup (Equiv.Perm α)) (D : Finset α) : Subgroup (Equiv.Perm α) where
  carrier := {g | g∈G ∧ ∀x∈D,g x=x}
  one_mem' := ⟨G.one_mem,by simp⟩
  mul_mem' {a b} h k := ⟨G.mul_mem h.1 k.1,fun x hx => by change a (b x)=x; rw [k.2 x hx,h.2 x hx]⟩
  inv_mem' {a} h := ⟨G.inv_mem h.1,fun x hx => by apply a.injective; change a (a.symm x)=a x; rw [Equiv.apply_symm_apply,h.2 x hx]⟩

def pointTuplePerm (w : ℕ) : Equiv.Perm α →* Equiv.Perm (PointTupleSort α w) where
  toFun g := Equiv.sumCongr g (Equiv.arrowCongr (Equiv.refl (Fin w)) g)
  map_one' := by ext x; rcases x with a|t <;> rfl
  map_mul' f g := by ext x; rcases x with a|t <;> rfl

def pointTupleAction (G : Subgroup (Equiv.Perm α)) (D : Finset α) (w : ℕ) :
    Subgroup (Equiv.Perm (PointTupleSort α w)) := (namedStabilizer G D).map (pointTuplePerm w)

private def inPoint (α : Type*) (w : ℕ) : α ↪ PointTupleSort α w := ⟨Sum.inl,Sum.inl_injective⟩
private noncomputable def tupleSupport (w : ℕ) (s : PointTupleSort α w) : Finset α := by
  classical
  exact Sum.elim (fun a => {a}) (fun t => univ.image t) s

theorem point_tuple_descend_for_chart (G : Subgroup (Equiv.Perm α)) (D : Finset α) (w : ℕ) (y : α) {m : ℕ}
    (T : RigidSquare (pointTupleAction G D w) (Sum.inl y) m) :
    ∃ S : RigidSquare G y m, S.anchors.card ≤ D.card+(w+1)*T.anchors.card := by
  classical
  apply rigid_square_coordinate_descent G (pointTupleAction G D w) (inPoint α w) D (tupleSupport w) (w+1) _ _ _ y T
  · intro s
    rcases s with a|t
    · simp [tupleSupport]
    · exact (card_image_le (s:=univ) (f:=t)).trans (by simp)
  · intro g fix
    let h : pointTupleAction G D w := ⟨pointTuplePerm w g.val,⟨g.val,⟨g.property,fix⟩,rfl⟩⟩
    refine ⟨h,fun _ => rfl,?_⟩
    rintro (a|t) localFix
    · exact congrArg Sum.inl (localFix a (mem_singleton_self _))
    · exact congrArg Sum.inr (funext fun j => localFix (t j) (mem_image_of_mem t (mem_univ j)))
  · intro h
    obtain ⟨f,hf,eq⟩ := h.property
    exact ⟨⟨f,hf.1⟩,fun x => by change h.val (Sum.inl x)=Sum.inl (f x); rw [←eq]; rfl⟩

/-- Literal finite-order indiscernibility of a sequence of real w-tuples,
over real finite parameters. -/
def TupleRowIndiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α) {w : ℕ}
    (I : ι → Fin w → α) : Prop :=
  ∀ n (p q : Fin n ↪o ι), ∃g : G, (∀x∈D,g.val x=x) ∧ ∀i j,g.val (I (p i) j)=I (q i) j

theorem tuple_row_indiscernible_lift (G : Subgroup (Equiv.Perm α)) (D : Finset α) {w : ℕ}
    (I : ι → Fin w → α) (ind : TupleRowIndiscernible G D I) :
    OrbitIndiscernibleOn (pointTupleAction G D w) (fun i => (Sum.inr (I i) : PointTupleSort α w)) Set.univ ∅ := by
  intro n p q _ _
  obtain ⟨g,fix,move⟩ := ind n p q
  exact ⟨pointTuplePerm w g.val,⟨g.val,⟨g.property,fix⟩,rfl⟩,by simp,fun i => congrArg Sum.inr (funext (move i))⟩

/-- Finite labelled liminf forbids two separated real-singleton changes
even for w-tuple rows and after naming arbitrary real constants D. -/
theorem finite_labelled_liminf_tuple_intervals_intersect [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (D : Finset α) {w : ℕ} (I : ι → Fin w → α) (ind : TupleRowIndiscernible G D I) (y : α)
    {a b c d : ι}
    (hA : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) a b)
    (hB : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) c d) : ¬ b<c := by
  intro sep
  let H := pointTupleAction G D w
  let J (i : ι) : PointTupleSort α w := .inr (I i)
  obtain ⟨W⟩ := disjoint_bad_intervals_realize_windows J (.inl y) hA hB sep
  apply growth
  apply rigid_squares_liminf_top G y oligo (D.card+(w+1)*W.fixed.card) ((w+1)*(W.L.width+W.R.width))
  intro m
  obtain ⟨T,ht⟩ := double_window_rigid_square H J (.inl y) (tuple_row_indiscernible_lift G D I ind) W m
  obtain ⟨S,hs⟩ := point_tuple_descend_for_chart G D w y T
  refine ⟨S,hs.trans ?_⟩
  calc D.card+(w+1)*T.anchors.card ≤ D.card+(w+1)*(W.fixed.card + m*(W.L.width+W.R.width)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
       _ = _ := by ring

#print axioms finite_labelled_liminf_tuple_intervals_intersect
end KiwiLean.R418
```

## `KiwiLean/R418/DiagonalMarkerData.lean`

```lean
import KiwiLean.R418.SingletonCut
import Mathlib.Data.Fin.Tuple.Basic

/-! Common semantic interface between extraction from a genuinely
nontrivial pair of parameters and the corrected-BL diagonal argument.
Indices are integers; all entries/parameters are in the original group
domain, and all indiscernibility claims are finite group transports. -/
namespace KiwiLean.R418
variable {α : Type*}

structure DiagonalMarkerFamily [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α) where
  width : ℕ
  row : ℤ → Fin width → α
  tag : ℤ → α
  base : α
  test : (Fin width → α) → α → α → Prop
  invariant : ∀g : G, (∀x∈F,g.val x=x) → ∀r b c, test (g.val ∘ r) (g.val b) (g.val c) ↔ test r b c
  paired : TupleRowIndiscernible G (insert base F) (fun i => Fin.snoc (row i) (tag i))
  over_tag : ∀j, TupleRowIndiscernible G (insert (tag j) F) row
  diagonal : ∀i j, test (row i) (tag j) base ↔ i=j
  functional : ∀ (c : α) (j r s : ℤ), test (row r) (tag j) c → test (row s) (tag j) c → r=s

end KiwiLean.R418
```

## `KiwiLean/R418/FiniteInvariantFormulas.lean`

```lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension

/-! Lift stabilizer-invariant comparisons from the quotient to real
parameters. Oligomorphy of injective tuples alone implies finiteness of
all assignment orbits over a fixed parameter tuple, including overlap.
Every invariant relation is a finite disjunction of actual orbit atoms. -/
namespace KiwiLean.R418
open Finset FirstOrder.Language
variable {α : Type*} (G : Subgroup (_root_.Equiv.Perm α))

theorem finite_assignment_orbits [Infinite α] (τ : Type*) [Fintype τ]
    (oligo : Finite (TupleOrbits G α (Fintype.card τ))) : Finite (Quotient (actionTupleSetoid G τ)) := by
  classical
  let q := Fintype.card τ
  let O := TupleOrbits G α q
  let : Finite O := oligo
  let key (s : O × (τ → Fin q)) : Quotient (actionTupleSetoid G τ) := Quotient.mk _ ((s.1.out : Fin q → α) ∘ s.2)
  apply Finite.of_surjective key
  intro x
  induction x using Quotient.inductionOn with
  | _ v =>
    let S := univ.image v
    obtain ⟨U,hinc,hs⟩ := Infinite.exists_superset_card_eq S q ((card_image_le (s := univ) (f := v)).trans (by simp [q]))
    let e := U.equivFinOfCardEq hs
    let u : Fin q ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    let addr (j : τ) : Fin q := e ⟨v j,hinc (mem_image_of_mem v (mem_univ j))⟩
    have atAddr (j : τ) : u (addr j)=v j := congrArg Subtype.val (e.symm_apply_apply _)
    let o : O := Quotient.mk _ u
    have H : Quotient.mk (MulAction.orbitRel G (Fin q ↪ α)) o.out = Quotient.mk _ u := o.out_eq
    obtain ⟨g,hg⟩ := Quotient.exact H
    refine ⟨(o,addr),Eq.symm (Quotient.sound (show MatchOrbit G ∅ v ((o.out : Fin q → α) ∘ addr) from ?_))⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    intro j
    rw [← atAddr j]
    exact DFunLike.congr_fun hg _

variable {τ β : Type*} [Fintype β]

noncomputable def parameterEntries (b : β → α) : Finset α := by classical exact univ.image b

def namedTupleSetoid (b : β → α) (τ : Type*) : Setoid (τ → α) where
  r := MatchOrbit G (parameterEntries b)
  iseqv := ⟨fun x => MatchOrbit.refl G (parameterEntries b) x,fun h => h.symm,fun h k => h.trans k⟩

theorem match_after_naming (b : β → α) (v w : τ → α) :
    MatchOrbit G ∅ (Sum.elim b v) (Sum.elim b w) ↔ MatchOrbit G (parameterEntries b) v w := by
  classical
  constructor
  · rintro ⟨g,hg,_,hm⟩
    refine ⟨g,hg,?_,fun i => hm (Sum.inr i)⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show x∈univ.image b from hx)
    exact hm (Sum.inl j)
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|i)
    · exact fix _ (mem_image_of_mem b (mem_univ j))
    · exact move i

theorem finite_named_orbits [Infinite α] (b : β → α) (τ : Type*) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) : Finite (Quotient (namedTupleSetoid G b τ)) := by
  let : Finite (Quotient (actionTupleSetoid G (β ⊕ τ))) := finite_assignment_orbits G (β ⊕ τ) (oligo _)
  let join : Quotient (namedTupleSetoid G b τ) → Quotient (actionTupleSetoid G (β ⊕ τ)) :=
    Quotient.map (Sum.elim b) (fun v w h => (match_after_naming G b v w).mpr h)
  apply Finite.of_injective join
  intro x y he
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w => exact Quotient.sound ((match_after_naming G b v w).mp (Quotient.exact he))

/-- A single formula over *exactly the given parameter slots*, not a
possibly infinitary disjunction or parameters in an extension. -/
theorem formula_of_parameter_invariance [Infinite α] (b : β → α) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (R : (τ → α) → Prop)
    (inv : ∀ v w, MatchOrbit G (parameterEntries b) v w → (R v ↔ R w)) :
    ∃ φ : (actionLanguage G).Formula (β ⊕ τ), ∀ v, φ.Realize (Sum.elim b v) ↔ R v := by
  let O := Quotient (namedTupleSetoid G b τ)
  let : Finite O := finite_named_orbits G b τ oligo
  let P := {o : O // R o.out}
  let test (o : P) := orbitAtom G (Sum.elim b o.val.out)
  refine ⟨Formula.iSup test,?_⟩
  intro v
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨o,hs⟩
    have hm := (match_after_naming G b o.val.out v).mp ((realize_orbitAtom G _ _).mp hs)
    exact (inv _ _ hm).mp o.property
  · intro rv
    let o : O := Quotient.mk _ v
    have ok : MatchOrbit G (parameterEntries b) o.out v := Quotient.exact (show Quotient.mk (namedTupleSetoid G b τ) o.out = Quotient.mk _ v from o.out_eq)
    let p : P := ⟨o,(inv _ _ ok).mpr rv⟩
    exact ⟨p,(realize_orbitAtom G _ _).mpr ((match_after_naming G b _ _).mpr ok)⟩

#print axioms finite_named_orbits
#print axioms formula_of_parameter_invariance
end KiwiLean.R418
```

## `KiwiLean/R418/OrbitCompactness.lean`

```lean
import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.Order.KonigLemma

/-! Oligomorphic compactness *in the original permutation domain*, with
an explicitly named finite parameter tuple. Finitely realizable nested
conditions on finite tuples admit a single actual infinite realization.
No external model-existence, saturation, automorphisms of a monster, or
countability assumption on the original permutation domain is used. -/
namespace KiwiLean.R418
variable {α β : Type*} [Fintype β] {G : Subgroup (Equiv.Perm α)}

def takePrefix {i j : ℕ} (h : i ≤ j) (v : Fin j → α) (a : Fin i) : α := v (a.castLE h)

abbrev NamedStage (G : Subgroup (Equiv.Perm α)) (b : β → α) (n : ℕ) := Quotient (namedTupleSetoid G b (Fin n))

def projectNamed (b : β → α) {i j : ℕ} (h : i ≤ j) : NamedStage G b j → NamedStage G b i :=
  Quotient.map (takePrefix h) (by
    intro x y he
    obtain ⟨g,hg,hb,hm⟩ := he
    exact ⟨g,hg,hb,fun a => hm (a.castLE h)⟩)

private theorem projectNamed_refl (b : β → α) {i : ℕ} (x : NamedStage G b i) : projectNamed b (le_refl i) x=x := by
  induction x using Quotient.inductionOn with | _ v => rfl

private theorem projectNamed_trans (b : β → α) {i j k : ℕ} (ij : i≤j) (jk : j≤k) (x : NamedStage G b k) :
    projectNamed b ij (projectNamed b jk x)=projectNamed b (ij.trans jk) x := by
  induction x using Quotient.inductionOn with | _ v => rfl

/-- Prefix-local constraints may relate all slots and the fixed tuple b.
The finite existence hypothesis may be witnessed by a different tuple
for every n; neither actual infinite coherence nor globally compatible
representatives are supplied. -/
theorem oligomorphic_prefix_compactness [Infinite α] (G : Subgroup (Equiv.Perm α)) (b : β → α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (P : (n : ℕ) → (Fin n → α) → Prop)
    (invariant : ∀ n v w, MatchOrbit G (parameterEntries b) v w → (P n v ↔ P n w))
    (restrictStage : ∀ i j (h : i ≤ j) v, P j v → P i (takePrefix h v))
    (possible : ∀ n, ∃ v, P n v) : ∃ f : ℕ → α, ∀ n, P n (f ∘ Fin.val) := by
  classical
  let S (n : ℕ) := {o : NamedStage G b n // P n o.out}
  let foo (n : ℕ) : Finite (NamedStage G b n) := finite_named_orbits G b (Fin n) oligo
  let finiteS (n : ℕ) : Finite (S n) := by let : Finite (NamedStage G b n) := foo n; infer_instance
  let nonemptyS (n : ℕ) : Nonempty (S n) := by
    obtain ⟨v,hv⟩ := possible n
    let o : NamedStage G b n := Quotient.mk _ v
    exact ⟨⟨o,(invariant _ _ _ (Quotient.exact (show Quotient.mk (namedTupleSetoid G b (Fin n)) o.out=Quotient.mk _ v from o.out_eq))).mpr hv⟩⟩
  let : ∀ n, Nonempty (S n) := nonemptyS
  let : ∀ n, Finite (S n) := finiteS
  let π {i j : ℕ} (h : i≤j) (x : S j) : S i := by
    let o : NamedStage G b i := projectNamed b h x.val
    have H : Quotient.mk (namedTupleSetoid G b (Fin i)) (takePrefix h x.val.out)=o := congrArg (projectNamed b h) x.val.out_eq
    have eq : Quotient.mk (namedTupleSetoid G b (Fin i)) o.out=Quotient.mk _ (takePrefix h x.val.out) := o.out_eq.trans H.symm
    exact ⟨o,(invariant _ _ _ (Quotient.exact eq)).mpr (restrictStage i j h x.val.out x.property)⟩
  obtain ⟨f,consistent⟩ := exists_seq_forall_proj_of_forall_finite (α := S) (fun {_ _} h x => π h x)
    (fun {_} x => Subtype.ext (projectNamed_refl b x.val)) (fun {_ _ _} ij jk x => Subtype.ext (projectNamed_trans b ij jk x.val)) (fun _ _ => Set.toFinite _)
  let W (n : ℕ) := {v : Fin n→α // Quotient.mk (namedTupleSetoid G b (Fin n)) v=(f n).val}
  have next (n : ℕ) (x : W n) : ∃ y : W (n+1), takePrefix (Nat.le_succ n) y.val=x.val := by
    let o := (f (n+1)).val
    let h := Nat.le_succ n
    have H := congrArg Subtype.val (consistent h)
    have restrict : Quotient.mk (namedTupleSetoid G b (Fin n)) (takePrefix h o.out)=Quotient.mk _ x.val :=
      (congrArg (projectNamed b h) o.out_eq).trans (H.trans x.property.symm)
    obtain ⟨g,hg,hb,hm⟩ := Quotient.exact restrict
    let y : Fin (n+1)→α := g ∘ o.out
    have ey : Quotient.mk (namedTupleSetoid G b (Fin (n+1))) y=o :=
      (Quotient.sound (show MatchOrbit G (parameterEntries b) o.out y from ⟨g,hg,hb,fun _ => rfl⟩)).symm.trans o.out_eq
    exact ⟨⟨y,ey⟩,funext hm⟩
  let w : (n : ℕ) → W n := Nat.rec ⟨(f 0).val.out,(f 0).val.out_eq⟩ (fun n x => (next n x).choose)
  have step (n : ℕ) : takePrefix (Nat.le_succ n) (w (n+1)).val=(w n).val := (next n (w n)).choose_spec
  have all (j i : ℕ) (h : i≤j) : takePrefix h (w j).val=(w i).val := by
    induction j generalizing i with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ j ih =>
      by_cases last : i=j+1
      · subst i; rfl
      · have ij : i≤j := by omega
        exact (congrArg (takePrefix ij) (step j)).trans (ih i ij)
  let seq (i : ℕ) := (w (i+1)).val ⟨i,Nat.lt_succ_self _⟩
  refine ⟨seq,?_⟩
  intro n
  have he : seq ∘ Fin.val = (w n).val := by
    funext j
    exact (congrFun (all n (j.val+1) j.isLt) ⟨j.val,Nat.lt_succ_self _⟩).symm
  rw [he]
  have H := ((f n).val.out_eq.trans (w n).property.symm)
  exact (invariant _ _ _ (Quotient.exact H)).mp (f n).property

#print axioms oligomorphic_prefix_compactness
end KiwiLean.R418
```

## `KiwiLean/R418/DenseIndiscernibleCopy.lean`

```lean
import KiwiLean.R418.OrbitCompactness
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! Stretch an already indiscernible row of arbitrary infinite index
order to the dense rationals while preserving *each* original finite
increasing orbit over the same finite named points, inside the original
group domain. No saturation or external EM extraction is needed. -/
namespace KiwiLean.R418
open Finset
variable {α κ : Type*} [Infinite α] [LinearOrder κ] [Infinite κ]

private theorem orderList (κ : Type*) [LinearOrder κ] [Infinite κ] (n : ℕ) : Nonempty (Fin n ↪o κ) := by
  obtain ⟨S,_,hs⟩ := (Set.infinite_univ : (Set.univ : Set κ).Infinite).exists_subset_card_eq n
  exact ⟨S.orderEmbOfFin hs⟩

/-- The order type of the source may have gaps, no density or completeness
assumption is needed. In particular any endless `Set` of indices can be
substituted through the induced order on its subtype. -/
theorem dense_copy_of_orbit_indiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (src : κ → α)
    (ind : OrbitIndiscernibleOn G src Set.univ D) :
    ∃ J : ℚ → α, OrbitIndiscernibleOn G J Set.univ D ∧
      ∀ n (p : Fin n ↪o ℚ) (s : Fin n ↪o κ), MatchOrbit G D (J ∘ p) (src ∘ s) := by
  classical
  let enum := (nonempty_equiv_of_countable.some : ℕ ≃ ℚ)
  let b (i : D) : α := i.val
  have named : parameterEntries b=D := by
    ext x; constructor
    · intro hx; obtain ⟨i,_,rfl⟩ := mem_image.mp (show x∈univ.image b from hx); exact i.property
    · intro hx; exact mem_image_of_mem b (mem_univ (⟨x,hx⟩ : D))
  let P (n : ℕ) (v : Fin n→α) := ∀ k (p : Fin k→Fin n), StrictMono (fun j=>enum (p j).val) →
    ∀ s : Fin k ↪o κ, MatchOrbit G D (v ∘ p) (src ∘ s)
  have inv (n) (v w : Fin n→α) (h : MatchOrbit G (parameterEntries b) v w) : P n v ↔ P n w := by
    rw [named] at h
    have oneway (x y : Fin n→α) (hxy : MatchOrbit G D x y) (ok : P n x) : P n y := by
      intro k p hp s
      obtain ⟨g,hg,hfix,hmove⟩ := hxy
      have mv : MatchOrbit G D (x ∘ p) (y ∘ p) := ⟨g,hg,hfix,fun j=>hmove (p j)⟩
      exact mv.symm.trans (ok k p hp s)
    exact ⟨oneway v w h,oneway w v h.symm⟩
  have restrictStage (i j) (h : i≤j) (v : Fin j→α) (ok : P j v) : P i (takePrefix h v) :=
    fun k p hp s => ok k (fun a=>(p a).castLE h) hp s
  have possible (n : ℕ) : ∃ v, P n v := by
    let es : Fin n ↪ ℚ := ⟨fun i=>enum i.val,enum.injective.comp Fin.val_injective⟩
    let S := univ.map es
    have sN : S.card=n := by simp [S]
    let ix (i : Fin n) : S := ⟨es i,mem_map_of_mem es (mem_univ _)⟩
    let rank (i : Fin n) := (S.orderIsoOfFin sN).symm (ix i)
    let t := (orderList κ n).some
    let pos (i : Fin n) := t (rank i)
    have order (i j : Fin n) : pos i < pos j ↔ enum i.val < enum j.val :=
      t.lt_iff_lt.trans (S.orderIsoOfFin sN).symm.lt_iff_lt
    refine ⟨src ∘ pos,?_⟩
    intro k p hp s
    let emb : Fin k ↪o κ := OrderEmbedding.ofStrictMono (pos ∘ p) (fun _ _ h=>(order _ _).mpr (hp h))
    exact ind k emb s (fun _=>Set.mem_univ _) (fun _=>Set.mem_univ _)
  obtain ⟨f,ok⟩ := oligomorphic_prefix_compactness G b oligo P inv restrictStage possible
  let J := f ∘ enum.symm
  have lift (k : ℕ) (p : Fin k ↪o ℚ) (s : Fin k ↪o κ) : MatchOrbit G D (J ∘ p) (src ∘ s) := by
    let a (j : Fin k) := enum.symm (p j)
    let n := univ.sup a+1
    let r (j : Fin k) : Fin n := ⟨a j,Nat.lt_succ_of_le (Finset.le_sup (mem_univ j))⟩
    have he (j : Fin k) : enum (r j).val=p j := enum.apply_symm_apply _
    have inc : StrictMono (fun j=>enum (r j).val) := by simpa only [he] using p.strictMono
    exact (ok n) k r inc s
  exact ⟨J,fun k p q _ _ => (lift k p (orderList κ k).some).trans (lift k q (orderList κ k).some).symm,lift⟩

private def ascendingPair {u v : ℚ} (h : u<v) : Fin 2 ↪o ℚ := by
  let f (i : Fin 2) := if i=0 then u else v
  have inc : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [f] using h
  exact OrderEmbedding.ofStrictMono f inc

/-- For an injective original row the dense copy is likewise injective. -/
theorem dense_copy_of_injective_orbit_indiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (src : κ ↪ α)
    (ind : OrbitIndiscernibleOn G src Set.univ D) :
    ∃ J : ℚ ↪ α, OrbitIndiscernibleOn G J Set.univ D ∧
      ∀ n (p : Fin n ↪o ℚ) (s : Fin n ↪o κ), MatchOrbit G D (J ∘ p) (src ∘ s) := by
  obtain ⟨J,good,lift⟩ := dense_copy_of_orbit_indiscernible G D oligo src ind
  have sep {a b : ℚ} (h : a<b) : J a≠J b := by
    intro eq
    let p := ascendingPair h
    let s := (orderList κ 2).some
    obtain ⟨g,_,_,hm⟩ := lift 2 p s
    have v0 : g (J a)=src (s 0) := hm 0
    have v1 : g (J b)=src (s 1) := hm 1
    exact (by decide : (0 : Fin 2)≠1) (s.injective (src.injective (v0.symm.trans ((congrArg g eq).trans v1))))
  have inject : Function.Injective J := by
    intro i j h
    by_contra v
    rcases lt_or_gt_of_ne v with st|st
    · exact sep st h
    · exact sep st h.symm
  exact ⟨⟨J,inject⟩,good,lift⟩

#print axioms dense_copy_of_orbit_indiscernible
#print axioms dense_copy_of_injective_orbit_indiscernible
end KiwiLean.R418
```

## `KiwiLean/R418/NamedTupleDenseStretch.lean`

```lean
import KiwiLean.R418.SingletonCut
import KiwiLean.R418.DenseIndiscernibleCopy
/-! Stretch finite marked configurations to a genuinely dense row without
moving named constants or relying on a global automorphism of the index
order. Oligomorphy (not finite growth) on the point/tuple diagram sort is
proved by flattening orbits over the finite real named parameters. -/
namespace KiwiLean.R418
open Finset Filter
variable {α β κ : Type*} [LinearOrder κ]

theorem tuple_sort_oligomorphic [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n, Finite (TupleOrbits G α n)) (D : Finset α) (w n : ℕ) :
    Finite (TupleOrbits (pointTupleAction G D w) (PointTupleSort α w) n) := by
  classical
  let H := pointTupleAction G D w
  let X := TupleOrbits H (PointTupleSort α w) n
  let names (t : D) : α := t.val
  let flat (s : PointTupleSort α w) (j : Fin (w+1)) : α := Sum.elim (fun a _ => a)
    (fun t => Fin.cases (Classical.arbitrary α) t) s j
  let tag (s : PointTupleSort α w) := Sum.elim (fun _ => true) (fun _ => false) s
  let slot (s : Fin n ↪ PointTupleSort α w) (k : Fin n × Fin (w+1)) := flat (s k.1) k.2
  let N := namedTupleSetoid G names (Fin n × Fin (w+1))
  let : Finite (Quotient N) := finite_named_orbits G names _ oligo
  let key (o : X) : (Fin n → Bool) × Quotient N := (tag ∘ o.out,Quotient.mk _ (slot o.out))
  apply Finite.of_injective key
  intro u v eq
  have tags : tag ∘ u.out = tag ∘ v.out := congrArg Prod.fst eq
  obtain ⟨g,hg,fix,move⟩ := Quotient.exact (show Quotient.mk N (slot u.out)=Quotient.mk N (slot v.out) from congrArg Prod.snd eq)
  have fD : ∀x∈D,g x=x := fun x hx => fix x (mem_image_of_mem names (mem_univ (⟨x,hx⟩ : D)))
  let h : H := ⟨pointTuplePerm w g,⟨g,⟨hg,fD⟩,rfl⟩⟩
  have transport (i : Fin n) : h.val (u.out i)=v.out i := by
    have same := congrFun tags i
    change tag (u.out i)=tag (v.out i) at same
    have mv (k : Fin (w+1)) : g (flat (u.out i) k)=flat (v.out i) k := move (i,k)
    rcases hu : u.out i with a|t <;> rcases hv : v.out i with b|s <;> rw [hu,hv] at same mv
    · exact congrArg Sum.inl (mv 0)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (funext fun j => mv j.succ)
  have orbit : Quotient.mk (MulAction.orbitRel H (Fin n ↪ PointTupleSort α w)) v.out=Quotient.mk _ u.out :=
    Quotient.sound ⟨h,Function.Embedding.ext (fun i => transport i)⟩
  exact ((v.out_eq.symm.trans orbit).trans u.out_eq).symm

private theorem dense_chart [Infinite β] [Infinite κ] (H : Subgroup (Equiv.Perm β))
    (oligo : ∀n, Finite (TupleOrbits H β n)) (src : κ → β) (ind : OrbitIndiscernibleOn H src Set.univ ∅)
    (F : Finset κ) :
    ∃ (J : ℚ → β) (e : F ↪o ℚ), OrbitIndiscernibleOn H J Set.univ ∅ ∧ ∀t : F, J (e t)=src t.val := by
  classical
  obtain ⟨f,hf,copy⟩ := dense_copy_of_orbit_indiscernible H ∅ oligo src ind
  let e := (nonempty_orderEmbedding_of_finite_infinite F ℚ).some
  let o := F.orderIsoOfFin rfl
  obtain ⟨g,hg,_,hm⟩ := copy F.card (o.toOrderEmbedding.trans e) (F.orderEmbOfFin rfl)
  let J := g ∘ f
  refine ⟨J,e,?_,?_⟩
  · intro n p q hp hq
    obtain ⟨s,hs,_,sm⟩ := hf _ p q hp hq
    refine ⟨g*s*g⁻¹,H.mul_mem (H.mul_mem hg hs) (H.inv_mem hg),by simp,?_⟩
    intro k
    change g (s (g.symm (g (f (p k)))))=g (f (q k))
    rw [Equiv.symm_apply_apply]
    exact congrArg g (sm k)
  · intro t
    have h := hm (o.symm t)
    change g (f (e (o (o.symm t))))=src (o (o.symm t)).val at h
    change g (f (e t))=src t.val
    simpa only [o.apply_symm_apply] using h

/-- Transporting a finite witness to a dense chart requires alignment
only on the finitely many actual tuple positions. The singleton used
as a parameter is not moved. -/
private theorem bad_on_chart (H : Subgroup (Equiv.Perm β)) (src : κ → β) (y : β) {F : Finset κ}
    (J : ℚ → β) (e : F ↪o ℚ) (align : ∀s : F,J (e s)=src s.val)
    {n : ℕ} (p q : Fin n ↪o κ) (i : Fin n) (ha : ∀j,p j∈F) (hb : ∀j,q j∈F)
    (lt : p i<q i) (other : ∀j,j≠i→p j=q j) (broken : ¬ MatchOrbit H {y} (src ∘ p) (src ∘ q)) :
    BadSingletonInterval H J y (e ⟨p i,ha i⟩) (e ⟨q i,hb i⟩) := by
  let a : Fin n ↪o F := .ofStrictMono (fun j => ⟨p j,ha j⟩) (fun _ _ h => p.strictMono h)
  let b : Fin n ↪o F := .ofStrictMono (fun j => ⟨q j,hb j⟩) (fun _ _ h => q.strictMono h)
  refine ⟨e.strictMono lt,n,a.trans e,b.trans e,i,rfl,rfl,?_,?_⟩
  · intro j ne; exact congrArg e (Subtype.ext (other j ne))
  · have A : J ∘ (a.trans e)=src ∘ p := funext (fun j => align (a j))
    have B : J ∘ (b.trans e)=src ∘ q := funext (fun j => align (b j))
    rwa [A,B]

/-- The dense index hypothesis is not needed: stretch the *two finite
bad-interval witnesses*, not necessarily all original parameters or a
complete model, then use the real-singleton obstruction. -/
theorem finite_labelled_liminf_tuple_intervals_intersect_any_order [Infinite α] [Infinite κ]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (D : Finset α) {w : ℕ} (I : κ → Fin w → α) (ind : TupleRowIndiscernible G D I) (y : α)
    {a b c d : κ} (hA : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) a b)
    (hB : BadSingletonInterval (pointTupleAction G D w) (fun i => Sum.inr (I i)) (.inl y) c d) : ¬ b<c := by
  classical
  intro sep
  let H := pointTupleAction G D w
  let src (i : κ) : PointTupleSort α w := .inr (I i)
  have H0 := tuple_row_indiscernible_lift G D I ind
  obtain ⟨ab,n,p,q,i,rfl,rfl,pq,hpq⟩ := hA
  obtain ⟨cd,k,r,s,j,rfl,rfl,rs,hrs⟩ := hB
  let F := (indexBlock p ∪ indexBlock q) ∪ (indexBlock r ∪ indexBlock s)
  have pIn (u) : p u ∈ F := mem_union_left _ (mem_union_left _ (indexBlock_mem p u))
  have qIn (u) : q u ∈ F := mem_union_left _ (mem_union_right _ (indexBlock_mem q u))
  have rIn (u) : r u ∈ F := mem_union_right _ (mem_union_left _ (indexBlock_mem r u))
  have sIn (u) : s u ∈ F := mem_union_right _ (mem_union_right _ (indexBlock_mem s u))
  obtain ⟨J,e,ji,je⟩ := dense_chart H (tuple_sort_oligomorphic G oligo D w) src H0 F
  have A := bad_on_chart H src (.inl y) J e je p q i pIn qIn ab pq hpq
  have B := bad_on_chart H src (.inl y) J e je r s j rIn sIn cd rs hrs
  obtain ⟨W⟩ := disjoint_bad_intervals_realize_windows J (.inl y) A B (e.strictMono sep)
  apply growth
  apply rigid_squares_liminf_top G y oligo (D.card+(w+1)*W.fixed.card) ((w+1)*(W.L.width+W.R.width))
  intro m
  obtain ⟨T,ht⟩ := double_window_rigid_square H J (.inl y) ji W m
  obtain ⟨S,hs⟩ := point_tuple_descend_for_chart G D w y T
  refine ⟨S,hs.trans ?_⟩
  calc D.card+(w+1)*T.anchors.card ≤ D.card+(w+1)*(W.fixed.card + m*(W.L.width+W.R.width)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _
       _ = _ := by ring

#print axioms finite_labelled_liminf_tuple_intervals_intersect_any_order
end KiwiLean.R418

/-! Any actual arbitrarily long finite hereditary table of fixed width
has an integer-indexed order-indiscernible realization retaining every
one of its finite constraints. Fixed named real points are permitted.
This is a finite Ramsey + finite orbit König construction, not a monster
model or a primitive indiscernible-extraction axiom. -/
namespace KiwiLean.R418
open Finset
variable {α β : Type*}

private theorem finite_homogeneous_bank [Infinite β] (H : Subgroup (Equiv.Perm β))
    (oligo : ∀n, Finite (TupleOrbits H β n)) (m : ℕ) :
    ∃N, ∀v : Fin N → β, ∃r : Fin m ↪o Fin N, OrbitIndiscernibleOn H (v ∘ r) Set.univ ∅ := by
  classical
  let O (n : ℕ) := Quotient (actionTupleSetoid H (Fin n))
  let : ∀n, Fintype (O n) := fun n => by
    let : Finite (O n) := finite_assignment_orbits H (Fin n) (by simpa using oligo n)
    exact Fintype.ofFinite _
  let code (n : ℕ) (u : Fin n → β) := ((Fintype.equivFin (O n)) (Quotient.mk _ u)).val
  let cap := (range (m+1)).sup (fun n => Fintype.card (O n))
  obtain ⟨N,hn⟩ := KiwiLean.R052.uniform_ramsey ℕ cap m m
  refine ⟨N,fun v => ?_⟩
  let readAt (i : ℕ) : β := if hi : i<N then v ⟨i,hi⟩ else Classical.arbitrary β
  let col (n : ℕ) (s : Finset ℕ) : ℕ := if h : s.card=n then code n (readAt ∘ s.orderEmbOfFin h) else 0
  let color (s : Finset ℕ) := col s.card s
  obtain ⟨U,hu,hcard,mono⟩ := hn (range N) (by simp) color (by
    intro s _ small
    dsimp only [color,col]; rw [dite_eq_left rfl]
    exact (Fin.isLt _).le.trans (Finset.le_sup (f:=fun n => Fintype.card (O n)) (mem_range.mpr (by omega))))
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hcard
  let e := W.orderEmbOfFin hw
  have en (j) : e j<N := mem_range.mp (hu (hW (W.orderEmbOfFin_mem hw j)))
  let r : Fin m ↪o Fin N := .ofStrictMono (fun j => ⟨e j,en j⟩) (fun _ _ h => e.strictMono h)
  refine ⟨r,?_⟩
  intro n p q _ _
  have sub (f : Fin n ↪o Fin m) : indexBlock (f.trans e) ⊆ U :=
    (indexBlock_subset (fun j => W.orderEmbOfFin_mem hw (f j))).trans hW
  have cn (f : Fin n ↪o Fin m) : color (indexBlock (f.trans e))=code n ((v ∘ r) ∘ f) := by
    change col (indexBlock (f.trans e)).card (indexBlock (f.trans e))=_
    rw [indexBlock_card]
    dsimp only [col]
    rw [dite_eq_left (indexBlock_card _)]
    rw [←orderEmbOfFin_unique' (indexBlock_card (f.trans e)) (indexBlock_mem (f.trans e))]
    apply congrArg (code n)
    funext j
    exact dite_eq_left (en (f j))
  have small : n≤m := by
    have hh := Finset.card_le_card (show indexBlock p ⊆ (Finset.univ : Finset (Fin m)) from subset_univ _)
    simpa only [indexBlock_card,card_univ,Fintype.card_fin] using hh
  have h := mono _ (sub p) _ (sub q) (by simp) (by simpa using small)
  rw [cn,cn] at h
  exact Quotient.exact ((Fintype.equivFin (O n)).injective (Fin.ext h))

private theorem number_slots {τ : Type*} [Fintype τ] (f : τ → ℕ) :
    ∃ (n : ℕ) (r : τ→Fin n), ∀j,(r j).val=f j := by
  classical
  exact ⟨univ.sup f+1,fun j => ⟨f j,Nat.lt_succ_of_le (le_sup (mem_univ j))⟩,fun _ => rfl⟩

private theorem hereditary_point_em [Infinite β] (H : Subgroup (Equiv.Perm β))
    (oligo : ∀n, Finite (TupleOrbits H β n))
    (P : (n : ℕ) → (Fin n → β) → Prop)
    (inv : ∀n v w, MatchOrbit H ∅ v w → (P n v ↔ P n w))
    (pull : ∀n m (v : Fin n → β) (e : Fin m ↪o Fin n), P n v → P m (v ∘ e))
    (possible : ∀n, ∃v, P n v) :
    ∃J : ℤ → β, OrbitIndiscernibleOn H J Set.univ ∅ ∧ ∀n (e : Fin n ↪o ℤ), P n (J ∘ e) := by
  classical
  let enum := (nonempty_equiv_of_countable.some : ℕ ≃ ℤ)
  let Stage (n : ℕ) (v : Fin n → β) :=
    (∀k (p : Fin k→Fin n), StrictMono (fun j=>enum (p j).val) → P k (v∘p)) ∧
    ∀k (p q : Fin k→Fin n), StrictMono (fun j=>enum (p j).val) → StrictMono (fun j=>enum (q j).val) → MatchOrbit H ∅ (v∘p) (v∘q)
  let b : Empty → β := Empty.elim
  have empty : parameterEntries b=∅ := by classical simp [parameterEntries]
  have pre {n k : ℕ} {x y : Fin n→β} (h : MatchOrbit H ∅ x y) (p : Fin k→Fin n) :
      MatchOrbit H ∅ (x∘p) (y∘p) := by obtain ⟨g,hg,hf,hm⟩ := h; exact ⟨g,hg,hf,fun j => hm (p j)⟩
  have one (n) (v w : Fin n→β) (h : MatchOrbit H ∅ v w) (ok : Stage n v) : Stage n w :=
    ⟨fun k p hp => (inv _ _ _ (pre h p)).mp (ok.1 k p hp),
      fun k p q hp hq => (pre h p).symm.trans ((ok.2 k p q hp hq).trans (pre h q))⟩
  have equiv (n) (v w : Fin n→β) (h : MatchOrbit H (parameterEntries b) v w) : Stage n v ↔ Stage n w := by
    rw [empty] at h; exact ⟨one n v w h,one n w v h.symm⟩
  have sustains (i j) (h : i≤j) (v : Fin j→β) (ok : Stage j v) : Stage i (takePrefix h v) :=
    ⟨fun k p hp => ok.1 k (fun a => (p a).castLE h) hp,
      fun k p q hp hq => ok.2 k (fun a => (p a).castLE h) (fun a => (q a).castLE h) hp hq⟩
  have ex (n) : ∃v, Stage n v := by
    obtain ⟨N,hn⟩ := finite_homogeneous_bank H oligo n
    obtain ⟨x,hx⟩ := possible N
    obtain ⟨r,hr⟩ := hn x
    let emb : Fin n ↪ ℤ := ⟨fun i => enum i.val,enum.injective.comp Fin.val_injective⟩
    let S := univ.map emb
    have hS : S.card=n := by simp [S]
    let s (i : Fin n) : S := ⟨enum i.val,mem_map_of_mem emb (mem_univ i)⟩
    let rank (i : Fin n) := (S.orderIsoOfFin hS).symm (s i)
    have order (i j : Fin n) : rank i<rank j ↔ enum i.val<enum j.val := (S.orderIsoOfFin hS).symm.lt_iff_lt
    let lift {k : ℕ} (p : Fin k → Fin n) (inc : StrictMono (fun j=>enum (p j).val)) : Fin k ↪o Fin n :=
      .ofStrictMono (rank ∘ p) (fun i j h => (order _ _).mpr (inc h))
    refine ⟨(x ∘ r) ∘ rank,?_,?_⟩
    · intro k p inc; exact pull N k x ((lift p inc).trans r) hx
    · intro k p q hp hq; exact hr k (lift p hp) (lift q hq) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  obtain ⟨f,ok⟩ := oligomorphic_prefix_compactness H b oligo Stage equiv sustains ex
  let J := f ∘ enum.symm
  refine ⟨J,?_,?_⟩
  · intro k p q _ _
    obtain ⟨n,r,hr⟩ := number_slots (Sum.elim (enum.symm ∘ p) (enum.symm ∘ q) : Fin k ⊕ Fin k→ℕ)
    let rp (j : Fin k) := r (Sum.inl j)
    let rq (j : Fin k) := r (Sum.inr j)
    have ep (i : Fin k) : enum (rp i).val=p i := by rw [show (rp i).val=enum.symm (p i) from hr (Sum.inl i),enum.apply_symm_apply]
    have eq (i : Fin k) : enum (rq i).val=q i := by rw [show (rq i).val=enum.symm (q i) from hr (Sum.inr i),enum.apply_symm_apply]
    have hp : StrictMono (fun j => enum (rp j).val) := by simpa only [ep] using p.strictMono
    have hq : StrictMono (fun j => enum (rq j).val) := by simpa only [eq] using q.strictMono
    obtain ⟨g,hg,hf,mv⟩ := (ok n).2 k rp rq hp hq
    refine ⟨g,hg,hf,?_⟩; intro i
    change g (f (enum.symm (p i)))=f (enum.symm (q i))
    rw [←show (rp i).val=enum.symm (p i) from hr (Sum.inl i),←show (rq i).val=enum.symm (q i) from hr (Sum.inr i)]
    exact mv i
  · intro k p
    obtain ⟨n,r,hr⟩ := number_slots (enum.symm ∘ p)
    have ep (i : Fin k) : enum (r i).val=p i := by rw [show (r i).val=enum.symm (p i) from hr i,enum.apply_symm_apply]
    have inc : StrictMono (fun j => enum (r j).val) := by simpa only [ep] using p.strictMono
    have eq : (f ∘ Fin.val) ∘ r=J ∘ p := funext (fun i => congrArg f (hr i))
    exact eq ▸ (ok n).1 k r inc

/-- Finite hereditary EM on actual real tuples and finite named parameters;
all finite observations can be retained simultaneously in one real row. -/
theorem hereditary_tuple_row_em [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n, Finite (TupleOrbits G α n)) (D : Finset α) (w : ℕ)
    (P : (n : ℕ) → (Fin n → Fin w → α) → Prop)
    (inv : ∀n v v' (g : G), (∀x∈D,g.val x=x) → (∀i j,g.val (v i j)=v' i j) → (P n v ↔ P n v'))
    (pull : ∀n m (v : Fin n → Fin w → α) (e : Fin m ↪o Fin n), P n v → P m (v ∘ e))
    (possible : ∀n, ∃v, P n v) :
    ∃J : ℤ → Fin w → α, TupleRowIndiscernible G D J ∧ ∀n (e : Fin n ↪o ℤ), P n (J ∘ e) := by
  classical
  let H := pointTupleAction G D w
  let Q (n : ℕ) (x : Fin n→PointTupleSort α w) := ∃v, (∀i,x i=Sum.inr (v i)) ∧ P n v
  have forward (n) (x x' : Fin n→PointTupleSort α w) (h : MatchOrbit H ∅ x x') (hx : Q n x) : Q n x' := by
    obtain ⟨v,hv,ok⟩ := hx
    obtain ⟨f,hf,_,move⟩ := h
    obtain ⟨g,hg,eq⟩ := hf
    let v' (i : Fin n) := g ∘ v i
    refine ⟨v',?_,(inv n v v' ⟨g,hg.1⟩ hg.2 (fun _ _ => rfl)).mp ok⟩
    intro i
    rw [←move i,hv i,←eq]
    rfl
  have hq (n) (x x') (h : MatchOrbit H ∅ x x') := Iff.intro (forward n x x' h) (forward n x' x h.symm)
  obtain ⟨J,ji,ok⟩ := hereditary_point_em H (tuple_sort_oligomorphic G oligo D w) Q hq
    (by rintro n m x e ⟨v,hv,yes⟩; exact ⟨v ∘ e,fun i => hv (e i),pull n m v e yes⟩)
    (by intro n; obtain ⟨v,hv⟩ := possible n; exact ⟨fun i => .inr (v i),v,fun _ => rfl,hv⟩)
  have each (z : ℤ) : ∃t, J z=Sum.inr t := by
    let e : Fin 1 ↪o ℤ := .ofStrictMono (fun _ => z) (fun _ _ h => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) h).elim)
    obtain ⟨v,hv,_⟩ := ok 1 e
    exact ⟨v 0,hv 0⟩
  choose v hv using each
  refine ⟨v,?_,?_⟩
  · intro n p q
    obtain ⟨f,hf,_,move⟩ := ji n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    obtain ⟨g,hg,eq⟩ := hf
    refine ⟨⟨g,hg.1⟩,hg.2,?_⟩
    intro i j
    have H : f (J (p i))=J (q i) := move i
    rw [hv,hv,←eq] at H
    exact congrFun (Sum.inr_injective H) j
  · intro n e
    obtain ⟨u,hu,hp⟩ := ok n e
    have eq : u=v ∘ e := by
      funext i; exact Sum.inr_injective ((hu i).symm.trans (hv (e i)))
    exact eq ▸ hp

#print axioms hereditary_tuple_row_em
end KiwiLean.R418
```

## `KiwiLean/R418/DiagonalCrossedShifts.lean`

```lean
import KiwiLean.R418.DiagonalMarkerData
import KiwiLean.R418.NamedTupleDenseStretch

/-! Finite-buffer end of the endless-indiscernible-triviality argument.
One crossed-window obstruction on the *original* paired row gives the
stronger uniform-column assertion: if the shifted test is active at
`(m,0)`, then at row `m` it is active for every negative tag. By
functionality every other row is inactive for these tags. Consequently
all late columns of each finite shifted cell are empty, and its last
active column identifies the cell without a second Ramsey extraction.
No global shift in the original group is required. -/
namespace KiwiLean.R418
open Finset Filter
variable {α κ : Type*} [LinearOrder κ]

private def crossingPair {x y : κ} (xy : x<y) : Fin 2 ↪o κ := by
  let f (i : Fin 2) := if i=0 then x else y
  have inc : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [f] using xy
  exact .ofStrictMono f inc

private theorem tuple_pair_truth (G : Subgroup (Equiv.Perm α)) (F : Finset α) {w : ℕ}
    (I : κ → Fin w → α) (T : (Fin w → α) → (Fin w → α) → α → Prop)
    (inv : ∀g : G, (∀x∈F,g.val x=x) → ∀r s y,T (g.val ∘ r) (g.val ∘ s) (g.val y) ↔ T r s y)
    (p q : Fin 2 ↪o κ) (y : α)
    (hm : MatchOrbit (pointTupleAction G F w) {Sum.inl y}
      ((fun k => Sum.inr (I k)) ∘ p) ((fun k => Sum.inr (I k)) ∘ q)) :
    T (I (p 0)) (I (p 1)) y ↔ T (I (q 0)) (I (q 1)) y := by
  obtain ⟨_,⟨g,hg,rfl⟩,fix,mv⟩ := hm
  have fy : g y = y := Sum.inl.inj (fix _ (mem_singleton_self _))
  have rows (i : Fin 2) : g ∘ I (p i) = I (q i) := Sum.inr.inj (mv i)
  have hi := inv ⟨g,hg.1⟩ hg.2 (I (p 0)) (I (p 1)) y
  change T (g ∘ I (p 0)) (g ∘ I (p 1)) (g y) ↔ _ at hi
  rw [rows 0,rows 1,fy] at hi
  exact hi.symm

/-- Semantic two-coordinate crossing is already impossible on an actual
indiscernible tuple row, with the singleton marker and finite real names
charged in the original permutation group, not on a new tuple sort. -/
theorem finite_growth_forbids_crossed_test [Infinite α] [Infinite κ]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (F : Finset α) {w : ℕ} (I : κ → Fin w → α) (ind : TupleRowIndiscernible G F I)
    (T : (Fin w → α) → (Fin w → α) → α → Prop)
    (inv : ∀g : G, (∀x∈F,g.val x=x) → ∀r s y,T (g.val ∘ r) (g.val ∘ s) (g.val y) ↔ T r s y)
    (y : α) {a b c d : κ} (ab : a<b) (bc : b<c) (cd : c<d)
    (pos : T (I b) (I c) y) (left : ¬T (I a) (I c) y) (right : ¬T (I b) (I d) y) : False := by
  apply finite_labelled_liminf_tuple_intervals_intersect_any_order G oligo growth F I ind y (a:=a) (b:=b) (c:=c) (d:=d) _ _ bc
  · refine ⟨ab,2,crossingPair (ab.trans bc),crossingPair bc,0,rfl,rfl,?_,?_⟩
    · intro j ne
      have eq : j=1 := by omega
      subst j; rfl
    · intro hm
      exact left ((tuple_pair_truth G F I T inv _ _ y hm).mpr pos)
  · refine ⟨cd,2,crossingPair bc,crossingPair (bc.trans cd),1,rfl,rfl,?_,?_⟩
    · intro j ne
      have eq : j=0 := by omega
      subst j; rfl
    · intro hm
      exact right ((tuple_pair_truth G F I T inv _ _ y hm).mp pos)

variable [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}

private theorem negative_tags_uniform [Infinite α]
    (A : DiagonalMarkerFamily G F) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    {m j : ℤ} (hm : 0<m) (hj : j<0) (z : α) (hit : A.test (A.row m) (A.tag 0) z) :
    A.test (A.row m) (A.tag j) z := by
  by_contra absent
  let I (i : ℤ) : Fin (A.width+1) → α := Fin.snoc (A.row i) (A.tag i)
  let T (u v : Fin (A.width+1) → α) (y : α) := A.test (Fin.init v) (u (Fin.last A.width)) y
  have ind : TupleRowIndiscernible G F I := by
    intro n p q
    obtain ⟨g,hg,move⟩ := A.paired n p q
    exact ⟨g,fun x hx => hg x (mem_insert_of_mem hx),move⟩
  have inv (g : G) (hg : ∀x∈F,g.val x=x) (u v : Fin (A.width+1) → α) (y : α) :
      T (g.val ∘ u) (g.val ∘ v) (g.val y) ↔ T u v y := A.invariant g hg _ _ _
  have val (u v : ℤ) : T (I u) (I v) z ↔ A.test (A.row v) (A.tag u) z := by simp [T,I]
  apply finite_growth_forbids_crossed_test G oligo growth F I ind T inv z hj hm (show m<m+1 by omega) ((val _ _).mpr hit)
  · exact fun h => absent ((val _ _).mp h)
  · intro h
    have eq := A.functional z 0 m (m+1) hit ((val _ _).mp h)
    omega

private def loneIndex (t : ℤ) : Fin 1 ↪o ℤ := .ofStrictMono (fun _ => t) (by
  intro i j h
  have e := Subsingleton.elim i j
  exact (ne_of_lt h e).elim)

private theorem tag_mobile (A : DiagonalMarkerFamily G F) (t : ℤ) : ∃h : G, h.val (A.tag 0)=A.tag t := by
  obtain ⟨h,_,move⟩ := A.paired 1 (loneIndex 0) (loneIndex t)
  refine ⟨h,?_⟩
  have constant (z : ℤ) : (loneIndex z) (0 : Fin 1)=z := rfl
  have m := move (0 : Fin 1) (Fin.last A.width)
  simp only [Fin.snoc_last] at m
  rw [constant 0,constant t] at m
  exact m

/-- All the powers needed on a specified integer buffer are powers of
one *actual* move of the original group. -/
private theorem diagonal_buffer_shift (A : DiagonalMarkerFamily G F) (N : ℕ) :
    ∃g : G, (∀k : ℕ, ∀x∈insert (A.tag 0) F, (g^k).val x=x) ∧
      ∀(k : ℕ) (s : ℤ), -(N : ℤ) ≤ s → s+k ≤ N → (g^k).val ∘ A.row s = A.row (s+k) := by
  let p : Fin (2*N+1) ↪o ℤ := .ofStrictMono (fun t => (t.val : ℤ)-N) (by
    intro i j h; have hh : i.val<j.val := h; dsimp only; omega)
  let q : Fin (2*N+1) ↪o ℤ := .ofStrictMono (fun t => (t.val : ℤ)-N+1) (by
    intro i j h; have hh : i.val<j.val := h; dsimp only; omega)
  obtain ⟨g,hg,move⟩ := A.over_tag 0 _ p q
  have step (s : ℤ) (lo : -(N:ℤ)≤s) (hi : s≤N) : g.val ∘ A.row s = A.row (s+1) := by
    let t : Fin (2*N+1) := ⟨(s+N).toNat,by omega⟩
    have hp : p t=s := by change (((s+N).toNat:ℤ)-N)=s; omega
    have hq : q t=s+1 := by change (((s+N).toNat:ℤ)-N+1)=s+1; omega
    have h := funext (move t)
    change g.val ∘ A.row (p t) = A.row (q t) at h
    rwa [hp,hq] at h
  refine ⟨g,?_,?_⟩
  · intro k x hx
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; exact (congrArg g.val ih).trans (hg x hx)
  · intro k
    induction k with
    | zero => intro s _ _; simp
    | succ k ih =>
      intro s lo hi
      calc (g^(k+1)).val ∘ A.row s = g.val ∘ ((g^k).val ∘ A.row s) := by rw [pow_succ']; rfl
           _ = g.val ∘ A.row (s+k) := congrArg (g.val ∘ ·) (ih s lo (by omega))
           _ = A.row ((s+k)+1) := step (s+k) (by omega) (by omega)
           _ = _ := by congr 1; omega

private structure LateMarkerTable (A : DiagonalMarkerFamily G F) (m : ℕ) where
  left : Fin m → Fin A.width → α
  right : Fin m → α
  cell : Fin m × Fin m → α
  mobile : ∀u, ∃g : G,g.val (A.tag 0)=cell u
  active : ∀u r,A.test (left r) (cell u) (right u.1) ↔ r=u.2
  late : ∀u t r, u.1<t → ¬A.test (left r) (cell u) (right t)

private theorem late_marker_table [Infinite α]
    (A : DiagonalMarkerFamily G F) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) (m : ℕ) : Nonempty (LateMarkerTable A m) := by
  obtain ⟨g,fix,shift⟩ := diagonal_buffer_shift A (3*m+3)
  let x (r : Fin m) : ℤ := -(r.val : ℤ)-1
  let left (r : Fin m) := A.row (x r)
  let right (i : Fin m) := (g^i.val).val A.base
  let cell (u : Fin m × Fin m) := (g^u.1.val).val (A.tag (x u.2-u.1.val))
  have fg (k : ℕ) : ∀a∈F, (g^k).val a=a := fun a ha => fix k a (mem_insert_of_mem ha)
  have reindex (r i : Fin m) : (g^i.val).val ∘ A.row (x r-i.val) = left r := by
    have hi := i.isLt
    have hr := r.isLt
    have eq : (x r-i.val)+(i.val:ℤ)=x r := by omega
    exact (shift i.val _ (by dsimp [x]; omega) (by dsimp [x]; omega)).trans (congrArg A.row eq)
  refine ⟨⟨left,right,cell,?_,?_,?_⟩⟩
  · intro u
    obtain ⟨h,hm⟩ := tag_mobile A (x u.2-u.1.val)
    exact ⟨g^u.1.val*h,congrArg (g^u.1.val).val hm⟩
  · intro u r
    have h := (A.invariant (g^u.1.val) (fg _) (A.row (x r-u.1.val)) (A.tag (x u.2-u.1.val)) A.base).trans
      (A.diagonal (x r-u.1.val) (x u.2-u.1.val))
    rw [reindex] at h
    refine h.trans ⟨?_,fun e => e ▸ rfl⟩
    intro eq
    apply Fin.ext
    dsimp [x] at eq
    omega
  · intro u t r lt h
    let k := t.val-u.1.val
    have kpos : 0<(k:ℤ) := by dsimp [k]; change u.1.val<t.val at lt; omega
    have add : u.1.val+k=t.val := by dsimp [k]; change u.1.val<t.val at lt; omega
    let z := (g^k).val A.base
    have sk : (g^k).val ∘ A.row 0 = A.row (k:ℤ) := by
      have ht := t.isLt
      simpa only [zero_add] using shift k 0 (by omega) (by dsimp [k]; omega)
    have start := (A.invariant (g^k) (fg k) (A.row 0) (A.tag 0) A.base).mpr ((A.diagonal 0 0).mpr rfl)
    rw [sk,fix k (A.tag 0) (mem_insert_self ..)] at start
    have forced := negative_tags_uniform A oligo growth kpos (j:=x u.2-u.1.val) (by dsimp [x]; omega) z start
    have movedZ : (g^u.1.val).val z=right t := by
      change (g^u.1.val*g^k).val A.base=(g^t.val).val A.base
      rw [←pow_add,add]
    have bad : A.test (A.row (x r-u.1.val)) (A.tag (x u.2-u.1.val)) z := by
      apply (A.invariant (g^u.1.val) (fg _) _ _ _).mp
      rwa [reindex,movedZ]
    have eq := A.functional z (x u.2-u.1.val) (x r-u.1.val) k bad forced
    dsimp [x] at eq
    omega

private theorem late_marker_square (A : DiagonalMarkerFamily G F) (m : ℕ) (T : LateMarkerTable A m) :
    ∃S : RigidSquare G (A.tag 0) m, S.anchors.card≤F.card + m*(A.width+1) := by
  classical
  let coords : (Fin m × Fin A.width) ⊕ Fin m → α := Sum.elim (Function.uncurry T.left) T.right
  let D := F ∪ univ.image coords
  have cap : D.card ≤ F.card + m*(A.width+1) := (card_union_le ..).trans
    (Nat.add_le_add_left ((card_image_le (s:=univ) (f:=coords)).trans (by simp [Nat.mul_add])) _)
  refine ⟨⟨D,T.cell,T.mobile,?_⟩,cap⟩
  intro f hf u v mv
  have fixF : ∀a∈F,f.val a=a := fun a ha => hf a (mem_union_left _ ha)
  have fixL (r : Fin m) : f.val ∘ T.left r=T.left r := funext (fun z =>
    hf _ (mem_union_right _ (mem_image_of_mem coords (mem_univ (Sum.inl (r,z))))))
  have fixR (t : Fin m) : f.val (T.right t)=T.right t :=
    hf _ (mem_union_right _ (mem_image_of_mem coords (mem_univ (Sum.inr t))))
  have read (r t : Fin m) : A.test (T.left r) (T.cell u) (T.right t) ↔ A.test (T.left r) (T.cell v) (T.right t) := by
    have h := A.invariant f fixF (T.left r) (T.cell u) (T.right t)
    rw [fixL r,fixR t,mv] at h
    exact h.symm
  have hitU := (read u.2 u.1).mp ((T.active u u.2).mpr rfl)
  have hitV := (read v.2 v.1).mpr ((T.active v v.2).mpr rfl)
  have same : u.1=v.1 := le_antisymm (le_of_not_gt fun h => T.late v u.1 u.2 h hitU)
    (le_of_not_gt fun h => T.late u v.1 v.2 h hitV)
  rw [same] at hitU
  exact Prod.ext same ((T.active v u.2).mp hitU)

/-- A genuine diagonal marker family in the original action forces the
*full* labelled normalized lower exponential rate to infinity. -/
theorem diagonal_marker_liminf_top [Infinite α] (A : DiagonalMarkerFamily G F)
    (oligo : ∀n, Finite (TupleOrbits G α n)) : liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  by_contra growth
  apply growth
  apply rigid_squares_liminf_top G (A.tag 0) oligo F.card (A.width+1)
  intro m
  obtain ⟨T⟩ := late_marker_table A oligo growth m
  exact late_marker_square A m T

#print axioms finite_growth_forbids_crossed_test
#print axioms diagonal_marker_liminf_top
end KiwiLean.R418
```

## `KiwiLean/R418/SingletonSwitches.lean`

```lean
import KiwiLean.R418.SingletonCriteriaBase
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! A genuinely broken endless indiscernible row contains a finite-window
test that can be positioned at *any* slot of an arbitrarily long list.
The test records inequality of two instances of one fixed pointed-orbit
predicate. Before and after the original window a two-color finite Ramsey
application supplies windows on which that inequality fails. No density,
cut theorem, mutual-indiscernibility or model-completeness premise is used. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private def pointedTest (G : Subgroup (Equiv.Perm α)) {k : ℕ} (a : Fin k → α) (y : α)
    (b : Fin k → α) (z : α) : Prop :=
  MatchOrbit G ∅ (Sum.elim a (fun _ : Unit => y)) (Sum.elim b (fun _ : Unit => z))

private theorem pointedTest_self_iff {k : ℕ} (a b : Fin k → α) (y : α) :
    pointedTest G a y b y ↔ MatchOrbit G {y} a b := by
  constructor
  · rintro ⟨g,hg,_,move⟩
    exact ⟨g,hg,fun x hx => (Finset.mem_singleton.mp hx) ▸ move (Sum.inr ()),fun j => move (Sum.inl j)⟩
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|u)
    · exact move j
    · exact fix y (mem_singleton_self _)

private theorem pointedTest_transport {k : ℕ} (a b : Fin k → α) (y z : α) (g : G) :
    pointedTest G a y (g.val ∘ b) (g.val z) ↔ pointedTest G a y b z := by
  have move : MatchOrbit G ∅ (Sum.elim b (fun _ : Unit => z))
      (Sum.elim (g.val ∘ b) (fun _ : Unit => g.val z)) := by
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (j|u) <;> rfl
  exact ⟨fun h => h.trans move.symm,fun h => h.trans move⟩

/-- On an infinite set, one two-valued test on k-term increasing lists is
constant on the sublists of a finite ordered list of any prescribed shape. -/
private theorem homogeneous_for_test {k : ℕ} (B : (Fin k ↪o ι) → Prop)
    (S : Set ι) (hS : S.Infinite) (β : Type*) [Fintype β] [LinearOrder β] :
    ∃ e : β ↪o ι, (∀ a, e a ∈ S) ∧ ∀ p q : Fin k ↪o β, B (p.trans e) ↔ B (q.trans e) := by
  classical
  let c (U : Finset ι) : ℕ := if h : U.card = k then if B (U.orderEmbOfFin h) then 1 else 0 else 0
  have val (p : Fin k ↪o ι) : c (indexBlock p) = if B p then 1 else 0 := by
    simp only [c,dite_eq_left (indexBlock_card p)]
    rw [← orderEmbOfFin_unique' (indexBlock_card p) (indexBlock_mem p)]
  obtain ⟨N,hn⟩ := KiwiLean.R052.ramsey ι 1 k (Fintype.card β)
  obtain ⟨V,hV,hv⟩ := hS.exists_subset_card_eq N
  obtain ⟨U,hU,hu,color,hc⟩ := hn V hv.ge c (by intro X _ e; simp only [c,dite_eq_left e]; split <;> omega)
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hu
  let e := (Fintype.orderIsoFinOfCardEq β rfl).symm.toOrderEmbedding.trans (W.orderEmbOfFin hw)
  have he (a : β) : e a ∈ W := W.orderEmbOfFin_mem hw _
  refine ⟨e,fun a => hV (hU (hW (he a))),?_⟩
  intro p q
  have eq := (hc (indexBlock (p.trans e)) ((indexBlock_subset (fun j => he (p j))).trans hW)
    (indexBlock_card _)).trans (hc (indexBlock (q.trans e))
    ((indexBlock_subset (fun j => he (q j))).trans hW) (indexBlock_card _)).symm
  rw [val,val] at eq
  by_cases h : B (p.trans e) <;> by_cases h' : B (q.trans e) <;> simp_all

private def windowRow {m w : ℕ} (i : Fin m) : Fin w ↪o (Fin m ×ₗ Fin w) :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun j : Fin w => toLex (i,j)) from fun _ _ h =>
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩))

/-- A common test and a uniformly bounded actual anchor row. In the array
for position j exactly that row tests positive at the *same* singleton. -/
structure SingletonSwitches (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) where
  width : ℕ
  test : (Fin width → α) → α → Prop
  invariant : ∀ (g : G) a z, test (g.val ∘ a) (g.val z) ↔ test a z
  positions : ∀ m (j : Fin m), ∃ e : (Fin m ×ₗ Fin width) ↪o ι, ∀ i,
    test (fun t => I (e (toLex (i,t)))) y ↔ i = j

private theorem splice_strict {m w : ℕ} (j : Fin m) (l r : (Fin m ×ₗ Fin w) ↪o ι)
    (c : Fin w ↪o ι) (lo hi : ι) (hl : ∀ a, l a < lo) (hc : ∀ a, lo ≤ c a ∧ c a ≤ hi)
    (hr : ∀ a, hi < r a) (lh : lo ≤ hi) :
    StrictMono (fun a : Fin m ×ₗ Fin w => if (ofLex a).1 < j then l a else if (ofLex a).1 = j then c (ofLex a).2 else r a) := by
  intro a b hab
  have H := Prod.Lex.lt_iff.mp hab
  dsimp only
  split_ifs <;> first
    | exact l.strictMono hab
    | exact r.strictMono hab
    | exact (hl a).trans_le (hc _).1
    | exact ((hl a).trans_le lh).trans (hr b)
    | exact (hc _).2.trans_lt (hr b)
    | exact c.strictMono (H.resolve_left (by omega)).2
    | exfalso; rcases H with H|⟨H,_⟩ <;> omega

/-- The window-extraction theorem used by the direct finite-growth proof
of the singleton dp-minimality criterion. -/
theorem singleton_switches_of_break [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (I : ι → α) (y : α) (broken : ¬ OrbitIndiscernibleOn G I Set.univ {y}) :
    Nonempty (SingletonSwitches G I y) := by
  classical
  change ¬∀ n (p q : Fin n ↪o ι), (∀ j, p j ∈ (Set.univ : Set ι)) →
    (∀ j, q j ∈ (Set.univ : Set ι)) → MatchOrbit G {y} (I ∘ p) (I ∘ q) at broken
  push Not at broken
  obtain ⟨k,p,q,_,_,hpq⟩ := broken
  let z : ι := Classical.arbitrary ι
  let W := insert z (indexBlock p ∪ indexBlock q)
  have hn : W.Nonempty := ⟨z,mem_insert_self ..⟩
  let E := W.orderIsoOfFin rfl
  let center := W.orderEmbOfFin rfl
  let pW : Fin k ↪o W := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨p j,mem_insert_of_mem
    (mem_union_left _ (indexBlock_mem p j))⟩ : W)) from fun _ _ h => p.strictMono h)
  let qW : Fin k ↪o W := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨q j,mem_insert_of_mem
    (mem_union_right _ (indexBlock_mem q j))⟩ : W)) from fun _ _ h => q.strictMono h)
  let u := pW.trans E.symm.toOrderEmbedding
  let v := qW.trans E.symm.toOrderEmbedding
  have cu (j : Fin k) : center (u j) = p j := congrArg Subtype.val (E.apply_symm_apply (pW j))
  have cv (j : Fin k) : center (v j) = q j := congrArg Subtype.val (E.apply_symm_apply (qW j))
  let ref := I ∘ p
  let test (a : Fin W.card → α) (d : α) := ¬ (pointedTest G ref y (a ∘ u) d ↔ pointedTest G ref y (a ∘ v) d)
  have active : test (I ∘ center) y := by
    have hu : (I ∘ center) ∘ u = ref := funext (fun j => congrArg I (cu j))
    have hv : (I ∘ center) ∘ v = I ∘ q := funext (fun j => congrArg I (cv j))
    change ¬ (pointedTest G ref y ((I ∘ center) ∘ u) y ↔ pointedTest G ref y ((I ∘ center) ∘ v) y)
    rw [hu,hv,pointedTest_self_iff,pointedTest_self_iff]
    exact fun h => hpq (h.mp (MatchOrbit.refl ..))
  refine ⟨⟨W.card,test,?_,?_⟩⟩
  · intro g a d
    change (¬ (pointedTest G ref y (g.val ∘ (a ∘ u)) (g.val d) ↔ pointedTest G ref y (g.val ∘ (a ∘ v)) (g.val d))) ↔ _
    rw [pointedTest_transport,pointedTest_transport]
  · intro m j
    let B (a : Fin k ↪o ι) := pointedTest G ref y (I ∘ a) y
    let lo := W.min' hn
    let hi := W.max' hn
    have bounds (a : Fin W.card) : lo ≤ center a ∧ center a ≤ hi :=
      ⟨W.min'_le _ (W.orderEmbOfFin_mem rfl a),W.le_max' _ (W.orderEmbOfFin_mem rfl a)⟩
    have lh : lo ≤ hi := W.min'_le _ (W.max'_mem hn)
    obtain ⟨l,hl,lconst⟩ := homogeneous_for_test B (Set.Iio lo) (Set.Iio_infinite _) (Fin m ×ₗ Fin W.card)
    obtain ⟨r,hr,rconst⟩ := homogeneous_for_test B (Set.Ioi hi) (Set.Ioi_infinite _) (Fin m ×ₗ Fin W.card)
    let e := OrderEmbedding.ofStrictMono _ (splice_strict j l r center lo hi hl bounds hr lh)
    refine ⟨e,?_⟩
    intro i
    rcases lt_trichotomy i j with h|rfl|h
    · have eq : (fun t => I (e (toLex (i,t)))) = fun t => I (l (toLex (i,t))) := by
        funext t; change I (if i < j then _ else _) = _; rw [ite_eq_left h]
      rw [eq]
      exact ⟨fun bad => (bad (lconst (u.trans (windowRow i)) (v.trans (windowRow i)))).elim,fun hit => (h.ne hit).elim⟩
    · have eq : (fun t => I (e (toLex (i,t)))) = I ∘ center := by
        funext t; change I (if i < i then _ else if i=i then _ else _) = _; rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl]; rfl
      rw [eq]
      exact iff_of_true active rfl
    · have eq : (fun t => I (e (toLex (i,t)))) = fun t => I (r (toLex (i,t))) := by
        funext t; change I (if i < j then _ else if i=j then _ else _) = _; rw [ite_eq_right h.not_gt,ite_eq_right h.ne']
      rw [eq]
      exact ⟨fun bad => (bad (rconst (u.trans (windowRow i)) (v.trans (windowRow i)))).elim,fun hit => (h.ne' hit).elim⟩

#print axioms singleton_switches_of_break
end KiwiLean.R418
```

## `KiwiLean/R418/MarkerFamilyExtraction.lean`

```lean
import KiwiLean.R418.DiagonalMarkerData
import KiwiLean.R418.SingletonSwitches
import KiwiLean.R418.NamedTupleDenseStretch

/-! A true finite real word change on each of two separated blocks is
incompatible with the labelled growth bound. No density or tuple-sort
growth bound is required of the original order. -/
namespace KiwiLean.R418
open Finset Filter
variable {α β ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- Two ordered pairs of separated blocks on a row cannot both be broken
by the same additional real parameter over a fixed finite base. -/
theorem named_separated_word_obstruction [Infinite α] [Infinite ι] [DecidableEq α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (D : Finset α) (I : ι → α) (ind : OrbitIndiscernibleOn G I Set.univ D) (y : α)
    {k l : ℕ} (a b : Fin k ↪o ι) (c d : Fin l ↪o ι)
    (ab : ∀i,a i<b i) (cd : ∀j,c j<d j) (sep : ∀i j,b i<c j)
    (h : ¬MatchOrbit G (insert y D) (I ∘ a) (I ∘ b)) :
    MatchOrbit G (insert y D) (I ∘ c) (I ∘ d) := by
  classical
  let J (i : ι) (_ : Fin 1) := I i
  let H := pointTupleAction G D 1
  let K (i : ι) : PointTupleSort α 1 := .inr (J i)
  have hand {n : ℕ} (p q : Fin n ↪o ι)
      (hm : MatchOrbit H {Sum.inl y} (K ∘ p) (K ∘ q)) : MatchOrbit G (insert y D) (I ∘ p) (I ∘ q) := by
    obtain ⟨f,hf,fix,move⟩ := hm
    obtain ⟨g,hg,rfl⟩ := hf
    have fy : g y=y := Sum.inl_injective (fix (.inl y) (mem_singleton_self _))
    exact ⟨g,hg.1,fun x hx => (mem_insert.mp hx).elim (fun h => h ▸ fy) (hg.2 x),
      fun i => congrFun (Sum.inr_injective (move i)) (0 : Fin 1)⟩
  have ji : TupleRowIndiscernible G D J := by
    intro n p q
    obtain ⟨g,hg,fix,move⟩ := ind n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
    exact ⟨⟨g,hg⟩,fix,fun i _ => move i⟩
  obtain ⟨C,e,cover⟩ := one_exception_cut_of_intersecting_intervals (G:=H) K (.inl y)
    (fun _ _ _ _ hx hz => finite_labelled_liminf_tuple_intervals_intersect_any_order G oligo growth D J ji y hx hz)
  have leftSize {n : ℕ} (p : Fin n ↪o ι) (hp : ∀j,p j∈C.L) : leftCount C.L p=n := by
    have hsub : ∀x∈indexBlock p,x∈C.L := fun _ hx => indexBlock_subset hp hx
    rw [leftCount,filter_true_of_mem hsub,indexBlock_card]
  have rightSize {n : ℕ} (p : Fin n ↪o ι) (hp : ∀j,p j∈C.R) : leftCount C.L p=0 := by
    have hsub : ∀x∈indexBlock p,x∉C.L := fun _ hx hL => Set.disjoint_left.mp C.separated hL (indexBlock_subset hp hx)
    rw [leftCount,filter_false_of_mem hsub]; rfl
  by_cases left : ∀i,b i∈C.L
  · have also (i) := C.lower (ab i).le (left i)
    exact (h (hand a b (C.same _ _ _ (fun j => Or.inl (also j)) (fun j => Or.inl (left j))
      ((leftSize a also).trans (leftSize b left).symm)))).elim
  · push Not at left
    obtain ⟨i,hi⟩ := left
    have after (u : ι) (hu : b i<u) : u∈C.R := by
      by_cases named : some (b i)=e
      · have out : some u≠e := by rw [←named]; exact fun h => hu.ne' (Option.some_inj.mp h)
        exact (cover u out).resolve_left (fun h => hi (C.lower hu.le h))
      · exact C.upper hu.le ((cover (b i) named).resolve_left hi)
    have hc (j) := after (c j) (sep i j)
    have hd (j) := after (d j) ((sep i j).trans (cd j))
    exact hand c d (C.same _ _ _ (fun j => Or.inr (hc j)) (fun j => Or.inr (hd j))
      ((rightSize c hc).trans (rightSize d hd).symm))

#print axioms named_separated_word_obstruction
end KiwiLean.R418

/-! Locating finitely many real markers in an endless row that is separately
indiscernible over b and c, but not over both. The defining test is saturated
over the named base F, so its c parameter may move later. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι : Type*} [LinearOrder ι]
private abbrev Stab (G : Subgroup (Equiv.Perm α)) (F : Finset α) := namedStabilizer G F

def TableTest (G : Subgroup (Equiv.Perm α)) (F : Finset α) (w : ℕ) :=
  {P : (Fin w → α) → α → α → Prop // ∀g : G, (∀x∈F,g.val x=x) → ∀r b c,
    P (g.val ∘ r) (g.val b) (g.val c) ↔ P r b c}

def MarkerTable [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α)
    {w : ℕ} (T : TableTest G F w) {κ : Type*} [LinearOrder κ]
    (row : κ → Fin w → α) (tag : κ → α) : Prop :=
  (∀j, TupleRowIndiscernible G (insert (tag j) F) row) ∧
  (∀i j, T.val (row i) (tag j) c ↔ i=j) ∧
  ∀d j r s, T.val (row r) (tag j) d → T.val (row s) (tag j) d → r=s

private def saturated (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α) {w : ℕ}
    (P : (Fin w → α) → α → Prop) (r : Fin w → α) (x y : α) : Prop :=
  ∃f : Stab G F, f.val y=c ∧ P (f.val ∘ r) (f.val x)

private theorem saturated_inv (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α) {w : ℕ}
    (P : (Fin w → α) → α → Prop) (g : G) (fix : ∀x∈F,g.val x=x) (r : Fin w → α) (x y : α) :
    saturated G F c P (g.val ∘ r) (g.val x) (g.val y) ↔ saturated G F c P r x y := by
  let h : Stab G F := ⟨g.val,g.property,fix⟩
  constructor
  · rintro ⟨f,fc,ok⟩; exact ⟨f*h,fc,ok⟩
  · rintro ⟨f,fc,ok⟩
    refine ⟨f*h⁻¹,?_,?_⟩
    · change f.val (g.val.symm (g.val y))=c; simpa only [Equiv.symm_apply_apply] using fc
    · change P (fun i => f.val (g.val.symm (g.val (r i)))) (f.val (g.val.symm (g.val x)))
      simpa only [Equiv.symm_apply_apply,Function.comp_def] using ok

private theorem saturated_base [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α) (b c : α)
    (I : ι → α) (A : SingletonSwitches (Stab G (insert c F)) I b) (r : Fin A.width → α) (x : α) :
    saturated G F c A.test r x c ↔ A.test r x := by
  constructor
  · rintro ⟨f,fc,ok⟩
    let h : Stab G (insert c F) := ⟨f.val,f.property.1,fun a ha =>
      (mem_insert.mp ha).elim (fun eq => eq ▸ fc) (f.property.2 a)⟩
    exact (A.invariant h r x).mp ok
  · intro ok; exact ⟨1,rfl,ok⟩

private noncomputable def pairs (n k : ℕ) : (Fin n ×ₗ Fin k) ≃o Fin (n*k) :=
  (Fintype.orderIsoFinOfCardEq (Fin n ×ₗ Fin k) (by simp)).symm

private noncomputable def between {w : ℕ} (r : Fin (2*w)→α) (s : Fin 2) (t : Fin w) : α :=
  r (pairs 2 w (toLex (s,t)))

private def switchTest (G : Subgroup (Equiv.Perm α)) (F : Finset α) (c : α) {w : ℕ}
    (P : (Fin w → α) → α → Prop) : TableTest G F (2*w) :=
  ⟨fun r b y => ¬(saturated G F c P (between r 0) b y ↔ saturated G F c P (between r 1) b y),
   fun g fix r b y => by
     change (¬(saturated G F c P (g.val ∘ between r 0) (g.val b) (g.val y) ↔
       saturated G F c P (g.val ∘ between r 1) (g.val b) (g.val y))) ↔ _
     rw [saturated_inv G F c P g fix,saturated_inv G F c P g fix]⟩

private theorem transport_named_insert [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}
    {b : α} {I : ι → α} (g : G) (base : ∀x∈F,g.val x=x) (hi : OrbitIndiscernibleOn G I Set.univ (insert b F)) :
    OrbitIndiscernibleOn G (g.val ∘ I) Set.univ (insert (g.val b) F) := by
  intro n p q hp hq
  obtain ⟨f,hf,fix,move⟩ := hi n p q hp hq
  refine ⟨g.val*f*g.val⁻¹,G.mul_mem (G.mul_mem g.property hf) (G.inv_mem g.property),?_,?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · change g.val (f (g.val.symm (g.val b)))=g.val b
      rw [Equiv.symm_apply_apply,fix b (mem_insert_self ..)]
    · have h := base x hx
      have ih : g.val.symm x=x := (g.val.symm_apply_eq).mpr h.symm
      change g.val (f (g.val.symm x))=x
      rw [ih,fix x (mem_insert_of_mem hx),h]
  · intro i
    change g.val (f (g.val.symm (g.val (I (p i)))))=g.val (I (q i))
    rw [Equiv.symm_apply_apply]; exact congrArg g.val (move i)

private noncomputable def layout {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) :
    (Fin n ×ₗ Fin (2*w)) ↪o ι :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun u : Fin n ×ₗ Fin (2*w) =>
    let t := ofLex ((pairs 2 w).symm (ofLex u).2)
    E (toLex (pairs n 2 (toLex ((ofLex u).1,t.1)),t.2))) by
    intro a b hab
    apply E.strictMono
    rcases Prod.Lex.lt_iff.mp hab with h|⟨eq,h⟩
    · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((pairs n 2).strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))))
    · rcases Prod.Lex.lt_iff.mp ((pairs 2 w).symm.strictMono h) with hs|⟨he,hr⟩
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((pairs n 2).strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨eq,hs⟩))))
      · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨congrArg (pairs n 2) (congrArg toLex (Prod.ext eq he)),hr⟩))

private noncomputable def slab {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) (i : Fin n) (s : Fin 2) : Fin w ↪o ι :=
  OrderEmbedding.ofStrictMono _ (show StrictMono (fun t => E (toLex (pairs n 2 (toLex (i,s)),t))) from
    fun _ _ h => E.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,h⟩)))

private theorem parts_layout {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) (i : Fin n) (s : Fin 2) (t : Fin w) :
    layout E (toLex (i,pairs 2 w (toLex (s,t))))=slab E i s t := by
  change E (toLex (pairs n 2 (toLex (i,(ofLex ((pairs 2 w).symm ((pairs 2 w) _))).1)),
    (ofLex ((pairs 2 w).symm ((pairs 2 w) _))).2))=_
  rw [OrderIso.symm_apply_apply]; rfl

private theorem slab_lt {n w : ℕ} (E : (Fin (n*2) ×ₗ Fin w) ↪o ι) (i j : Fin n) (s t : Fin 2)
    (h : i<j ∨ i=j ∧ s<t) (x y : Fin w) : slab E i s x<slab E j t y :=
  E.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl ((pairs n 2).strictMono (Prod.Lex.toLex_lt_toLex.mpr h))))

private theorem block_row_indisc {G : Subgroup (Equiv.Perm α)} {F : Finset α} (I : ι → α)
    (ind : OrbitIndiscernibleOn G I Set.univ F) {n w : ℕ} (E : (Fin n ×ₗ Fin w) ↪o ι) :
    TupleRowIndiscernible G F (fun i t => I (E (toLex (i,t)))) := by
  intro k p q
  let lift (u : Fin k ↪o Fin n) : (Fin k ×ₗ Fin w) ↪o ι := .ofStrictMono _
    (show StrictMono (fun a : Fin k ×ₗ Fin w => E (toLex (u (ofLex a).1,(ofLex a).2))) from
      fun _ _ h => E.strictMono (Prod.Lex.toLex_lt_toLex.mpr ((Prod.Lex.lt_iff.mp h).imp
        (fun h => u.strictMono h) (fun h => ⟨congrArg u h.1,h.2⟩))))
  obtain ⟨g,hg,fix,move⟩ := indisc_finite_order_transport ind (lift p) (lift q) (lift p).injective
    (fun _ _ h => (lift q).strictMono ((lift p).lt_iff_lt.mp h))
  exact ⟨⟨g,hg⟩,fix,fun i t => move (toLex (i,t))⟩

/-- A single ternary F-invariant test admits finite tables of unbounded
length, including uniqueness for arbitrary new singleton parameters.
All vertices and shifts are realized in the given permutation action. -/
theorem finite_markers_of_nontrivial_pair [DecidableEq α] [Infinite α]
    [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (F : Finset α) (b c : α) (I : ι → α)
    (ib : OrbitIndiscernibleOn G I Set.univ (insert b F))
    (ic : OrbitIndiscernibleOn G I Set.univ (insert c F))
    (bad : ¬OrbitIndiscernibleOn G I Set.univ (insert b (insert c F))) :
    ∃ (w : ℕ) (T : TableTest G F w), ∀n, ∃ (row : Fin n → Fin w → α) (tag : Fin n → α), MarkerTable G F c T row tag := by
  classical
  let H := Stab G (insert c F)
  have no : ¬OrbitIndiscernibleOn H I Set.univ {b} := by
    intro hi; apply bad; intro n p q hp hq
    obtain ⟨g,hg,fix,move⟩ := hi n p q hp hq
    exact ⟨g,hg.1,fun x hx => (mem_insert.mp hx).elim (fun h => h ▸ fix b (mem_singleton_self _)) (hg.2 x),move⟩
  obtain ⟨A⟩ := singleton_switches_of_break I b no
  let w := A.width
  let T := switchTest G F c A.test
  refine ⟨2*w,T,?_⟩
  intro n
  let E := (nonempty_orderEmbedding_of_finite_infinite (Fin (n*2) ×ₗ Fin w) ι).some
  let special (j : Fin n) := pairs n 2 (toLex (j,0))
  choose src mark using (fun j : Fin n => A.positions (n*2) (special j))
  have trans (j : Fin n) := indisc_finite_order_transport ic (src j) E (src j).injective
    (fun _ _ h => E.strictMono ((src j).lt_iff_lt.mp h))
  choose g hg fix mv using trans
  let tag (j : Fin n) := g j b
  let row (i : Fin n) (u : Fin (2*w)) := I (layout E (toLex (i,u)))
  have read (j i : Fin n) (s : Fin 2) : between (row i) s=(g j ∘ I) ∘ slab (src j) i s := by
    funext t
    change I (layout E (toLex (i,pairs 2 w (toLex (s,t))))) = g j (I (slab (src j) i s t))
    rw [parts_layout]; exact (mv j (toLex (pairs n 2 (toLex (i,s)),t))).symm
  have namedG (j : Fin n) : g j∈H := ⟨hg j,fix j⟩
  have diagRead (j i : Fin n) (s : Fin 2) :
      saturated G F c A.test (between (row i) s) (tag j) c ↔ pairs n 2 (toLex (i,s))=special j := by
    rw [saturated_base G F b c I A,read j i s]
    exact (A.invariant ⟨g j,namedG j⟩ _ b).trans (mark j _)
  have locality (j : Fin n) : OrbitIndiscernibleOn G (g j ∘ I) Set.univ (insert (tag j) F) :=
    transport_named_insert ⟨g j,hg j⟩ (fun x hx => fix j x (mem_insert_of_mem hx)) ib
  have assemble (j i : Fin n) (u : Fin (2*w)) :
      row i u = (g j ∘ I) (layout (src j) (toLex (i,u))) := by
    let v := (pairs 2 w).symm u
    have hu : pairs 2 w v=u := (pairs 2 w).apply_symm_apply _
    change I (layout E (toLex (i,u)))=(g j ∘ I) (layout (src j) (toLex (i,u)))
    rw [←hu]
    change I (layout E (toLex (i,pairs 2 w (toLex ((ofLex v).1,(ofLex v).2))))) = (g j ∘ I) (layout (src j) (toLex (i,pairs 2 w (toLex ((ofLex v).1,(ofLex v).2)))))
    rw [parts_layout,parts_layout]
    exact (mv j (toLex (pairs n 2 (toLex (i,(ofLex v).1)),(ofLex v).2))).symm
  refine ⟨row,tag,?_,?_,?_⟩
  · intro j
    have eq : row = fun i u => (g j ∘ I) (layout (src j) (toLex (i,u))) := funext (fun i => funext (assemble j i))
    rw [eq]; exact block_row_indisc _ (locality j) _
  · intro i j
    change (¬(saturated G F c A.test (between (row i) 0) (tag j) c ↔ saturated G F c A.test (between (row i) 1) (tag j) c)) ↔ i=j
    rw [diagRead,diagRead]
    have zero : pairs n 2 (toLex (i,0))=special j ↔ i=j := by
      exact ⟨fun eq => congrArg (fun z => (ofLex z).1) ((pairs n 2).injective eq),fun eq => eq ▸ rfl⟩
    have one : pairs n 2 (toLex (i,1))≠special j := fun eq =>
      (by decide : (1 : Fin 2)≠0) (congrArg (fun z => (ofLex z).2) ((pairs n 2).injective eq))
    tauto
  · intro y j r s hr hs
    have forbid (r s : Fin n) (lt : r<s) (ar : T.val (row r) (tag j) y) (as' : T.val (row s) (tag j) y) : False := by
      have breakAt (i : Fin n) (active : T.val (row i) (tag j) y) :
          ¬MatchOrbit G (insert y (insert (tag j) F))
            ((g j ∘ I) ∘ slab (src j) i 0) ((g j ∘ I) ∘ slab (src j) i 1) := by
        rintro ⟨h,hh,fh,mh⟩
        apply active
        have eq : h ∘ between (row i) 0 = between (row i) 1 := by rw [read j i 0,read j i 1]; exact funext mh
        have move := saturated_inv G F c A.test ⟨h,hh⟩ (fun x hx => fh x (mem_insert_of_mem (mem_insert_of_mem hx))) (between (row i) 0) (tag j) y
        change saturated G F c A.test (h ∘ between (row i) 0) (h (tag j)) (h y) ↔ _ at move
        rw [eq,fh (tag j) (mem_insert_of_mem (mem_insert_self ..)),fh y (mem_insert_self ..)] at move
        exact move.symm
      exact breakAt s as' (named_separated_word_obstruction G oligo growth _ _ (locality j) y _ _ _ _
        (fun t => slab_lt _ _ _ 0 1 (Or.inr ⟨rfl,by decide⟩) t t)
        (fun t => slab_lt _ _ _ 0 1 (Or.inr ⟨rfl,by decide⟩) t t)
        (fun t u => slab_lt _ _ _ 1 0 (Or.inl lt) t u) (breakAt r ar))
    exact le_antisymm (le_of_not_gt (fun lt => forbid s r lt hs hr)) (le_of_not_gt (fun lt => forbid r s lt hr hs))

#print axioms finite_markers_of_nontrivial_pair
end KiwiLean.R418

/-! Corrected endless triviality: the extraction half. A genuine failure
of finite named indiscernibility produces the diagonal-marker family in
the original permutation action, without any saturation hypothesis. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι : Type*} [LinearOrder ι]
private theorem table_conjugate [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α)
    (c : α) {w : ℕ} (T : TableTest G F w) {κ : Type*} [LinearOrder κ]
    (r r' : κ→Fin w→α) (t t' : κ→α) (g : G) (fix : ∀x∈insert c F,g.val x=x)
    (rows : ∀i j,g.val (r i j)=r' i j) (tags : ∀i,g.val (t i)=t' i)
    (ok : MarkerTable G F c T r t) : MarkerTable G F c T r' t' := by
  have fixF (x) (hx : x∈F) := fix x (mem_insert_of_mem hx)
  have read (i j : κ) (z : α) : T.val (r' i) (t' j) (g.val z) ↔ T.val (r i) (t j) z := by
    have e : g.val∘r i=r' i := funext (rows i)
    rw [←e,←tags]; exact T.property g fixF _ _ _
  refine ⟨?_,?_,?_⟩
  · intro j n p q
    obtain ⟨f,ff,mv⟩ := ok.1 j n p q
    refine ⟨g*f*g⁻¹,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · change g.val (f.val (g.val.symm (t' j)))=t' j
        rw [←tags,Equiv.symm_apply_apply,ff (t j) (mem_insert_self ..)]
      · have fst := fixF x hx
        have ih : g.val.symm x=x := (g.val.symm_apply_eq).mpr fst.symm
        change g.val (f.val (g.val.symm x))=x
        rw [ih,ff x (mem_insert_of_mem hx),fst]
    · intro i u
      change g.val (f.val (g.val.symm (r' (p i) u)))=r' (q i) u
      rw [←rows,Equiv.symm_apply_apply,mv i u,rows]
  · intro i j
    have hc := read i j c
    rw [fix c (mem_insert_self ..)] at hc
    exact hc.trans (ok.2.1 i j)
  · intro z j i k ai ak
    have fi := read i j (g.val.symm z); have fk := read k j (g.val.symm z)
    rw [Equiv.apply_symm_apply] at fi fk
    exact ok.2.2 _ j i k (fi.mp ai) (fk.mp ak)

private theorem table_pull [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}
    {c : α} {w : ℕ} {T : TableTest G F w} {κ δ : Type*} [LinearOrder κ] [LinearOrder δ]
    (r : κ→Fin w→α) (t : κ→α) (f : δ ↪o κ) (ok : MarkerTable G F c T r t) :
    MarkerTable G F c T (r∘f) (t∘f) :=
  ⟨fun j n p q => ok.1 (f j) n (p.trans f) (q.trans f),
   fun i j => (ok.2.1 (f i) (f j)).trans f.injective.eq_iff,
   fun z j i k ai ak => f.injective (ok.2.2 z (f j) (f i) (f k) ai ak)⟩

private noncomputable def rankAt {κ : Type*} [LinearOrder κ] (S : Finset κ) (x : κ) (h : x∈S) :
    Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x,h⟩

private theorem read_rankAt {κ : Type*} [LinearOrder κ] (S : Finset κ) (x : κ) (h : x∈S) :
    S.orderEmbOfFin rfl (rankAt S x h)=x :=
  congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x,h⟩)

private theorem realize_table [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}
    {c : α} {w : ℕ} {T : TableTest G F w} (r : ℤ→Fin w→α) (t : ℤ→α)
    (all : ∀(S : Finset ℤ),MarkerTable G F c T (r ∘ S.orderEmbOfFin rfl) (t ∘ S.orderEmbOfFin rfl)) :
    MarkerTable G F c T r t := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro j n p q
    let S := insert j (indexBlock p ∪ indexBlock q)
    have hp (i) : p i∈S := mem_insert_of_mem (mem_union_left _ (indexBlock_mem p i))
    have hq (i) : q i∈S := mem_insert_of_mem (mem_union_right _ (indexBlock_mem q i))
    let l : Fin n ↪o Fin S.card := .ofStrictMono (fun i => rankAt S (p i) (hp i))
      (fun i j h => (S.orderIsoOfFin rfl).symm.strictMono (show (⟨p i,hp i⟩ : S)<⟨p j,hp j⟩ from p.strictMono h))
    let u : Fin n ↪o Fin S.card := .ofStrictMono (fun i => rankAt S (q i) (hq i))
      (fun i j h => (S.orderIsoOfFin rfl).symm.strictMono (show (⟨q i,hq i⟩ : S)<⟨q j,hq j⟩ from q.strictMono h))
    have ok := (all S).1 (rankAt S j (mem_insert_self ..)) n l u
    have lo (i : Fin n) : S.orderEmbOfFin rfl (l i)=p i := read_rankAt .. 
    have up (i : Fin n) : S.orderEmbOfFin rfl (u i)=q i := read_rankAt ..
    simpa only [Function.comp_apply,read_rankAt,lo,up] using ok
  · intro i j
    let S : Finset ℤ := {i,j}
    have hi : i∈S := by simp [S]
    have hj : j∈S := by simp [S]
    have reflRank : rankAt S i hi=rankAt S j hj ↔ i=j := by
      exact ⟨fun h => (read_rankAt S i hi).symm.trans ((congrArg (S.orderEmbOfFin rfl) h).trans (read_rankAt S j hj)),
        fun h => by subst j; rfl⟩
    simpa only [Function.comp_apply,read_rankAt,reflRank] using (all S).2.1 (rankAt S i hi) (rankAt S j hj)
  · intro z j i k hi hk
    let S : Finset ℤ := {j,i,k}
    have pj : j∈S := by simp [S]
    have pi : i∈S := by simp [S]
    have pk : k∈S := by simp [S]
    have h := (all S).2.2 z (rankAt S j pj) (rankAt S i pi) (rankAt S k pk)
    simp only [Function.comp_apply,read_rankAt] at h
    exact (read_rankAt S i pi).symm.trans ((congrArg (S.orderEmbOfFin rfl) (h hi hk)).trans (read_rankAt S k pk))

/-- The diagonal-marker family with a genuinely integer-indiscernible joint
row, using finite hereditary orbit EM only on its finite real entries. -/
theorem marker_family_of_tables [DecidableEq α] [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n)) (F : Finset α) (c : α)
    {w : ℕ} (T : TableTest G F w)
    (ex : ∀n,∃ (r : Fin n→Fin w→α) (t : Fin n→α), MarkerTable G F c T r t) :
    Nonempty (DiagonalMarkerFamily G F) := by
  classical
  let row {κ : Type} (v : κ→Fin (w+1)→α) (i : κ) : Fin w→α := Fin.init (v i)
  let tag {κ : Type} (v : κ→Fin (w+1)→α) (i : κ) := v i (Fin.last w)
  let P (n : ℕ) (v : Fin n→Fin (w+1)→α) := MarkerTable G F c T (row v) (tag v)
  have inv (n) (v v' : Fin n→Fin (w+1)→α) (g : G) (fix : ∀x∈insert c F,g.val x=x)
      (move : ∀i j,g.val (v i j)=v' i j) : P n v ↔ P n v' := by
    constructor
    · exact table_conjugate G F c T _ _ _ _ g fix (fun i j => move i j.castSucc) (fun i => move i (Fin.last w))
    · have fi : ∀x∈insert c F,g.val.symm x=x := fun x hx => (g.val.symm_apply_eq).mpr (fix x hx).symm
      have mi (i j) : g.val.symm (v' i j)=v i j := (g.val.symm_apply_eq).mpr (move i j).symm
      exact table_conjugate G F c T _ _ _ _ g⁻¹ fi (fun i j => mi i j.castSucc) (fun i => mi i (Fin.last w))
  obtain ⟨v,ind,all⟩ := hereditary_tuple_row_em G oligo (insert c F) (w+1) P inv
    (fun _ _ x e h => table_pull (row x) (tag x) e h) (by
      intro n; obtain ⟨r,t,h⟩ := ex n
      refine ⟨fun i => Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i),?_⟩
      change MarkerTable G F c T (fun i => Fin.init (Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i))) (fun i => Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i) (Fin.last w))
      simpa only [Fin.init_snoc,Fin.snoc_last] using h)
  let r (i : ℤ) := Fin.init (v i)
  let t (i : ℤ) := v i (Fin.last w)
  have tab : MarkerTable G F c T r t := realize_table r t (fun S => all S.card (S.orderEmbOfFin rfl))
  have ep : (fun i => Fin.snoc (α:=fun _ : Fin (w+1) => α) (r i) (t i))=v := funext (fun i => Fin.snoc_init_self (v i))
  exact ⟨⟨w,r,t,c,T.val,T.property,ep.symm ▸ ind,tab.1,tab.2.1,tab.2.2⟩⟩

private theorem subtype_row {G : Subgroup (Equiv.Perm α)} {I : ι→α} {S : Set ι} {D : Finset α} :
    OrbitIndiscernibleOn G (I ∘ (Subtype.val : S→ι)) Set.univ D ↔ OrbitIndiscernibleOn G I S D := by
  constructor
  · intro h n p q hp hq
    let a : Fin n ↪o S := .ofStrictMono _ (show StrictMono (fun i => (⟨p i,hp i⟩ : S)) from fun _ _ H => p.strictMono H)
    let b : Fin n ↪o S := .ofStrictMono _ (show StrictMono (fun i => (⟨q i,hq i⟩ : S)) from fun _ _ H => q.strictMono H)
    exact h n a b (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  · intro h n p q _ _
    let v := OrderEmbedding.subtype (· ∈ S)
    exact h n (p.trans v) (q.trans v) (fun i => (p i).property) (fun i => (q i).property)

/-- The finite parameter set is reduced by strong induction on its cardinal.
No nontriviality for empty or singleton parameter sets is smuggled in. -/
theorem nontrivial_endless_gives_diagonal [DecidableEq α] [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι→α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) (bad : ¬EndlessTrivial G I) :
    ∃F : Finset α, Nonempty (DiagonalMarkerFamily G F) := by
  classical
  by_contra no
  apply bad
  intro S hs D hD
  let : Nonempty S := hs.1.to_subtype
  let : NoMinOrder S := ⟨fun t => by obtain ⟨j,hj,hjt⟩ := (hs.2 _ t.property).1; exact ⟨⟨j,hj⟩,hjt⟩⟩
  let : NoMaxOrder S := ⟨fun t => by obtain ⟨j,hj,htj⟩ := (hs.2 _ t.property).2; exact ⟨⟨j,hj⟩,htj⟩⟩
  let J := I ∘ (Subtype.val : S→ι)
  have empty : OrbitIndiscernibleOn G J Set.univ ∅ :=
    subtype_row.mpr (fun n p q _ _ => ind n p q (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _))
  apply subtype_row.mp
  suffices all : ∀N (E : Finset α), E.card=N → E⊆D → OrbitIndiscernibleOn G J Set.univ E by exact all _ D rfl (Subset.rfl)
  intro N; induction N using Nat.strong_induction_on with
  | h N ih =>
    intro E hn hE
    by_cases small : E.card≤1
    · rcases E.eq_empty_or_nonempty with rfl|⟨b,hb⟩
      · exact empty
      · have eq : E={b} := Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr hb) (by simpa using small) |>.symm
        rw [eq]; exact subtype_row.mpr (hD b (hE hb))
    · obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp (by omega : 1<E.card)
      let F := (E.erase b).erase c
      have fb : insert b F=E.erase c := by
        dsimp only [F]; rw [Finset.erase_right_comm,insert_erase (mem_erase.mpr ⟨bc,hb⟩)]
      have fc : insert c F=E.erase b := insert_erase (mem_erase.mpr ⟨bc.symm,hc⟩)
      have fbc : insert b (insert c F)=E := by rw [fc,insert_erase hb]
      have ib : OrbitIndiscernibleOn G J Set.univ (insert b F) := by
        rw [fb]; exact ih _ (by have := card_erase_lt_of_mem hc; omega) _ rfl ((erase_subset ..).trans hE)
      have ic : OrbitIndiscernibleOn G J Set.univ (insert c F) := by
        rw [fc]; exact ih _ (by have := card_erase_lt_of_mem hb; omega) _ rfl ((erase_subset ..).trans hE)
      by_contra broken
      obtain ⟨w,T,ex⟩ := finite_markers_of_nontrivial_pair G oligo growth F b c J ib ic (fbc.symm ▸ broken)
      exact no ⟨F,marker_family_of_tables G oligo F c T ex⟩

#print axioms marker_family_of_tables
#print axioms nontrivial_endless_gives_diagonal
end KiwiLean.R418
```

## `KiwiLean/R418/SingletonDichotomy.lean`

```lean
import KiwiLean.R418.SingletonSwitches
import KiwiLean.R418.TupleCodingGrowth

/-! Directly from finite normalized labelled liminf, deduce the actual
singleton no-double-break criterion for every pair of endless mutually
indiscernible subsequences. No Braunfeld--Laskowski theorem, dp-minimality
predicate, or ambient saturated-model structure is assumed. The crucial
fact is that two independently movable windows generate a quadratic
number of singleton cells separated by a linear number of real anchors. -/
namespace KiwiLean.R418
open Finset Filter
variable {α ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {G : Subgroup (Equiv.Perm α)}

private theorem indisc_subtype {I : ι → α} {S : Set ι} {D : Finset α} :
    OrbitIndiscernibleOn G (I ∘ (Subtype.val : S → ι)) Set.univ D ↔ OrbitIndiscernibleOn G I S D := by
  constructor
  · intro h n p q hp hq
    let a : Fin n ↪o S := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨p j,hp j⟩ : S)) from fun _ _ H => p.strictMono H)
    let b : Fin n ↪o S := OrderEmbedding.ofStrictMono _ (show StrictMono (fun j => (⟨q j,hq j⟩ : S)) from fun _ _ H => q.strictMono H)
    exact h n a b (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  · intro h n p q _ _
    let v := OrderEmbedding.subtype (· ∈ S)
    exact h n (p.trans v) (q.trans v) (fun j => (p j).property) (fun j => (q j).property)

private theorem arbitrary_finite_row {I : ι → α} {D : Finset α}
    (h : OrbitIndiscernibleOn G I Set.univ D) {τ : Type*} [Fintype τ] [LinearOrder τ]
    (p q : τ ↪o ι) : MatchOrbit G D (I ∘ p) (I ∘ q) := by
  let e := Fintype.orderIsoFinOfCardEq τ rfl
  obtain ⟨g,hg,fix,move⟩ := h _ (e.toOrderEmbedding.trans p) (e.toOrderEmbedding.trans q)
    (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨g,hg,fix,fun j => ?_⟩
  have H := move (e.symm j)
  change g (I (p (e (e.symm j))))=I (q (e (e.symm j))) at H
  change g (I (p j))=I (q j)
  simpa only [e.apply_symm_apply] using H

private theorem move_both (I : ι → α) (J : κ → α)
    (mi : IndiscOverSet G I Set.univ (Set.range J)) (mj : IndiscOverSet G J Set.univ (Set.range I))
    {τ σ : Type*} [Fintype τ] [Fintype σ] [LinearOrder τ] [LinearOrder σ]
    (p p' : τ ↪o ι) (q q' : σ ↪o κ) :
    ∃ g : G, (∀ i, g.val (I (p i)) = I (p' i)) ∧ ∀ j, g.val (J (q j)) = J (q' j) := by
  classical
  let D := univ.image (J ∘ q)
  let E := univ.image (I ∘ p')
  obtain ⟨a,ha,af,am⟩ := arbitrary_finite_row (mi D (by
    rintro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact ⟨_,rfl⟩)) p p'
  obtain ⟨b,hb,bf,bm⟩ := arbitrary_finite_row (mj E (by
    rintro x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact ⟨_,rfl⟩)) q q'
  refine ⟨⟨b*a,G.mul_mem hb ha⟩,?_,?_⟩
  · intro i
    change b (a (I (p i))) = I (p' i)
    rw [show a (I (p i))=I (p' i) from am i]
    exact bf _ (mem_image_of_mem (I ∘ p') (mem_univ i))
  · intro i
    change b (a (J (q i))) = J (q' i)
    rw [show a (J (q i))=J (q i) from af _ (mem_image_of_mem (J ∘ q) (mem_univ i))]
    exact bm i

/-- All growth bounds here are on actual injective tuple orbits. Both
anchor arrays may have repeated entries, overlap each other and contain
the singletons they distinguish. -/
private theorem two_switches_grid_count [Infinite ι] [Infinite κ]
    (I : ι → α) (J : κ → α) (y : α) (A : SingletonSwitches G I y) (B : SingletonSwitches G J y)
    (mi : IndiscOverSet G I Set.univ (Set.range J)) (mj : IndiscOverSet G J Set.univ (Set.range I))
    (m n : ℕ) [Finite (TupleOrbits G α n)] (room : m*(A.width+B.width) ≤ n) :
    ∃ d ≤ m*(A.width+B.width), (m^2-n)^(n-d) ≤ Nat.card (TupleOrbits G α n) := by
  classical
  let L := (nonempty_orderEmbedding_of_finite_infinite (Fin m ×ₗ Fin A.width) ι).some
  let R := (nonempty_orderEmbedding_of_finite_infinite (Fin m ×ₗ Fin B.width) κ).some
  choose P hP using A.positions m
  choose Q hQ using B.positions m
  choose g hL hR using fun (i j : Fin m) => move_both I J mi mj (P i) L (Q j) R
  let cell (z : Fin m × Fin m) := (g z.1 z.2).val y
  let left (i : Fin m) (t : Fin A.width) := I (L (toLex (i,t)))
  let right (j : Fin m) (t : Fin B.width) := J (R (toLex (j,t)))
  have readL (s : Fin m) (z : Fin m × Fin m) : A.test (left s) (cell z) ↔ s=z.1 := by
    let src t := I (P z.1 (toLex (s,t)))
    have e : (g z.1 z.2).val ∘ src = left s := funext (fun t => hL z.1 z.2 (toLex (s,t)))
    exact e ▸ ((A.invariant (g z.1 z.2) src y).trans (hP z.1 s))
  have readR (s : Fin m) (z : Fin m × Fin m) : B.test (right s) (cell z) ↔ s=z.2 := by
    let src t := J (Q z.2 (toLex (s,t)))
    have e : (g z.1 z.2).val ∘ src = right s := funext (fun t => hR z.1 z.2 (toLex (s,t)))
    exact e ▸ ((B.invariant (g z.1 z.2) src y).trans (hQ z.2 s))
  have ci : Function.Injective cell := by
    intro u v e
    apply Prod.ext
    · exact (readL u.1 v).mp (e ▸ (readL u.1 u).mpr rfl)
    · exact (readR u.2 v).mp (e ▸ (readR u.2 u).mpr rfl)
  let anchors : (Fin m × Fin A.width) ⊕ (Fin m × Fin B.width) → α :=
    Sum.elim (Function.uncurry left) (Function.uncurry right)
  let D := univ.image anchors
  let C := univ.image cell
  have cap : D.card ≤ m*(A.width+B.width) :=
    (card_image_le (s := univ) (f := anchors)).trans (by simp [Nat.mul_add])
  have cc : C.card = m^2 := by
    simp only [C,card_image_of_injective _ ci,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two]
  refine ⟨D.card,cap,?_⟩
  rw [← cc]
  apply anchored_cell_orbit_count G D C (cap.trans room)
  intro f fix a ha b hb ab
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  have lu : f.val ∘ left u.1 = left u.1 := funext (fun t => fix _ (mem_image_of_mem anchors (mem_univ (Sum.inl (u.1,t)))))
  have ru : f.val ∘ right u.2 = right u.2 := funext (fun t => fix _ (mem_image_of_mem anchors (mem_univ (Sum.inr (u.2,t)))))
  have hl := (A.invariant f (left u.1) (cell u)).mpr ((readL u.1 u).mpr rfl)
  have hr := (B.invariant f (right u.2) (cell u)).mpr ((readR u.2 u).mpr rfl)
  rw [lu,ab] at hl
  rw [ru,ab] at hr
  exact congrArg cell (Prod.ext ((readL _ v).mp hl) ((readR _ v).mp hr))

private theorem endless_min {S : Set ι} (h : Endless S) : NoMinOrder S :=
  ⟨fun i => by obtain ⟨j,hj,hji⟩ := (h.2 _ i.property).1; exact ⟨⟨j,hj⟩,hji⟩⟩

private theorem endless_max {S : Set ι} (h : Endless S) : NoMaxOrder S :=
  ⟨fun i => by obtain ⟨j,hj,hij⟩ := (h.2 _ i.property).2; exact ⟨⟨j,hj⟩,hij⟩⟩

/-- The actual singleton dp-minimality input for the persistent-patch
contact argument follows directly from finite labelled liminf. In
particular this is not conditional on monadic NIP or a coding criterion. -/
theorem finite_labelled_liminf_no_double_break (G : Subgroup (Equiv.Perm α))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι → α) (J : κ → α) : NoDoubleBreak G I J := by
  intro T S hT hS mi mj y
  by_contra! h
  let : Nonempty T := hT.1.to_subtype
  let : Nonempty S := hS.1.to_subtype
  let := endless_min hT
  let := endless_max hT
  let := endless_min hS
  let := endless_max hS
  let i := I ∘ (Subtype.val : T → ι)
  let j := J ∘ (Subtype.val : S → κ)
  have mi' : IndiscOverSet G i Set.univ (Set.range j) := by
    intro D hd
    apply indisc_subtype.mpr
    apply mi D
    intro x hx; obtain ⟨s,rfl⟩ := hd hx; exact ⟨s.val,s.property,rfl⟩
  have mj' : IndiscOverSet G j Set.univ (Set.range i) := by
    intro D hd
    apply indisc_subtype.mpr
    apply mj D
    intro x hx; obtain ⟨s,rfl⟩ := hd hx; exact ⟨s.val,s.property,rfl⟩
  obtain ⟨A⟩ := singleton_switches_of_break i y (fun hm => h.1 (indisc_subtype.mp hm))
  obtain ⟨B⟩ := singleton_switches_of_break j y (fun hm => h.2 (indisc_subtype.mp hm))
  apply growth
  apply anchored_grids_liminf_top G 0 (A.width+B.width)
  intro m n room
  let : Finite (TupleOrbits G α n) := oligo n
  simpa only [Nat.zero_add] using two_switches_grid_count i j y A B mi' mj' m n (by simpa only [Nat.zero_add] using room)

#print axioms finite_labelled_liminf_no_double_break
end KiwiLean.R418
```

## `KiwiLean/R418/EndlessTriviality.lean`

```lean
import KiwiLean.R418.DiagonalCrossedShifts
import KiwiLean.R418.MarkerFamilyExtraction
import KiwiLean.R418.SingletonDichotomy

/-! All three singleton consequences needed by the Cameron orbit-growth
argument, derived in the original group from finite labelled liminf,
without an extra model-theoretic criterion as a hypothesis. -/
namespace KiwiLean.R418
open Filter
variable {α ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

theorem finite_labelled_liminf_endless_trivial [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι→α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) : EndlessTrivial G I := by
  classical
  by_contra no
  obtain ⟨F,⟨A⟩⟩ := nontrivial_endless_gives_diagonal G oligo growth I ind no
  exact growth (diagonal_marker_liminf_top A oligo)

/-- The three criteria are deliberately stated as literal finite orbit
transports, including arbitrary endless subsequences in the second and
third clauses. This alone is not the global Cameron root-limit theorem. -/
theorem finite_labelled_liminf_singleton_criteria [Infinite α]
    [NoMinOrder ι] [NoMaxOrder ι] [DenselyOrdered ι]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (I : ι→α) (ind : OrbitIndiscernibleOn G I Set.univ ∅) (J : κ→α) :
    OneCutProfiles G I ∧ EndlessTrivial G I ∧ NoDoubleBreak G I J :=
  ⟨finite_labelled_liminf_one_cut G oligo growth I ind,finite_labelled_liminf_endless_trivial G oligo growth I ind,
    finite_labelled_liminf_no_double_break G oligo growth I J⟩

#print axioms finite_labelled_liminf_endless_trivial
#print axioms finite_labelled_liminf_singleton_criteria
end KiwiLean.R418
```

### `R418-SingletonDichotomy-singleton.log`

```text
START=2026-12-23T01:34:02Z
714ba0bb56129d1843b1088e35828620e475fe3175912e5f130faba8272505d4  KiwiLean/R418/SingletonDichotomy.lean
'KiwiLean.R418.finite_labelled_liminf_no_double_break' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T01:34:41Z
714ba0bb56129d1843b1088e35828620e475fe3175912e5f130faba8272505d4  KiwiLean/R418/SingletonDichotomy.lean
9ee7da1f89d8386805634083a4112c5b5d6fd736cb8ec4866b6abf0eddb8fb52  .lake/build/lib/lean/KiwiLean/R418/SingletonDichotomy.olean
```

### `R418-SingletonCut-singleton.log`

```text
START=2026-12-23T01:42:54Z
b350b18f0794eed7bdf799a03c9dba579a924c50413131cd8ce3ac585ced6f5a  KiwiLean/R418/SingletonCut.lean
'KiwiLean.R418.double_window_rigid_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.double_window_system_liminf_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.disjoint_bad_intervals_realize_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.finite_labelled_liminf_one_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.finite_labelled_liminf_tuple_intervals_intersect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
END=2026-12-23T01:43:01Z
b350b18f0794eed7bdf799a03c9dba579a924c50413131cd8ce3ac585ced6f5a  KiwiLean/R418/SingletonCut.lean
891433d7ee1d11796c73fb6c159223691a3cfe48fc4f3240276c5ff3714e86a7  .lake/build/lib/lean/KiwiLean/R418/SingletonCut.olean
```

### `R418-NamedTupleDenseStretch-singleton.log`

```text
START=2026-12-23T01:57:37Z
9303b2b315c997487a8e702bbbd0383a3890cda734dedd74f7a063a6da959ea3  KiwiLean/R418/NamedTupleDenseStretch.lean
'KiwiLean.R418.finite_labelled_liminf_tuple_intervals_intersect_any_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R418.hereditary_tuple_row_em' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T01:57:41Z
9303b2b315c997487a8e702bbbd0383a3890cda734dedd74f7a063a6da959ea3  KiwiLean/R418/NamedTupleDenseStretch.lean
15acee99380eeb4b9e7210213dcfde35430cb0b06a1c2cd50acd2e0fe289ae24  .lake/build/lib/lean/KiwiLean/R418/NamedTupleDenseStretch.olean
```

### `R418-MarkerFamilyExtraction-mark-r3.log`

```text
START=2026-12-23T02:04:30Z
ea678fc36d2e2aa9f2a05c2e2bdd5f6f6de45d43c3064df6d464581e547d287b  KiwiLean/R418/MarkerFamilyExtraction.lean
'KiwiLean.R418.named_separated_word_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.finite_markers_of_nontrivial_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.marker_family_of_tables' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.nontrivial_endless_gives_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:04:38Z
ea678fc36d2e2aa9f2a05c2e2bdd5f6f6de45d43c3064df6d464581e547d287b  KiwiLean/R418/MarkerFamilyExtraction.lean
948a860ec8343308c6d989af8c5c1494df3a4859587f5271b623ae67a98f6a31  .lake/build/lib/lean/KiwiLean/R418/MarkerFamilyExtraction.olean
```

### `R418-DiagonalCrossedShifts-mark-fresh.log`

```text
START=2026-12-23T02:06:04Z
f66fa939646947ae99496f156fa307c71cb9963211810d2f4921af8d8135874c  KiwiLean/R418/DiagonalCrossedShifts.lean
'KiwiLean.R418.finite_growth_forbids_crossed_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.diagonal_marker_liminf_top' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:06:08Z
f66fa939646947ae99496f156fa307c71cb9963211810d2f4921af8d8135874c  KiwiLean/R418/DiagonalCrossedShifts.lean
849fdf289699d08cee1f2ce6240c72ae05dc1f0baa4611fcf65d3dfc35a34ee6  .lake/build/lib/lean/KiwiLean/R418/DiagonalCrossedShifts.olean
```

### `R418-EndlessTriviality-mark-fresh.log`

```text
START=2026-12-23T02:06:08Z
9a3c5a8121339a61a71466bea3239878d2be610e9fbf9ac1a91d94b47800336c  KiwiLean/R418/EndlessTriviality.lean
'KiwiLean.R418.finite_labelled_liminf_endless_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.finite_labelled_liminf_singleton_criteria' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:06:11Z
9a3c5a8121339a61a71466bea3239878d2be610e9fbf9ac1a91d94b47800336c  KiwiLean/R418/EndlessTriviality.lean
53af0f4970c731f08595be824f7c239b439a0f379d2d80ea23c4ad963e0c3f27  .lake/build/lib/lean/KiwiLean/R418/EndlessTriviality.olean
```

