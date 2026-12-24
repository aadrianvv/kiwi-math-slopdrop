import KiwiLean.R418.PatchTransfer
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-! R418, §5, equation (5). The colour bounds on a patch extend to the
entire component, over every finite part of its exterior. The same proof
works for ordered injections and for fixed-cardinality sets; it compresses
the union of the supports of *all* candidate representatives at once. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise
variable {α X : Type*} [MulAction (Equiv.Perm α) X]

/-- Pointwise-stabilizer orbit of a finite configuration. -/
def ConfigOrbit (G : Subgroup (Equiv.Perm α)) (D : Finset α) (x y : X) : Prop :=
  ∃ g ∈ G, (∀ a ∈ D, g a = a) ∧ g • x = y

private def configSetoid (G : Subgroup (Equiv.Perm α)) (D : Finset α) : Setoid X where
  r := ConfigOrbit G D
  iseqv := by
    refine ⟨fun x => ⟨1,G.one_mem,by simp,one_smul _ _⟩,?_,?_⟩
    · rintro a b ⟨g,hg,hfix,h⟩
      refine ⟨g⁻¹,G.inv_mem hg,?_,(inv_smul_eq_iff.mpr h.symm)⟩
      intro z hz
      apply g.injective
      change g (g.symm z) = g z
      rw [g.apply_symm_apply]
      exact (hfix z hz).symm
    · rintro x y z ⟨g,hg,hfix,he⟩ ⟨k,hk,hfix',he'⟩
      refine ⟨k*g,G.mul_mem hk hg,fun v hv => (congrArg k (hfix v hv)).trans (hfix' v hv),?_⟩
      rw [mul_smul,he,he']

/-- The arithmetic bound K, in pigeonhole form. A configuration is local
if its finite support lies in C. -/
def ConfigBound (G : Subgroup (Equiv.Perm α)) (supp : X → Finset α) (C : Set α) (K : ℕ) : Prop :=
  ∀ D : Finset α, (∀ a ∈ D, a ∉ C) → ∀ f : Fin (K+1) → X,
    (∀ i a, a ∈ supp (f i) → a ∈ C) → ∃ i j, i ≠ j ∧ ConfigOrbit G D (f i) (f j)

/-- Simultaneous compression for a target component C, including the
pointwise fixation of D and the requirement that the target patch omit D. -/
def CompressesInto (G : Subgroup (Equiv.Perm α)) (patches : Set (Set α)) (C : Set α) : Prop :=
  ∀ U D : Finset α, (∀ x ∈ U, x ∈ C) → (∀ d ∈ D, d ∉ C) →
    ∃ (P : Set α) (g : Equiv.Perm α), P ∈ patches ∧ g ∈ G ∧ (∀ x ∈ U, g x ∈ P) ∧
      (∀ d ∈ D, d ∉ P) ∧ (∀ d ∈ D, g d = d)

/-- Simultaneously transport all K+1 configurations before applying the
uniform bound. Conjugation transfers the resulting collision back while
retaining the pointwise fixation of each finite exterior D. -/
theorem component_config_bound {G : Subgroup (Equiv.Perm α)} {patches : Set (Set α)} {C : Set α}
    (comp : CompressesInto G patches C) (supp : X → Finset α)
    (hs : ∀ (g : Equiv.Perm α) (x : X) z, z ∈ supp (g • x) →
      ∃ w ∈ supp x, g w = z)
    (K : ℕ) (bound : ∀ P ∈ patches, ConfigBound G supp P K) : ConfigBound G supp C K := by
  classical
  intro D hD f hf
  let U := univ.biUnion (fun i => supp (f i))
  have cu : ∀ x ∈ U, x ∈ C := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hf i x hi
  obtain ⟨P,g,hP,hg,move,hDP,fix⟩ := comp U D cu hD
  have inside (i : Fin (K+1)) (z) (hz : z ∈ supp (g • f i)) : z ∈ P := by
    obtain ⟨w,hw,rfl⟩ := hs g (f i) z hz
    exact move w (mem_biUnion.mpr ⟨i,mem_univ _,hw⟩)
  obtain ⟨i,j,hij,k,hk,kfix,he⟩ := bound P hP D hDP (fun i => g • f i) inside
  refine ⟨i,j,hij,g⁻¹*(k*g),G.mul_mem (G.inv_mem hg) (G.mul_mem hk hg),?_,?_⟩
  · intro a ha
    change g.symm (k (g a)) = a
    calc
      _ = g.symm (g a) := congrArg g.symm (by rw [fix a ha,kfix a ha])
      _ = a := g.symm_apply_apply _
  · rw [mul_smul,mul_smul,he,inv_smul_smul]

/-- Bounds for finite exteriors give a single palette for the *complete*
exterior equivalence from §5. No finite-exterior orbit is identified merely
because its representatives agree over one particular D. -/
theorem config_exterior_palette {G : Subgroup (Equiv.Perm α)} {C : Set α} {K : ℕ}
    (supp : X → Finset α) (h : ConfigBound G supp C K) :
    ∃ c : {x : X // ∀ a ∈ supp x, a ∈ C} → Fin K, ∀ x y, c x = c y ↔
      ∀ D : Finset α, (∀ a ∈ D, a ∉ C) → ConfigOrbit G D x.val y.val := by
  classical
  let E := {a : α // a ∉ C}
  let Z := {x : X // ∀ a ∈ supp x, a ∈ C}
  let inc : E ↪ α := Function.Embedding.subtype _
  let R (D : Finset E) : Setoid Z := Setoid.comap Subtype.val (configSetoid G (D.map inc))
  have bounds (D : Finset E) (f : Fin (K+1) → Z) :
      ∃ i j, i ≠ j ∧ (R D).r (f i) (f j) :=
    h (D.map inc) (fun d hd => by
      obtain ⟨v,_,rfl⟩ := mem_map.mp hd; exact v.property)
        (fun i => (f i).val) (fun i => (f i).property)
  obtain ⟨c,hc⟩ := finite_exterior_palette R (fun D D' hD x y hh => by
    obtain ⟨g,hg,fix,he⟩ := hh
    exact ⟨g,hg,fun a ha => fix a (Finset.map_subset_map.mpr hD ha),he⟩) K bounds
  refine ⟨c,fun x y => (hc x y).trans ⟨?_,?_⟩⟩
  · intro hall D hD
    let D' : Finset E := D.attach.image (fun a => (⟨a.val,hD _ a.property⟩ : E))
    obtain ⟨g,hg,hfix,he⟩ := hall D'
    refine ⟨g,hg,?_,he⟩
    intro a ha
    exact hfix a (mem_map.mpr ⟨⟨a,hD a ha⟩,mem_image.mpr ⟨⟨a,ha⟩,D.mem_attach _,rfl⟩,rfl⟩)
  · intro he D
    apply he
    intro a ha
    obtain ⟨v,_,rfl⟩ := mem_map.mp ha
    exact v.property

/-- Labelled instances of (5), with the manuscript's actual injective
tuple supports. -/
theorem labelled_component_palette {G : Subgroup (Equiv.Perm α)} {C : Set α}
    {patches : Set (Set α)} (comp : CompressesInto G patches C) (n K : ℕ)
    (h : ∀ P ∈ patches, PatchBound G P n K) :
    ∃ c : PatchTuples C n → Fin K, ∀ x y, c x = c y ↔ ExteriorTupleTypeEq G C x.val y.val := by
  classical
  let supp (f : Fin n ↪ α) := Finset.univ.map f
  have hs (g : Equiv.Perm α) (f : Fin n ↪ α) z (hz : z ∈ supp (g • f)) :
      ∃ w ∈ supp f, g w = z := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact ⟨f i,mem_map_of_mem f (mem_univ i),rfl⟩
  have b : ConfigBound G supp C K := component_config_bound comp supp hs K (by
    intro P hP D hD f hf
    let u (i : Fin (K+1)) : PatchTuples P n :=
      ⟨f i,fun j => hf i _ (mem_map_of_mem _ (mem_univ j))⟩
    obtain ⟨i,j,hij,g,hg,fix,e⟩ := h P hP D hD u
    exact ⟨i,j,hij,g,hg,fix,Function.Embedding.ext e⟩)
  apply patch_palette
  intro D hD f
  obtain ⟨i,j,hij,g,hg,fix,e⟩ := b D hD (fun i => (f i).val)
    (fun i _ hz => by obtain ⟨k,_,rfl⟩ := mem_map.mp hz; exact (f i).property k)
  exact ⟨i,j,hij,g,hg,fix,fun k => DFunLike.congr_fun e k⟩

/-- Unlabelled instances of (5), for actual n-element sets and setwise
orbits under pointwise finite-exterior stabilizers. -/
theorem unlabelled_component_palette [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {C : Set α}
    {patches : Set (Set α)} (comp : CompressesInto G patches C) (n K : ℕ)
    (h : ∀ P ∈ patches, ConfigBound G (fun s : Set.powersetCard α n => s.val) P K) :
    ∃ c : {s : Set.powersetCard α n // ∀ a ∈ s.val, a ∈ C} → Fin K, ∀ x y, c x = c y ↔
       ExteriorSetTypeEq G C x.val.val y.val.val := by
  classical
  let supp (s : Set.powersetCard α n) := s.val
  obtain ⟨c,hc⟩ := config_exterior_palette supp (component_config_bound comp supp (by
    intro g x z hz
    change z ∈ (g • x).val at hz
    rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset] at hz
    exact hz) K h)
  refine ⟨c,fun x y => (hc x y).trans ⟨?_,?_⟩⟩
  · intro hall D hD
    obtain ⟨g,hg,fix,he⟩ := hall D hD
    refine ⟨g,hg,fix,fun z => ?_⟩
    rw [← he,Set.powersetCard.coe_smul,Finset.mem_smul_finset]
    rfl
  · intro he D hD
    obtain ⟨g,hg,fix,hm⟩ := he D hD
    refine ⟨g,hg,fix,Subtype.ext ?_⟩
    ext z
    rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset]
    exact hm z

end KiwiLean.R418
