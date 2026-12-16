import KiwiLean.R412.UsedRunCuts

/-! Order-preserving removal of fine subdivision points. The rank
of a retained index is its filtered prefix length; two retained
positions without a retained point between them form one new gap. -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 620000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
namespace CutList

variable {A : Type*} (p : A → Bool) (L : List A)

def rank (i : ℕ) := ((L.take i).filter p).length

theorem rank_at {i : ℕ} (hi : i<L.length) (keep : p L[i]) :
    (L.filter p)[rank p L i]? = some L[i] := by
  have eq : L.filter p = (L.take i).filter p ++ L[i] :: (L.drop (i+1)).filter p := by
    conv_lhs => rw [← L.take_append_drop i]
    rw [List.filter_append,List.drop_eq_getElem_cons hi,List.filter_cons_of_pos keep]
  rw [eq,List.getElem?_append_right (by rfl)]
  simp [rank]

theorem rank_step {i : ℕ} (hi : i<L.length) :
    rank p L (i+1)=rank p L i+(if p L[i] then 1 else 0) := by
  simp only [rank,List.take_succ_eq_append_getElem hi,List.filter_append,List.length_append]
  cases h : p L[i] <;> simp [h]

theorem rank_mono : Monotone (rank p L) := by
  intro i j h
  exact ((List.take_sublist_take_left h).filter p).length_le

theorem rank_lt {i j : ℕ} (hi : i<L.length) (lt : i<j) (keep : p L[i]) :
    rank p L i<rank p L j := by
  have h := rank_mono p L (show i+1≤j by omega)
  rw [rank_step p L hi,ite_eq_left keep] at h
  omega

theorem rank_pair {i j : ℕ} (hi : i<L.length) (hj : j<L.length) (lt : i<j)
    (keep : p L[i]) (last : p L[j])
    (off : ∀ k (hk : k<L.length), i<k → k<j → ¬p L[k]) :
    (L.filter p)[rank p L i]? = some L[i] ∧
    (L.filter p)[rank p L i+1]? = some L[j] := by
  refine ⟨rank_at p L hi keep,?_⟩
  have stable : ∀ k, i+1≤k → k≤j → rank p L k=rank p L (i+1) := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => intro _; rfl
    | succ k lo ih =>
      intro hi'
      have h := off k (by omega) (by omega) (by omega)
      rw [rank_step p L (by omega),ite_eq_right h,Nat.add_zero,ih (by omega)]
  have eq := stable j (by omega) le_rfl
  rw [rank_step p L hi,ite_eq_left keep] at eq
  rw [←eq]
  exact rank_at p L hj last

end CutList

namespace Diagram.Split

variable {V E Y : Type*} {H : Diagram V E} (S : H.Split Y) (P : Y → Prop)
  (old : ∀ v, P (S.vertex v))

private def keepInner (e : E) : List {x // P x} :=
  ((S.inner e).filter fun x => decide (P x)).attachWith P
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

private theorem keepInner_map (e : E) :
    (S.keepInner P e).map Subtype.val = (S.inner e).filter (fun x => decide (P x)) := by
  simp [keepInner]

private theorem keepInner_mem (e : E) (x : {x // P x}) :
    x∈S.keepInner P e ↔ x.val∈S.inner e := by
  have himg := S.keepInner_map P e
  constructor
  · intro h
    have hm : x.val ∈ (S.keepInner P e).map Subtype.val := List.mem_map.mpr ⟨x,h,rfl⟩
    rw [himg] at hm
    exact (List.mem_filter.mp hm).1
  · intro h
    have hm : x.val∈(S.keepInner P e).map Subtype.val := by
      rw [himg,List.mem_filter]
      exact ⟨h,decide_eq_true x.property⟩
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hm
    exact (Subtype.ext eq : y=x) ▸ hy

def retain : H.Split {x // P x} where
  vertex := ⟨fun v => ⟨S.vertex v,old v⟩,fun _ _ h => S.vertex.injective (congrArg Subtype.val h)⟩
  inner := S.keepInner P
  simple e := List.Nodup.of_map Subtype.val
    (by rw [S.keepInner_map]; exact (S.simple e).filter _)
  fresh e x hx v h := S.fresh e _ ((S.keepInner_mem P e x).mp hx) v (congrArg Subtype.val h)
  disjoint e f x he hf := S.disjoint e f _
    ((S.keepInner_mem P e x).mp he) ((S.keepInner_mem P f x).mp hf)
  covers x := by
    rcases S.covers x.val with ⟨u,h⟩|⟨e,h⟩
    · exact .inl ⟨u,Subtype.ext h⟩
    · exact .inr ⟨e,(S.keepInner_mem P e x).mpr h⟩

theorem retain_path (e : E) :
    ((S.retain P old).path e).map Subtype.val = (S.path e).filter (fun x => decide (P x)) := by
  simp [path,retain,S.keepInner_map,old]
  exact ⟨rfl,rfl⟩

theorem retain_pair (e : E) {i j : ℕ}
    (hi : i<(S.path e).length) (hj : j<(S.path e).length) (lt : i<j)
    (keep : P (S.path e)[i]) (last : P (S.path e)[j])
    (off : ∀ k (hk : k<(S.path e).length), i<k → k<j → ¬P (S.path e)[k]) :
    ∃ (g : (S.retain P old).Gap),
      g.1=e ∧ g.2.val=CutList.rank (fun x => decide (P x)) (S.path e) i ∧
      ((S.retain P old).diagram.src g).val=(S.path e)[i] ∧
      ((S.retain P old).diagram.dst g).val=(S.path e)[j] := by
  let T := S.retain P old
  let k := CutList.rank (fun x => decide (P x)) (S.path e) i
  have h := CutList.rank_pair (fun x => decide (P x)) (S.path e) hi hj lt
    (decide_eq_true keep) (decide_eq_true last)
    (fun m hm h₁ h₂ z => off m hm h₁ h₂ (of_decide_eq_true z))
  change ((S.path e).filter (fun x => decide (P x)))[k]? = _
    ∧ ((S.path e).filter (fun x => decide (P x)))[k+1]? = _ at h
  rw [← S.retain_path P old e] at h
  have hs : k+1 < (T.path e).length := by
    by_contra! hle
    have hle' : ((T.path e).map Subtype.val).length≤k+1 := by
      simpa only [List.length_map] using hle
    have he := h.2
    rw [List.getElem?_eq_none hle'] at he
    cases he
  have hm : k < (((S.retain P old).path e).map Subtype.val).length := by
    rw [List.length_map]; exact (Nat.lt_succ_self k).trans hs
  have hg : k < (T.inner e).length+1 := by rw [T.path_length] at hs;omega
  let g : T.Gap := ⟨e,⟨k,hg⟩⟩
  refine ⟨g,rfl,rfl,?_,?_⟩
  · have eq := h.1
    rw [List.getElem?_eq_getElem hm,List.getElem_map] at eq
    exact Option.some.inj eq
  · have eq := h.2
    rw [List.getElem?_eq_getElem (by simpa only [List.length_map] using hs),List.getElem_map] at eq
    exact Option.some.inj eq

#print axioms CutList.rank_pair
#print axioms retain
#print axioms retain_pair

end Diagram.Split
end KiwiLean.R412.Routing

