import KiwiLean.R404.SwitchProtection
import KiwiLean.R404.Dec23ClockDiskCore

/-! At the critical parameter the unordered two-white two-black
event with four prescribed consecutive starts costs at most three
times the alternating single-site event. The two nonalternating
orders use two distinct involutions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Clock Function MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped Classical

def stars (R : ℕ) : Set Config := {ω | Nonempty (Star R ω)}

def proper (R : ℕ) : Set Config :=
  {ω | ∃ A : Threads ω {x | latticeDist 0 x = R}, ∀ i, A.region i ⊆ shell R}

def toggle (R : ℕ) (v : Bool) := reverseFree (shell R) (fstRay v) (sndRay v)

variable {R : ℕ} {ω ν : Config} {v : Bool}

theorem proper_reads (R : ℕ) : ReadsSites (shell R) (proper R) := by
  have move {ω ν : Config} (h : ∀ x ∈ shell R, ω x = ν x) (yes : ω ∈ proper R) :
      ν ∈ proper R := by
    obtain ⟨A,inR⟩ := yes
    refine ⟨{ A with colored := ?_ },inR⟩
    intro i x hx
    exact ⟨(A.colored _ _ hx).1,(h x (inR _ hx)).symm.trans (A.colored _ _ hx).2⟩
  exact fun _ _ he => ⟨move he,move (fun x hx => (he x hx).symm)⟩

theorem stars_reads (R : ℕ) : ReadsSites (shell R) (stars R) := by
  have move {ω ν : Config} (h : ∀ x ∈ shell R, ω x = ν x) (yes : ω ∈ stars R) :
      ν ∈ stars R := by
    obtain ⟨A⟩ := yes
    exact ⟨{ A with pure := fun i x hx => (h x (A.inside _ hx)).symm.trans (A.pure i x hx) }⟩
  exact fun _ _ he => ⟨move he,move (fun x hx => (he x hx).symm)⟩

private instance decActive (v : Bool) (i : Fin 4) : Decidable (active v i) := by
  unfold active; infer_instance

private theorem orders (f : Fin 4 → Bool) (h : Balanced f) :
    (∃ c, ∀ i, f i = parityColor c i) ∨ ∃ v, f (first v) ≠ f (second v) ∧
      ∃ c, ∀ i, (if active v i then f i else !f i) = parityColor c i := by
  have all : ∀ a b c d : Bool,
      (∀ e : Bool, ∃ i j : Fin 4, i ≠ j ∧ ![a,b,c,d] i = e ∧ ![a,b,c,d] j = e) →
      (∃ e, ∀ i, ![a,b,c,d] i = parityColor e i) ∨ ∃ v, ![a,b,c,d] (first v) ≠ ![a,b,c,d] (second v) ∧
        ∃ e, ∀ i, (if active v i then ![a,b,c,d] i else !(![a,b,c,d] i)) = parityColor e i := by decide
  have eq : ![f 0,f 1,f 2,f 3] = f := by funext i; fin_cases i <;> rfl
  have test := all (f 0) (f 1) (f 2) (f 3)
  rw [eq] at test
  exact test h

namespace Star
variable (A : Star R ω)

theorem escaped (rp : 2 ≤ R) (diff : A.col (first v) ≠ A.col (second v))
    {i : Fin 4} (hi : active v i) :
    ∃ x, latticeDist 0 x = R ∧ Walk (A.track v i) (spoke i) x := by
  have d : ω (fstRay v) ≠ ω (sndRay v) := by
    rwa [fst_eq,snd_eq,A.pure _ _ (A.base _),A.pure _ _ (A.base _)]
  obtain ⟨x,y,hx,hy,rx,ry,ne⟩ := boundary_pair rp d (A.no_extra (by omega) diff)
  obtain ⟨j,hj,P⟩ := A.reached (by omega) diff hx
  obtain ⟨k,hk,Q⟩ := A.reached (by omega) diff hy
  by_cases same : i = j
  · subst i; exact ⟨x,rx,P⟩
  have eq : i = k := by
    by_contra miss
    have jk : j = k := by unfold active at *; grind
    exact ne (P.target_mem.2.2.2.trans ((congrArg A.col jk).trans Q.target_mem.2.2.2.symm))
  subst i
  exact ⟨y,ry,Q⟩

private def mixed (v : Bool) (i : Fin 4) := if active v i then A.track v i else A.region i

theorem switched (rp : 2 ≤ R) (diff : A.col (first v) ≠ A.col (second v))
    {c : Bool} (col : ∀ i, (if active v i then A.col i else !A.col i) = parityColor c i) :
    toggle R v ω ∈ proper R := by
  have apart {i j : Fin 4} (hi : active v i) (hj : ¬active v j) :
      Disjoint (A.track v i) (A.region j) :=
    disjoint_left.mpr fun _ h h' => h.2.2.1 j hj (A.expanded h')
  have room (i : Fin 4) : A.mixed v i ⊆ shell R := by
    unfold mixed
    split
    · exact fun _ h => h.1
    exact A.inside _
  refine ⟨⟨dir,dir_order,c,A.mixed v,?_,?_,?_⟩,room⟩
  · intro i j ne
    change Disjoint (A.mixed v i) (A.mixed v j)
    unfold mixed
    split <;> split
    · rename_i hi hj
      exact disjoint_left.mpr fun _ h h' =>
        A.active_col diff hi hj ne (h.2.2.2.symm.trans h'.2.2.2)
    · exact apart ‹_› ‹_›
    · exact (apart ‹_› ‹_›).symm
    exact A.disjoint ne
  · intro i x hx
    refine ⟨(room i hx).2,?_⟩
    rw [← col]
    by_cases act : active v i
    · have h : x ∈ A.track v i := by simpa only [mixed,ite_eq_left act] using hx
      exact (ite_eq_left h.2.1).trans (h.2.2.2.trans (ite_eq_left act).symm)
    have h : x ∈ A.region i := by simpa only [mixed,ite_eq_right act] using hx
    have out : x ∉ readSet R v ω := by
      intro seen
      obtain ⟨_,_,p⟩ := A.reached (by omega) diff seen
      exact p.target_mem.2.2.1 i act (A.expanded h)
    exact (ite_eq_right out).trans ((congrArg Bool.not (A.pure _ _ h)).trans (ite_eq_right act).symm)
  intro i
  unfold mixed
  split
  · exact A.escaped rp diff ‹_›
  exact A.path _

theorem cover (rp : 2 ≤ R) (A : Star R ω) :
    ω ∈ proper R ∪ toggle R false ⁻¹' proper R ∪ toggle R true ⁻¹' proper R := by
  rcases orders _ A.both with ⟨c,col⟩|⟨v,diff,c,col⟩
  · exact Or.inl (Or.inl ⟨⟨dir,dir_order,c,A.region,A.disjoint,
      fun i x hx => ⟨(A.inside i hx).2,(A.pure i x hx).trans (col i)⟩,A.path⟩,A.inside⟩)
  have sw := A.switched rp diff col
  cases v
  · exact Or.inl (Or.inr sw)
  exact Or.inr sw

end Star

theorem toggle_price (rp : 2 ≤ R) (v : Bool) :
    (siteLaw critical).real (toggle R v ⁻¹' proper R) = (siteLaw critical).real (proper R) := by
  apply reverseFree_price ((finite_boxAround 0 R).subset sdiff_subset) _ _ (proper_reads _)
  all_goals
    cases v <;> norm_num [shell,boxAround,latticeDist,siteRadius,fstRay,sndRay,neighbor] <;> omega

theorem stars_price (rp : 2 ≤ R) :
    (siteLaw critical).real (stars R) ≤ 3 * Clock.weight (Clock.diskExit ((R:ℝ)/2)) := by
  have sub : stars R ⊆ proper R ∪ toggle R false ⁻¹' proper R ∪ toggle R true ⁻¹' proper R :=
    fun _ h => (Classical.choice h).cover rp
  have inc : proper R ⊆ alternating (Clock.diskExit ((R:ℝ)/2)) := by
    rintro ω ⟨A,_⟩
    refine ⟨{ A with reaches := ?_ }⟩
    intro i
    obtain ⟨x,hx,p⟩ := A.reaches i
    refine ⟨x,?_,p⟩
    have h := latticeRadius_le_twice_euclidean x
    change latticeDist 0 x = R at hx
    rw [latticeDist,sub_zero] at hx
    rw [hx] at h
    change (R:ℝ)/2 ≤ euclideanRadius x
    linarith
  apply ((measureReal_mono sub).trans (measureReal_union_le ..)).trans
  apply (add_le_add (measureReal_union_le ..) le_rfl).trans
  rw [toggle_price rp,toggle_price rp]
  unfold Clock.weight
  linarith only [measureReal_mono (μ:=siteLaw critical) inc]

#print axioms stars_price
end KiwiLean.R404.Triangular.Switch
