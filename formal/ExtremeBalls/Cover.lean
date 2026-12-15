import ExtremeBalls.Panel
import ExtremeBalls.Obstruction
import ExtremeBalls.Cross

/-! At the target radius a whole panel can be retained. No deletion of at most k labels permits strict containment. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [Dist E]

def Fits (p : W → E) (r : ℝ) (k : ℕ) (P : W → Prop) :=
  ∃ D : Finset W, #D ≤ k ∧ ∃ x : E, ∀ z, P z → z ∉ D → dist (p z) x ^ 2 < r

def Exact (p : W → E) (r : ℝ) (k : ℕ) :=
  (¬ Fits p r k (fun _ => True)) ∧ ∀ z, Fits p r k (· ≠ z)

variable {V : Type} [DecidableEq V] [Fintype V] {A : Finset V} {n k : ℕ}
namespace Scale
variable (s : Scale n)

def loc (A : Finset V) : Label A n → Space V
  | .inl i => axis i.val
  | .inr ⟨I,j⟩ => s.point I.val j

lemma cannot (hn : 0 < n) (ha : #A=n+k) (hs : n < Fintype.card V) :
    ¬ Fits (s.loc A) s.rho k (fun _ => True) := by
  rintro ⟨D,hd,x,hx⟩
  rcases retained ha hd with ⟨I,rfl⟩|⟨J,hj,hj',he⟩
  · refine s.blocked (y:=x) hn (panel_size I) (outside hs I) ?_ ?_
    · intro i hi
      exact hx (.inl ⟨i,panel_sub I hi⟩) trivial (by simp [hi])
    intro j
    exact hx (.inr ⟨I,j⟩) trivial (omit_point _ _)
  refine s.too_many (y:=x) hj' ?_
  intro i hi
  exact hx (.inl ⟨i,hj hi⟩) trivial (he _ hi)

lemma reaches (ha : #A=n+k) (hs : n < Fintype.card V) :
    ∃ D : Finset (Label A n), #D = k ∧ ∃ x : Space V,
      ∀ z, z ∉ D → dist (s.loc A z) x ^ 2 ≤ s.rho := by
  obtain ⟨J,_,hj,hj'⟩ := exists_subsuperset_card_eq (empty_subset A)
    (by simp : #((∅:Finset V)) ≤ n) (by omega)
  refine ⟨omitSet A n J,by rw [omit_count hj]; omega,s.centre J,?_⟩
  rintro (i|⟨I,j⟩) hz
  · exact (s.anchor hj' (by simpa using hz : i.val ∈ J)).le
  by_cases h : J=I.val
  · rw [h]
    exact (s.on_cloud (panel_size I) (outside hs I) j).le
  exact (s.other_cloud (panel_size I) (outside hs I) hj' h j).le

end Scale

end ExtremeBalls
