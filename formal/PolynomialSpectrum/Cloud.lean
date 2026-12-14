import PolynomialSpectrum.Difference
import BiasSpectrum.Projection

/-! Polynomial law compacta and their finite families of readouts. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


def exactLaws (d : ℕ) (A : Type) [AddCommGroup A] : Set (Law A) :=
  {μ | ∃ (X : Alphabet) (P : X.obj → A), Poly d P ∧ law P = μ}

def cloud (d : ℕ) (A : Type) [AddCommGroup A] : Set (Law A) := closure (exactLaws d A)

variable {d : ℕ} {A B X : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup X] [Fintype X]

lemma mem_cloud {P : X → A} (hp : Poly d P) : law P ∈ cloud d A :=
  subset_closure (show law P ∈ exactLaws d A from ⟨{obj:=X},P,hp,rfl⟩)

lemma cloud_compact (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    IsCompact (cloud d A) := by
  apply (isCompact_closedBall (0 : Law A) 1).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  rintro _ ⟨X,P,_,rfl⟩
  rw [Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)]
  intro χ
  rw [Pi.zero_apply,dist_zero_right]
  exact law_le _ χ

def reads (d : ℕ) (A B : Type) [AddCommGroup A] [AddCommGroup B] [Fintype B] :
    Set (Law A) :=
  ⋃ θ : B → A, transport θ '' cloud d B

variable [Fintype A] [Fintype B]

omit [Fintype A] in
lemma mem_reads (θ : B → A) {P : X → B} (hp : Poly d P) :
    law (θ ∘ P) ∈ reads d A B :=
  mem_iUnion.mpr ⟨θ,law P,mem_cloud hp,transport_law θ P⟩

lemma reads_closed (d : ℕ) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] : IsClosed (reads d A B) :=
  isClosed_iUnion_of_finite fun θ =>
    ((cloud_compact _ _).image (transport_continuous θ)).isClosed

lemma reads_stage (d : ℕ) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] {a : Rank} (h : stage (cloud d B) a = ∅) :
    stage (reads d A B) a = ∅ := by
  have hc (θ : B → A) (_ : θ ∈ Finset.univ) : IsClosed (transport θ '' cloud d B) :=
    ((cloud_compact _ _).image (transport_continuous θ)).isClosed
  have e : reads d A B = ⋃ θ ∈ (Finset.univ : Finset (B → A)), transport θ '' cloud d B :=
    by simp [reads]
  rw [e,stage_biUnion _ _ hc]
  apply subset_empty_iff.mp
  intro μ hμ
  obtain ⟨θ,_,hθ⟩ := mem_iUnion₂.mp hμ
  have hy := compact_stage_image (cloud_compact _ _) (transport_continuous θ) a hθ
  simp [h] at hy

lemma stage_add {T : Type*} [TopologicalSpace T] {C : Set T} (a b : Rank) :
    stage C (a+b) ⊆ stage (stage C a) b := by
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro x hx
    refine mem_stage.mpr ⟨stage_anti le_self_add hx,?_⟩
    intro s hs
    exact derivedSet_mono _ _ (ih s hs)
      ((mem_stage.mp hx).2 _ (add_lt_add_right hs _))

end PolynomialSpectrum
