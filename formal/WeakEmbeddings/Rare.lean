import WeakEmbeddings.Region
import WeakEmbeddings.Boundary

/-! Sparsity of approximate events, tested only at starts with available memory. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}


def Book.OpenAt (e : m.Book θ T B) (a : Page B T) (l H W i : ℕ) :=
  l ≤ i ∧ i+W ≤ T ∧ e.gap a i H l ∧ e.ready a i H W

lemma Book.same_open (e : m.Book θ T B) {a b : Page B T}
    (h : e.Same a b i H) (ha : e.OpenAt a l H W i) : e.OpenAt b l H W i :=
  ⟨ha.1,ha.2.1,e.same_gap a h ha.2.2.1 (by have := ha.2.1;omega),
    e.same_ready a h ha.2.2.2⟩

def visits (K : Set (Emb E F)) (e : m.Book θ T B) (l H W : ℕ) : ℝ :=
  av univ fun a => ∑ i ∈ range T,
    pulse (e.OpenAt a l H W i ∧ e.state a l i ∈ K)

def Rare (m : World E F A) (n : ℕ) (K : ℕ → Set (Emb E F)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∃ C : ℝ, ∀ j, j₀ ≤ j → ∀ {θ : ℝ} {T B : ℕ}
    (e : m.Book θ T B) (l H W : ℕ), n ≤ W → visits (K j) e l H W ≤ η*T+C

variable {K L : ℕ → Set (Emb E F)}

lemma Rare.mono (h : m.Rare n K) (sub : ∀ j, L j ⊆ K j) : m.Rare n L := by
  intro η hη
  obtain ⟨j₀,C,hc⟩ := h η hη
  refine ⟨j₀,C,?_⟩
  intro j hj θ T B e l H W ht
  apply le_trans _ (hc j hj e l H W ht)
  exact av_le fun _ _ => sum_le_sum fun _ _ => pulse_mono (fun h => ⟨h.1,sub j h.2⟩)

lemma Rare.union (h : m.Rare n K) (h' : m.Rare n L) :
    m.Rare n (fun j => K j ∪ L j) := by
  intro η hη
  obtain ⟨j₁,C₁,h₁⟩ := h _ (half_pos hη)
  obtain ⟨j₂,C₂,h₂⟩ := h' _ (half_pos hη)
  refine ⟨max j₁ j₂,C₁+C₂,?_⟩
  intro j hj θ T B e l H W ht
  calc
    _ ≤ visits (K j) e l H W + visits (L j) e l H W := by
      unfold visits
      rw [← av_add]
      apply av_le
      intro ω _
      rw [← sum_add_distrib]
      exact sum_le_sum fun _ _ => (pulse_mono
        (fun ⟨h,t⟩ => Or.imp (And.intro h) (And.intro h) t)).trans pulse_union
    _ ≤ _ := by
      have h₁' := h₁ j (max_le_iff.mp hj).1 e l H W ht
      have h₂' := h₂ j (max_le_iff.mp hj).2 e l H W ht
      linarith only [h₁',h₂']

lemma of_empty (h : ∃ j₀, ∀ j ≥ j₀, ∀ f ∈ m.admissible, f ∉ K j) :
    m.Rare n K := by
  obtain ⟨j₀,h₀⟩ := h
  intro η hη
  refine ⟨j₀,0,?_⟩
  intro j hj θ T B e l H W _
  unfold visits
  apply av_bound (pages e)
  intro ω _
  rw [sum_eq_zero]
  · positivity
  intro i _
  rw [pulse,if_neg]
  exact fun ⟨h,h'⟩ => h₀ j hj _ (e.admissible ω h.1 (by have := h.2.1; omega)) h'

lemma finite_rare {ι : Type*} (I : Finset ι) (D : ι → ℕ → Set (Emb E F))
    (h : ∀ i ∈ I, m.Rare n (D i)) :
    m.Rare n (fun j => {f | ∃ i ∈ I, f ∈ D i j}) := by
  induction I using Finset.induction_on with
  | empty => exact of_empty ⟨0,by simp⟩
  | @insert a I _ ih =>
    have hd := h a (mem_insert_self _ _)
    have he := ih (fun i hi => h _ (mem_insert_of_mem hi))
    apply (hd.union he).mono
    rintro j f ⟨i,hi,hf⟩
    rcases mem_insert.mp hi with rfl | ht
    · exact .inl hf
    exact .inr ⟨i,ht,hf⟩
end World
end WeakEmbeddings
