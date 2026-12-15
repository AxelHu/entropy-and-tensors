import AffineEmbeddings.Pulse
import AffineEmbeddings.Rates

/-! Uniform sparsity of approximate events on a finite binary experiment. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable {m : Model E F A}

def atDay {T : ℕ} (s : m.State) (ω : Bits T) (t : ℕ) : m.State :=
  s.step (frag ω 0 t)

def visits (n : ℕ) (K : Set (Emb E F)) (s : m.State) (T N : ℕ) : ℝ :=
  av (univ : Finset (Bits T)) fun ω => ∑ j ∈ range N,
    pulse ((atDay s ω (2*n*j)).emb ∈ K)

def Rare (m : Model E F A) (n : ℕ) (K : ℕ → Set (Emb E F)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∃ C : ℝ, ∀ j, j₀ ≤ j → ∀ s : m.State,
    ∀ T N : ℕ, 2*n*N ≤ T → visits n (K j) s T N ≤ η*N+C

variable {n : ℕ} {K L : ℕ → Set (Emb E F)}

lemma Rare.mono (h : m.Rare n K) (sub : ∀ j, L j ⊆ K j) : m.Rare n L := by
  intro η hη
  obtain ⟨j₀,C,hc⟩ := h η hη
  refine ⟨j₀,C,?_⟩
  intro j hj s T N ht
  apply le_trans _ (hc j hj s T N ht)
  exact av_le fun _ _ => sum_le_sum fun _ _ => pulse_mono (fun h => sub j h)

lemma Rare.union (h : m.Rare n K) (h' : m.Rare n L) :
    m.Rare n (fun j => K j ∪ L j) := by
  intro η hη
  obtain ⟨j₁,C₁,h₁⟩ := h _ (half_pos hη)
  obtain ⟨j₂,C₂,h₂⟩ := h' _ (half_pos hη)
  refine ⟨max j₁ j₂,C₁+C₂,?_⟩
  intro j hj s T N ht
  calc
    _ ≤ visits n (K j) s T N + visits n (L j) s T N := by
      unfold visits
      rw [← av_add]
      apply av_le
      intro ω _
      rw [← sum_add_distrib]
      exact sum_le_sum fun _ _ => pulse_union
    _ ≤ _ := by
      have h₁' := h₁ j (max_le_iff.mp hj).1 s T N ht
      have h₂' := h₂ j (max_le_iff.mp hj).2 s T N ht
      linarith only [h₁',h₂']

lemma of_empty (h : ∃ j₀, ∀ j ≥ j₀, ∀ f ∈ m.admissible, f ∉ K j) :
    m.Rare n K := by
  obtain ⟨j₀,h₀⟩ := h
  intro η hη
  refine ⟨j₀,0,?_⟩
  intro j hj s T N _
  apply av_bound univ_nonempty
  intro ω _
  rw [sum_eq_zero]
  · positivity
  exact fun i _ => by simp [pulse,h₀ j hj _ (atDay s ω (2*n*i)).ok]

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
end Model

end AffineEmbeddings
