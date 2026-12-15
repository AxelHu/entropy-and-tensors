import WeakEmbeddings.Probe

/-! Nondegeneracy forces a missing subcylinder in every sufficiently narrow ball. -/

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


def Branch (m : World E F A) (d : ℕ) (c : ℝ) :=
  ∀ (ρ : ℝ), 0 < ρ → ∀ f, m.Bounds ρ f → ∀ y : F, ∃ u : Bits d,
    ∀ x ∈ m.X, c*ρ < dist (ev f ((word m.φ (List.ofFn u)).act x)) y

lemma has_branch (m : World E F A) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ d : ℕ, 0 < d ∧ ∃ c : ℝ, 0 < c ∧ m.Branch d c := by
  obtain ⟨d,hd⟩ := m.has_test
  let c := m.κ / (4*m.amplification)
  have hc : 0 < c := div_pos m.kp (mul_pos (by norm_num) m.amp_pos)
  have hh : m.Branch d c := by
    intro ρ hp f hf y
    by_contra! hn
    let g : Emb E F := (0,y)
    have ht : m.Near f g (2*(c*ρ)) := hd f g _ (by simpa [g,ev] using hn)
    have hr := mul_pos (by norm_num : (0:ℝ)<2) (mul_pos hc hp)
    have hs := (panel (F:=F) m.X).choose_spec.2 f g _ hr.le ht
    have hu : sizeOn m.X f ≤ m.amplification*(2*(c*ρ)) := by
      apply sizeOn_le (mul_pos m.amp_pos hr).le
      intro x hx
      simpa only [g,sub_zero,amplification] using hs x hx
    have he : m.amplification*(2*(c*ρ)) = m.κ*ρ/2 := by
      unfold c
      field_simp [m.amp_pos.ne']
      ring
    rw [he] at hu
    exact (half_lt_self (mul_pos m.kp hp)).not_ge (hf.lower.trans hu)
  by_cases hz : 0 < d
  · exact ⟨d,hz,c,hc,hh⟩
  rw [show d = 0 by omega] at hh
  refine ⟨1,by decide,c,hc,?_⟩
  intro ρ hp f hf y
  obtain ⟨u,hu⟩ := hh ρ hp f hf y
  refine ⟨fun _ => false,fun x hx => ?_⟩
  specialize hu _ (m.src.maps_word (List.ofFn fun _ : Fin 1 => false) hx)
  rw [show List.ofFn u = [] by simp,word_nil,Sim.unit_act] at hu
  exact hu

lemma split_bits (u : Bits n) (h : i+d = n) :
    List.ofFn u = List.ofFn (block u 0 i) ++ List.ofFn (block u i d) := by
  have he : block u 0 n = u := by
    ext j
    simp [block,letter]
  calc
    _ = frag u 0 n := by rw [frag,he]
    _ = frag u 0 (i+d) := by rw [h]
    _ = _ := by rw [frag_cat,Nat.zero_add];rfl

end World
end WeakEmbeddings
