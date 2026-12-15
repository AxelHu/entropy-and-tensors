import AffineEmbeddings.Signals

/-! Testing a refined label with a fixed number of possible guards. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}

lemma gain_scale (m : Model E F A) (a : ℕ) (hK : 0 < K) :
    2 * ((m.α^a / m.b) * (2 * (2*m.unit (4*K)))) ≤ m.g*m.α^(a+2*K) := by
  have ha : m.α^(2*K) ≤ m.b :=
    (m.pow_antitone (show 1 ≤ 2*K by omega)).trans (by simpa using m.ab.le)
  rw [unit,show 4*K = 2*K+2*K by omega,pow_add,pow_add]
  have hp := m.bp
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg (mul_nonneg m.gp.le
    (m.apow a).le) (m.apow (2*K)).le)]

lemma guard_bill (p : m.Palette δ) (s : m.State) (u : Bits n)
    (hd : m.Tests d) (hK : 0 < K) (l : List Bool) (hl : d+l.length = a) :
    reveal univ (label p s (a+K)) (label p s (a+2*K)) u ≤
    ∑ j : Bits d, volume p s u a K (List.ofFn j ++ l) := by
  let suffix := fun j : Bits d => List.ofFn j ++ l
  apply mesh_cube (choices_ne p s (a+K) u) (fun j => effect s u (suffix j))
    (label p s (a+2*K)) (signal_pos m K).le
  intro v hv w hw he
  have heq := (mem_choices.mp hv).trans (mem_choices.mp hw).symm
  obtain ⟨hb,hp,_⟩ := label_data heq
  refine label_same hb hp
    ((hd _ _ _ ?_).mono (m.gain_scale a hK))
  intro j
  refine ⟨(word m.φ l).act m.z,m.src.maps_word l m.hz,?_⟩
  rw [← word_act_cat,dist_effect s u v w (suffix j)]
  have hb' : (s.follow u (suffix j)).r ≤ m.α^a/m.b := by
    have h := ((s.fin u).scale (suffix j)).2
    rwa [show (suffix j).length = a by simp [suffix,hl]] at h
  exact mul_le_mul hb' (he j) dist_nonneg (div_pos (m.apow _) m.bp).le

lemma guard_av (p : m.Palette δ) (s : m.State) (n : ℕ)
    (hd : m.Tests d) (hK : 0 < K) (l : List Bool) (hl : d+l.length = a) :
    load p s n (a+2*K) - load p s n (a+K) ≤
      (2:ℝ)^d * av (univ : Finset (Bits n)) (fun u =>
        av (univ : Finset (Bits d)) (fun j => volume p s u a K (List.ofFn j ++ l))) := by
  apply (entropy_diff_le_reveal univ_nonempty _ _).trans
  rw [← av_mul]
  apply av_le
  intro u _
  apply (guard_bill p s u hd hK l hl).trans
  rw [av,bits_card,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (show (2:ℝ)^d ≠ 0 by positivity)]

end Model
end AffineEmbeddings
