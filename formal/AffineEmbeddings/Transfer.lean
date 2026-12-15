import AffineEmbeddings.Recovery

/-! Every common-history member shares the same displacement to the required accuracy. -/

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
variable {L W : ℕ} {ε : ℝ} {I : Finset ℕ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {l l' : List Bool} {v' : List A} {r : m.State} {x : F} {c : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma delta_swap (a b c d : Emb E F) (y : E) :
    dist (delta a b y) (delta c d y) = dist (delta a c y) (delta b d y) := by
  rw [dist_eq_norm,dist_eq_norm]
  congr 1
  unfold delta
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma late (s : m.State) (hw : W+l.length ≤ T) :
    (word m.ψ (s.emit l)).r⁻¹ * (m.unit T/4) ≤ m.unit W/(4*m.b) := by
  rw [inv_mul_le_iff₀ (word m.ψ (s.emit l)).pos]
  apply le_trans _ (mul_le_mul_of_nonneg_right (s.scale l).1
    (div_pos (m.unit_pos W) (mul_pos (by norm_num) m.bp)).le)
  apply (div_le_div_of_nonneg_right (m.unit_anti hw) (by norm_num : (0:ℝ)≤4)).trans
  rw [unit_shift]
  have hb := m.bp
  exact le_of_eq (by field_simp)

lemma Plan.transfer (h : m.Plan K L R W δ ε)
    (ht : W+l.length ≤ T) (hh : r.emit l = s.emit l)
    (ho : Osc m.X r.emb s.emb (m.unit T/4))
    (hv : (word m.ψ v').r = (word m.ψ (s.emit l)).r)
    (hu : Turns (word m.ψ v') (word m.ψ (s.emit l)) (L*δ))
    (l' : List Bool) {y : E} (hy : y ∈ m.X) :
    dist (delta (m.through l' v' r.emb) (r.step l).emb y)
      (delta (m.through l' v' s.emb) (s.step l).emb y) ≤ ε := by
  have hm : ‖delta (r.step l).emb (s.step l).emb y‖ ≤ m.D := by
    rw [norm_delta]
    exact m.dy _ ((r.step l).law.fits _ hy) _ ((s.step l).law.fits _ hy)
  rw [delta_swap]
  simp only [State.step_emb,hh,through,delta_push] at hm ⊢
  apply (turn_estimate hv hu _ _).trans
  apply le_trans _ h.pool
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (ho _ (m.src.maps_word l' hy) _ (m.src.maps_word l hy))
      (inv_pos.mpr (word m.ψ (s.emit l)).pos).le).trans (late s ht))
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (Nat.cast_nonneg L) h.angle.le))

lemma Plan.reuse (h : m.Plan K L R W δ ε)
    (ht : W+l.length ≤ T) (hh : r.emit l = s.emit l)
    (ho : Osc m.X r.emb s.emb (m.unit T/4))
    (hr : Record s l K 0 c δ ε x) (hc : c ≤ L) :
    ∃ f : m.State, f.size = (r.step l).size ∧
      ∀ y ∈ m.X, dist (delta f.emb (r.step l).emb y) x ≤ m.unit (4*K)/64 := by
  obtain ⟨hn,l',q,hl,_,hv,hu,he⟩ := hr
  have hm : (c:ℝ) ≤ L := Nat.cast_le.mpr hc
  have hd (y : E) (hy : y ∈ m.X) :
      dist (delta (m.through l' q r.emb) (r.step l).emb y) x ≤ m.unit (4*K)/64 := by
    have ha := h.transfer ht hh ho hv
      (hu.mono (mul_le_mul_of_nonneg_right hm h.angle.le)) l' hy
    apply (dist_triangle _ _ _).trans ((add_le_add ha (he y hy)).trans _)
    rw [add_comm]
    exact (add_le_add (mul_le_mul_of_nonneg_right hm h.eps.le) le_rfl).trans h.fine
  have hclose : m.Near (m.through l' q r.emb) (r.step l).emb m.g := by
    intro y hy
    rw [← norm_delta]
    apply (norm_le_norm_add_norm_sub x _).trans
    have hsmall := m.unit_anti (show 0 ≤ 4*K by omega)
    rw [show m.unit 0 = m.g/8 by simp [unit]] at hsmall
    have hbound := hn.trans ((mul_le_mul_of_nonneg_right hm (m.swing_pos K).le).trans h.gap)
    rw [← dist_eq_norm,dist_comm]
    linarith only [hsmall,hbound,hd y hy,m.gp]
  rw [← hh] at hv
  exact ⟨⟨_,_,r.repair hl hv hclose⟩,rfl,hd⟩

end Model
end AffineEmbeddings
