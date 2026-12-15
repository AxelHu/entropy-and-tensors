import AffineEmbeddings.Labels

/-! Every normalized map has two different emitted words within a fixed number of bits. -/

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

def Branch (m : Model E F A) (d : ℕ) : Prop :=
  ∀ s : m.State, ∃ u v : Bits d, s.out u ≠ s.out v

lemma has_branch (m : Model E F A) [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    ∃ d : ℕ, 0 < d ∧ m.Branch d := by
  have h₀ := div_pos (mul_pos m.kp m.rp)
    (mul_pos m.amp_pos (div_pos m.dp m.bp))
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one h₀ m.alt
  let d := r+1
  have hd : m.α^d < m.κ*m.r/(m.amplification*(m.D/m.b)) :=
    (m.pow_antitone (Nat.le_succ r)).trans_lt hr
  refine ⟨d,Nat.succ_pos _,?_⟩
  intro s
  by_contra! hn
  let R := m.α^d / m.b * m.D
  let const : Emb E F := (0,s.anchor)
  have hnear (x : E) (hx : x ∈ m.X) : dist (ev s.emb x) (ev const x) ≤ R := by
    obtain ⟨u,y,hy,rfl⟩ := m.depth d hx
    obtain ⟨v,z,hz,he⟩ := m.depth d m.hz
    have h₁ := s.location (List.ofFn u) hy
    have h₂ := s.location (List.ofFn v) hz
    have hv : s.emit (List.ofFn v) = s.emit (List.ofFn u) := hn v u
    rw [hv,he] at h₂
    have hb := (s.radius_bounds (List.ofFn u)).2
    rw [List.length_ofFn] at hb
    rw [show ev const ((word m.φ (List.ofFn u)).act y) = ev s.emb m.z by simp [const,ev,State.anchor]]
    exact (h₁.close h₂ (s.cut _) m.dp.le m.dy).trans
      (mul_le_mul_of_nonneg_right hb m.dp.le)
  have hR : 0 < R := mul_pos (div_pos (m.apow _) m.bp) m.dp
  have hh := (panel (F:=F) m.X).choose_spec.2 s.emb const R hR.le hnear
  have hs : sizeOn m.X s.emb ≤ m.amplification*R := by
    apply sizeOn_le (mul_pos m.amp_pos hR).le
    intro x hx
    simpa only [const,sub_zero,amplification] using hh x hx
  have hle := (mul_le_mul_of_nonneg_left s.law.low m.kp.le).trans (s.law.lower.trans hs)
  apply (lt_div_iff₀ (mul_pos m.amp_pos (div_pos m.dp m.bp))).mp hd |>.not_ge
  apply hle.trans
  unfold R
  exact le_of_eq (by ring)

lemma Cut_equal {b : ℝ} {v v' a a' : List A} (hv : Cut m.ψ b v) (hv' : Cut m.ψ b v')
    (h : v++a = v'++a') : v = v' := by
  induction v generalizing b v' with
  | nil =>
    cases v' with
    | nil => rfl
    | cons j w => exact (hv'.1.not_ge hv).elim
  | cons i v ih =>
    cases v' with
    | nil => exact (hv.1.not_ge hv').elim
    | cons j w =>
      rw [List.cons_append,List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      exact congrArg _ (ih hv.2 hv'.2 h)

lemma split_bits (u : Bits n) (h : a+d = n) :
    List.ofFn u = List.ofFn (block u 0 a) ++ List.ofFn (block u a d) := by
  have he : block u 0 n = u := by
    ext i
    simp [block,letter]
  calc
    _ = frag u 0 n := by rw [frag,he]
    _ = frag u 0 (a+d) := by rw [h]
    _ = _ := by rw [frag_cat,Nat.zero_add];rfl

end Model
end AffineEmbeddings
