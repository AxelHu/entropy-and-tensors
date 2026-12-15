import AffineEmbeddings.Schedule

/-! Composition and stability for the rotating frame and the protected source prefix. -/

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

lemma word_U_back (ψ : A → Sim F) (a b : List A) (x : F) :
    (word ψ (a++b)).U.symm x = (word ψ b).U.symm ((word ψ a).U.symm x) := by
  apply (word ψ (a++b)).U.injective
  rw [LinearIsometryEquiv.apply_symm_apply,word_U_cat,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]

lemma no_turn (q : Sim F) : Turns q q 0 := by intro x; simp

lemma Turns.mono {a b : Sim F} {r e : ℝ} (ht : Turns a b r) (h : r ≤ e) :
    Turns a b e :=
  fun x => (ht x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))

lemma Turns.cat {ψ : A → Sim F} {a b c d : List A} {r e : ℝ}
    (ht : Turns (word ψ a) (word ψ b) r)
    (ht' : Turns (word ψ c) (word ψ d) e) :
    Turns (word ψ (a++c)) (word ψ (b++d)) (r+e) := by
  intro x
  rw [word_U_back,word_U_back,add_mul]
  exact (dist_triangle _ ((word ψ c).U.symm ((word ψ b).U.symm x)) _).trans
    (add_le_add (by rw [(word ψ c).U.symm.isometry.dist_eq]; exact ht x)
      (by simpa only [LinearIsometryEquiv.norm_map] using ht' ((word ψ b).U.symm x)))

def unwind (q : Sim F) (x : F) : F := q.r⁻¹ • q.U.symm x

lemma norm_unwind (q : Sim F) (x : F) : ‖unwind q x‖ = q.r⁻¹ * ‖x‖ := by
  rw [unwind,norm_smul_of_nonneg (inv_pos.mpr q.pos).le,LinearIsometryEquiv.norm_map]

lemma turn_estimate {q q' : Sim F} (hr : q'.r = q.r) (ht : Turns q' q δ) (x y : F) :
    dist (unwind q' x) (unwind q y) ≤ q.r⁻¹ * dist x y + δ * ‖unwind q y‖ := by
  refine (dist_triangle _ (unwind q' y) _).trans (add_le_add ?_ ?_)
  · rw [unwind,unwind,hr,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr q.pos).le,
      q'.U.symm.isometry.dist_eq]
  rw [norm_unwind,unwind,unwind,hr,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr q.pos).le,
    mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (ht _) (inv_pos.mpr q.pos).le

def aligned (R : ℕ) (l l' : List Bool) : Prop :=
  ∃ a b c : List Bool, a.length = R ∧ l = a++b ∧ l' = a++c

lemma aligned.refl {l : List Bool} (h : R ≤ l.length) : aligned R l l := by
  refine ⟨l.take R,l.drop R,l.drop R,?_,(List.take_append_drop _ _).symm,
    (List.take_append_drop _ _).symm⟩
  simp [min_eq_left h]

lemma aligned.extend {l : List Bool} (h : R ≤ l.length) (b c : List Bool) :
    aligned R (l++b) (l++c) := by
  obtain ⟨a,b',_,ha,hb,_⟩ := aligned.refl h
  exact ⟨a,b'++b,b'++c,ha,by rw [hb,List.append_assoc],by rw [hb,List.append_assoc]⟩

lemma aligned.dist (m : Model E F A) {l l' : List Bool} (h : aligned R l l')
    {x y : E} (hx : x ∈ m.X) (hy : y ∈ m.X) :
    dist ((word m.φ l).act x) ((word m.φ l').act y) ≤ m.α^R*m.D := by
  obtain ⟨a,b,c,ha,rfl,rfl⟩ := h
  rw [word_act_cat,word_act_cat,Sim.dist_act,m.word_ratio,ha]
  exact mul_le_mul_of_nonneg_left
    (m.dx _ (m.src.maps_word b hx) _ (m.src.maps_word c hy)) (m.apow _).le

end Model
end AffineEmbeddings
