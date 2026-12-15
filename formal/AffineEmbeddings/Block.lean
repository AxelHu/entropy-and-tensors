import AffineEmbeddings.Orbit

/-! Form two equally scaled maps, with images distinguished by the given affine observation. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {A B : Type*} {φ : B → Sim E} {ψ : A → Sim F}
    {X : Set E} {Y : Set F} {f : Emb E F} {x y z : E}

lemma Sim.repeat_fixed {P : Sim E} (hP : Set.MapsTo P.act X X)
    (hz : P.act z = z) (n : ℕ) :
    ∃ R : Sim E, Set.MapsTo R.act X X ∧ R.r = P.r^n ∧ R.act z = z := by
  induction n with
  | zero => exact ⟨Sim.unit E,fun x hx => by simpa using hx,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨R,hR,hr,hz'⟩ := ih
    exact ⟨R.chain P,fun x hx => by rw [Sim.act_chain]; exact hR (hP hx),
      congrArg (· * P.r) hr |>.trans (pow_succ P.r n).symm,
      by rw [Sim.act_chain,hz,hz']⟩

lemma binary_block {P Q : Sim E} {b : ℝ} (hc : IsCompact X) (hz : z ∈ X)
    (hp : P.r < 1) (hb : 0 < b) (hP : Set.MapsTo P.act X X)
    (hQ : Set.MapsTo Q.act X X) (hfix : P.act z = z)
    (hne : ev f z ≠ ev f (Q.act z))
    {D : ℝ} (hd : 0 < D) (hD : ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ D)
    (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ P.r^n*Q.r < b ∧
      ∃ ϕ : Bool → Sim E, ∃ Z ⊆ X, Attr ϕ Z ∧ (∀ i, (ϕ i).r = P.r^n*Q.r) ∧
        ∃ x ∈ Z, ∃ y ∈ Z, ev f x ≠ ev f y := by
  let L := ‖f.1‖+1
  have hL : 0 < L := by unfold L; positivity
  have hq := Q.pos
  have hdist := dist_pos.mpr hne
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < min (min b 1/Q.r) (dist (ev f z) (ev f (Q.act z))/(L*D*(1+Q.r)))
      by positivity) hp
  let n := max k N
  have hn := (pow_le_pow_of_le_one P.pos.le hp.le (le_max_left k N)).trans_lt hk
  have hr := (lt_div_iff₀ hq).mp (lt_min_iff.mp hn).1
  have hs := (lt_div_iff₀ (show 0 < L*D*(1+Q.r) by positivity)).mp (lt_min_iff.mp hn).2
  obtain ⟨R,hR,hrr,hzr⟩ := Sim.repeat_fixed hP hfix n
  let ϕ := fun i : Bool => if i then Q.chain R else R.chain Q
  have hα : ∀ i, (ϕ i).r = P.r^n*Q.r := by
    intro i
    cases i <;> simp [ϕ,Sim.chain,hrr,mul_comm]
  have hm : ∀ i, Set.MapsTo (ϕ i).act X X := by
    intro i x hx
    cases i
    · simpa [ϕ] using hR (hQ hx)
    · simpa [ϕ] using hQ (hR hx)
  obtain ⟨Z,hZ,hattr⟩ := subattractor hc ⟨z,hz⟩
    (fun i => (hα i).trans_lt (lt_min_iff.mp hr).2) hm
  obtain ⟨x,hx⟩ := hattr.ne
  refine ⟨n,le_max_right _ _,(lt_min_iff.mp hr).1,ϕ,Z,hZ,hattr,hα,
    _,hattr.maps false hx,_,hattr.maps true hx,?_⟩
  simp only [ϕ, Bool.false_eq_true, ↓reduceIte, Sim.act_chain]
  intro he
  have h₁ := (op_upper f).lip (R.act z) (R.act (Q.act x))
  have h₂ := (op_upper f).lip (Q.act (R.act x)) (Q.act (R.act z))
  rw [R.dist_act,hrr,hzr,he] at h₁
  rw [Q.dist_act,R.dist_act,hrr,hzr] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (hD z hz _ (hQ (hZ hx)))
    (mul_nonneg hL.le (pow_pos P.pos n).le)
  have h₄ := mul_le_mul_of_nonneg_left (hD x (hZ hx) z hz)
    (mul_nonneg (mul_nonneg hL.le hq.le) (pow_pos P.pos n).le)
  change P.r^n * (L*D*(1+Q.r)) < _ at hs
  unfold L at *
  linarith [dist_triangle (ev f z) (ev f (Q.act (R.act x))) (ev f (Q.act z))]

end AffineEmbeddings
