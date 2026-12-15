import SteinerMatching.Linear

/-! Three-stage linear optimization and its first-order test. -/
noncomputable section
namespace SteinerMatching
namespace Poly
variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
variable (P : Poly I E) (f g h : E →ₗ[ℝ] ℝ)

def cap (a : ℝ) : Poly (Option I) E where
  f := fun i => Option.elim i (-f) P.f
  b := fun i => Option.elim i (-a) P.b

omit [Fintype I] in
lemma capped (a : ℝ) (x : E) : (P.cap f a).Feasible x ↔ P.Feasible x ∧ f x ≤ a := by
  simp [Feasible,cap,Option.forall]
  tauto

structure Best (x : E) : Prop where
  ok : P.Feasible x
  first : ∀ y, P.Feasible y → f x ≤ f y
  second : ∀ y, P.Feasible y → f y ≤ f x → g x ≤ g y
  third : ∀ y, P.Feasible y → f y ≤ f x → g y ≤ g x → h x ≤ h y

lemma best {a b c : ℝ} (ha : ∀ x, P.Feasible x → a ≤ f x)
    (hb : ∀ x, P.Feasible x → b ≤ g x) (hc : ∀ x, P.Feasible x → c ≤ h x)
    {u : E} (hu : P.Feasible u) : ∃ x, P.Best f g h x := by
  obtain ⟨x,hx,h₁⟩ := P.minimum f ha hu
  let Q := P.cap f (f x)
  have hx' : Q.Feasible x := (P.capped _ _ _).mpr ⟨hx,le_rfl⟩
  obtain ⟨y,hy,h₂⟩ := Q.minimum g (fun v hv => hb v ((P.capped _ _ _).mp hv).1) hx'
  have hy' := (Q.capped g (g y) y).mpr ⟨hy,le_rfl⟩
  obtain ⟨z,hz,h₃⟩ := (Q.cap g (g y)).minimum h
    (fun v hv => hc v ((P.capped _ _ _).mp ((Q.capped _ _ _).mp hv).1).1) hy'
  obtain ⟨hQz,hg⟩ := (Q.capped _ _ _).mp hz
  obtain ⟨hPz,hf⟩ := (P.capped _ _ _).mp hQz
  exact ⟨z,hPz,(fun v hv => hf.trans (h₁ v hv)),
    (fun v hv hf' => hg.trans (h₂ v ((P.capped _ _ _).mpr ⟨hv,hf'.trans hf⟩))),
    (fun v hv hf' hg' => h₃ v ((Q.capped _ _ _).mpr
      ⟨(P.capped _ _ _).mpr ⟨hv,hf'.trans hf⟩,hg'.trans hg⟩))⟩

variable {P f g h}
lemma Best.test {x v : E} (a : P.Best f g h x) (hv : P.Preserves x v) :
    0 ≤ f v ∧ (f v ≤ 0 → 0 ≤ g v ∧ (g v ≤ 0 → 0 ≤ h v)) := by
  obtain ⟨t,ht,he⟩ := P.small a.ok hv
  have ht' (l : E →ₗ[ℝ] ℝ) : l x ≤ l (x+t • v) ↔ 0 ≤ l v := by
    rw [map_add,map_smul,smul_eq_mul,le_add_iff_nonneg_right]
    exact mul_nonneg_iff_of_pos_left ht
  have ht'' (l : E →ₗ[ℝ] ℝ) (hl : l v ≤ 0) : l (x+t • v) ≤ l x := by
    rw [map_add,map_smul,smul_eq_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hl)
  refine ⟨(ht' f).mp (a.first _ he),fun hf => ?_⟩
  exact ⟨(ht' g).mp (a.second _ he (ht'' f hf)),
    fun hg => (ht' h).mp (a.third _ he (ht'' f hf) (ht'' g hg))⟩

end Poly
end SteinerMatching
