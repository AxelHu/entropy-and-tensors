import TwinFiltration.Approximation

/-! At the terminal scale an order cutoff is only needed modulo
the short subgroup. The full tower costs one rank charge per scale. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

structure Series (p u m t n : ℕ) (U : Submodule ℤ X) (x : X) : Prop where
  levels : ∀ i ≤ n, ∃ y, Wide p u m t (2^i) U x y
  ceiling : ∃ h ∈ depth p m U, p^(32*(u*m)) • x = p^(32*(u*m)) • h

lemma ceiling_cut [Finite X] (hp : p.Prime) (U : Submodule ℤ X) {u : ℕ} (hu : 0 < u) (m : ℕ) :
    ∃ K ≤ U, cod p K - cod p U ≤ (32*(u*m) : ℕ) * dropP p (depth p m U) ∧
      ∀ t ≤ 32*(u*m), ∀ x : X, p^t • x ∈ K →
        ∃ h ∈ depth p m U, p^(32*(u*m)) • x = p^(32*(u*m)) • h := by
  have mu : m ≤ u*m := Nat.le_mul_of_pos_left m hu
  let A := depth p m U
  let R := A ⊔ depth p (32*(u*m)) ⊥
  have ua : U ≤ A := fun _ hx => U.nsmul_mem hx _
  have ar : A ≤ R := le_sup_left
  have hr : R ≤ depth p (32*(u*m)) U := sup_le (depth_incr U (by omega)) (depth_mono bot_le _)
  obtain ⟨K,hk,e,c⟩ := launch hp ua ar hr le_sup_right
  refine ⟨K,hk,c,?_⟩
  intro t ht x hx
  obtain ⟨h,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp (e (depth_incr K ht hx))
  exact ⟨h,ha,by rw [smul_add,show p^(32*(u*m)) • z = 0 from hz,add_zero]⟩

lemma levels [Finite X] (hp : p.Prime) (U : Submodule ℤ X) {u : ℕ} (hu : 0 < u) (m n : ℕ) (hn : 2^n ≤ m) :
    ∃ K ≤ U, cod p K - cod p U ≤ 2700 * ((n:ℝ)+1) * (u:ℝ)^2 * m * dropP p (depth p m U) ∧
      ∀ t ≤ 32*(u*m), 16*(u*m) ≤ t → ∀ x : X, p^t • x ∈ K →
        ∀ i ≤ n, ∃ y, Wide p u m t (2^i) U x y := by
  induction n with
  | zero =>
    obtain ⟨K,hk,c,h⟩ := one_scale hp U hu (by decide) hn
    refine ⟨K,hk,by simpa using c,?_⟩
    intro t ht lt x hx i hi
    rw [show i=0 by omega];exact h t ht lt x hx
  | succ n ih =>
    obtain ⟨D,hd,cD,d⟩ := ih ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans hn)
    obtain ⟨K,hk,cK,h⟩ := one_scale hp U hu (by positivity) hn
    refine ⟨D ⊓ K,inf_le_left.trans hd,?_,?_⟩
    · push_cast;linarith [cod_mod (p:=p) hd hk]
    intro t ht lt x hx i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|h'
    · exact h t ht lt x hx.2
    · exact d t ht lt x hx.1 i (Nat.le_of_lt_succ h')

lemma tower_cut [Finite X] (hp : p.Prime) (U : Submodule ℤ X) {u m n : ℕ} (hu : 0 < u) (hn : 2^n = m) :
    ∃ K ≤ U, cod p K - cod p U ≤ 2800 * ((n:ℝ)+1) * (u:ℝ)^2 * m * dropP p (depth p m U) ∧
      ∀ t ≤ 32*(u*m), 16*(u*m) ≤ t → ∀ x : X, p^t • x ∈ K → Series p u m t n U x := by
  obtain ⟨D,hd,cD,d⟩ := levels hp U hu m n hn.le
  obtain ⟨K,hk,cK,h⟩ := ceiling_cut hp U hu m
  refine ⟨D ⊓ K,inf_le_left.trans hd,?_,fun t ht lt x hx =>
    ⟨d t ht lt x hx.1,h t ht x hx.2⟩⟩
  push_cast at cK
  have a := drop_nonneg (p:=p) (depth p m U)
  have up : (1:ℝ) ≤ u := by exact_mod_cast hu
  have b : 0 ≤ (u:ℝ)^2 * m * dropP p (depth p m U) := by positivity
  have h := mul_le_mul_of_nonneg_right (show (u:ℝ) ≤ (u:ℝ)^2 by nlinarith)
    (show 0 ≤ (m:ℝ)*dropP p (depth p m U) by positivity)
  linarith [cod_mod (p:=p) hd hk,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) b]

/- Trilinear specialization with the unit width displayed directly. -/
structure Approx (p m t e : ℕ) (U : Submodule ℤ X) (x y : X) : Prop where
  agree : p^t • (p^(offset e) • x) = p^t • y
  hi : y ∈ high p m (32*e) U
  low : y ∈ strong p m t (12*e) U

structure Tower (p m t n : ℕ) (U : Submodule ℤ X) (x : X) : Prop where
  levels : ∀ i ≤ n, ∃ y, Approx p m t (2^i) U x y
  ceiling : ∃ h ∈ depth p m U, p^(32*m) • x = p^(32*m) • h

lemma trilinear_series {m t n : ℕ} {U : Submodule ℤ X} {x : X}
    (h : Series p 1 m t n U x) : Tower p m t n U x := by
  refine ⟨?_,by simpa only [one_mul] using h.ceiling⟩
  intro i hi
  obtain ⟨a,h⟩ := h.levels i hi
  exact ⟨a,h.agree,by simpa only [one_mul] using h.hi,by simpa only [one_mul] using h.low⟩

end
end TwinFiltration
