import TwinFiltration.Charges

/-! The same one-input channel works for all partners, all maps and
all codomains. It is not sized using the other inputs' budgets. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

def Channel (p u : ℕ) (U K : Submodule ℤ X) :=
  K ≤ U ∧
  (∀ t < 16*u, ∀ x : X, p^t • x ∈ K → ∃ y ∈ U, p^t • x = p^t • y) ∧
  ∀ n, ∀ t ≤ 32*(u*2^n), 16*(u*2^n) ≤ t → ∀ x : X, p^t • x ∈ K →
    Series p u (2^n) t n U x

def cost (u q : ℕ) : ℝ := 1+(256+5600*(q:ℝ))*(u:ℝ)^2

lemma trivial_series {U : Submodule ℤ X} {u m t n : ℕ} (hu : 0 < u) (hm : 2^n = m)
    (h : depth p m U = ⊤) (ht : 16*(u*m) ≤ t) (x : X) :
    Series p u m t n U x := by
  have top : ∀ z : X, z ∈ depth p m U := fun z => by rw [h];exact mem_top
  refine ⟨?_,x,top x,rfl⟩
  intro i hi
  have h₀ := Nat.mul_le_mul_left u ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans hm.le)
  have hs : depth p m U ≤ strong p (u*m) t (12*(u*2^i)) U :=
    (depth_incr U (Nat.le_mul_of_pos_left m hu)).trans
      ((safe U (u*m)).trans (depth_incr _ (by omega)))
  exact ⟨_,rfl,Submodule.mem_sup_left (top _),hs (top _)⟩

variable [Finite X]

lemma low_separate (hp : p.Prime) (U : Submodule ℤ X) (N : ℕ) :
    ∃ K ≤ U, cod p K - cod p U ≤ (N:ℝ)^2 * cod p U ∧
      ∀ t < N, ∀ x : X, p^t • x ∈ K → ∃ y ∈ U, p^t • x = p^t • y := by
  induction N with
  | zero => exact ⟨U,le_rfl,by simp,by simp⟩
  | succ N ih =>
    let R := U ⊔ depth p N (⊥ : Submodule ℤ X)
    have hR : R ≤ depth p N U :=
      sup_le (fun _ h => U.nsmul_mem h _) (depth_mono bot_le _)
    obtain ⟨D,du,e,c⟩ := launch hp (le_refl U) le_sup_left hR le_sup_right
    obtain ⟨K,ku,hk,h⟩ := ih
    refine ⟨D ⊓ K,inf_le_left.trans du,?_,?_⟩
    · have a : dropP p U ≤ cod p U := by
        unfold dropP;exact sub_le_self _ (cod_nonneg _)
      have b := cod_nonneg (p:=p) U
      push_cast;linarith [cod_mod (p:=p) du ku,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg N),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) b]
    intro t ht x hx
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl|ht'
    · obtain ⟨a,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp (e hx.1)
      exact ⟨a,ha,by rw [smul_add,show p^t • z = 0 from hz,add_zero]⟩
    exact h t ht' x hx.2

theorem channel (hp : p.Prime) (hX : Primary p X) {u q : ℕ} (hu : 0 < u)
    (U : Submodule ℤ X) (c : cod p U ≤ (2:ℝ)^q) :
    ∃ K, Channel p u U K ∧ cod p K ≤ cost u q * cod p U := by
  obtain ⟨I,iu,ci,hi⟩ := collect_all hp U hu q
  obtain ⟨J,ju,cj,hj⟩ := low_separate hp U (16*u)
  refine ⟨I ⊓ J,⟨inf_le_left.trans iu,fun t ht x hx => hj t ht x hx.2,?_⟩,?_⟩
  · intro n t h₀ ht x hx
    rcases lt_or_ge n q with hn|hn
    · exact hi n hn t h₀ ht x hx.1
    apply trivial_series hu rfl _ ht
    refine top_depth_lt hp hX U (lt_of_le_of_lt c ?_)
    have b : (2:ℝ)^q ≤ ↑(2^n:ℕ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hn
    linarith
  have h := mul_nonneg (show 0 ≤ (q:ℝ)*u^2 by positivity)
    (cod_nonneg (p:=p) (depth p (2^q/2) U))
  unfold cost
  push_cast at cj
  linarith [cod_mod (p:=p) iu ju]

#print axioms channel

end
end TwinFiltration
