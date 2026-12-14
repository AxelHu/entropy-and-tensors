import LayerPacking.Generators
import LayerPacking.PairRank

/-! Cost of a common kernel on fixed lists of lifts. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite W] [IsAddCyclic W]

lemma cyclic_cut (hp : p.Prime) (U : Submodule ℤ X) (f : X →ₗ[ℤ] W) {n : ℕ}
    (h : ∀ x ∈ U, p^n • f x = 0) : cod p (U ⊓ f.ker) ≤ cod p U + n := by
  classical
  letI := Fintype.ofFinite W
  let S := {w : W // p^n • w = 0}
  have hc : Nat.card S ≤ p^n := by
    unfold S
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact IsAddCyclic.card_nsmul_eq_zero_le (pow_pos hp.pos _)
  have hs : Nat.card (U.map f) ≤ p^n := by
    have hh (v : U.map f) : p^n • v.val = 0 := by
      obtain ⟨v,x,hx,rfl⟩ := v
      exact h _ hx
    exact (Nat.card_le_card_of_injective (fun v : U.map f => (⟨v.val,hh v⟩ : S))
      (by intro v w e; exact Subtype.ext (congrArg (fun y : S => y.val) e))).trans hc
  have hv : vol (U.map f) ≤ n * Real.log p := by
    rw [vol,← Real.log_pow,← Nat.cast_pow]
    exact Real.log_le_log (pos _) (by exact_mod_cast hs)
  rw [cod,cod,← sub_le_iff_le_add',← sub_div]
  rw [div_le_iff₀ (lg_pos hp)]
  linarith [BiasCompression.restrict f U]

lemma list_cut (hp : p.Prime) (U : Submodule ℤ X) {ι : Type*} (f : ι → X →ₗ[ℤ] W)
    (S : Finset ι) {n : ℕ} (h : ∀ i ∈ S, ∀ x ∈ U, p^n • f i x = 0) :
    ∃ K : Submodule ℤ X, K ≤ U ∧ cod p K ≤ cod p U + n*S.card ∧
      ∀ i ∈ S, ∀ x ∈ K, f i x = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,by simp,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨K,hK,c,e⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨K ⊓ (f i).ker,inf_le_left.trans hK,?_,?_⟩
    · have hh := cyclic_cut hp K (f i) (n:=n) (fun x hx => h _ (Finset.mem_insert_self i S) _ (hK hx))
      rw [Finset.card_insert_of_notMem hi];push_cast;linarith
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl|h'
      · exact hx.2
      · exact e _ h' _ hx.1

lemma pairs_cut (hp : p.Prime) (U : Submodule ℤ X) (T : X →ₗ[ℤ] Pair Y Z W)
    (S : Finset Y) (R : Finset Z) {n : ℕ}
    (h : ∀ x ∈ U, ∀ y ∈ S, ∀ z ∈ R, p^n • T x y z = 0) :
    ∃ K : Submodule ℤ X, cod p K ≤ cod p U + n * (S.card:ℝ)*R.card ∧
      ∀ x ∈ K, ∀ y ∈ span ℤ (S:Set Y), ∀ z ∈ span ℤ (R:Set Z), T x y z = 0 := by
  let f (q : Y × Z) := ((rotate T q.2).flip q.1)
  obtain ⟨K,_,c,e⟩ := list_cut hp U f (S ×ˢ R) (n:=n)
    (fun _ hq x hx => h _ hx _ (Finset.mem_product.mp hq).1 _ (Finset.mem_product.mp hq).2)
  refine ⟨K,?_,?_⟩
  · rw [Finset.card_product,Nat.cast_mul,← mul_assoc] at c
    exact c
  · intro x hx y hy z hz
    have h₁ : span ℤ (S:Set Y) ≤ (vanish W (span ℤ (R:Set Z))).comap (T x) := by
      refine span_le.mpr fun a ha => ?_
      have h₂ : span ℤ (R:Set Z) ≤ (T x a).ker := span_le.mpr
        fun b hb => e (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩) _ hx
      exact fun _ hb => h₂ hb
    exact (show ∀ b ∈ span ℤ (R:Set Z), T x y b = 0 from h₁ hy) _ hz

end
end LayerPacking
