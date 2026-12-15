import ExteriorSieve.Fibres
import Mathlib.Tactic.Ring

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

abbrev Bil (K W : Type) [Field K] [AddCommGroup W] [Module K W] :=
  W →ₗ[K] Dual K W

def permitted (D : Bil K W) (U : Submodule K (Dual K W)) {n : ℕ}
    (x : Fin n → W) : Prop :=
  (∀ i, x i ∈ U.dualCoannihilator) ∧ ∀ i j, D (x i) (x j) = 0

def grow (U : Submodule K (Dual K W)) (z : Dual K W) :=
  U ⊔ Submodule.span K {z}

lemma tail_permitted {D : Bil K W} {U : Submodule K (Dual K W)} {n : ℕ}
    {x : Fin (n+1) → W} (h : permitted D U x) :
    permitted D (grow U (D (x 0))) (fun i => x i.succ) := by
  refine ⟨fun i => ?_,fun i j => h.2 _ _⟩
  rw [Submodule.mem_dualCoannihilator]
  intro f hf
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [LinearMap.add_apply,LinearMap.smul_apply,
    (Submodule.mem_dualCoannihilator _).mp (h.1 i.succ) a ha,h.2,smul_zero,add_zero]

private lemma next_bound (M Q n t : ℕ) :
    M * (M^n * ((n+1)*Q)^(t+1)) + (M * Q) * (M^n * ((n+1)*Q)^t) ≤
    M^(n+1) * ((n+2)*Q)^(t+1) := by
  rw [show M * (M^n * ((n+1)*Q)^(t+1)) + (M * Q) * (M^n * ((n+1)*Q)^t) =
    M^(n+1) * (((n+1)*Q)^t * ((n+2)*Q)) by ring, pow_succ ((n+2)*Q)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (by omega)) _))

variable [FiniteDimensional K W] [Finite K] [Finite W]

omit [FiniteDimensional K W] [Finite K] in
lemma rows_small (D : Bil K W) (U : Submodule K (Dual K W)) (n : ℕ) :
    Nat.card {x : Fin n → W // permitted D U x} ≤ Nat.card U.dualCoannihilator ^ n := by
  let f : {x : Fin n → W // permitted D U x} → Fin n → U.dualCoannihilator :=
    fun x i => ⟨x.val i,x.property.1 i⟩
  have h : Nat.card (Fin n → U.dualCoannihilator) = Nat.card U.dualCoannihilator ^ n := by
    rw [Nat.card_fun,Nat.card_fin]
  rw [←h]
  apply Nat.card_le_card_of_injective f
  intro x y e
  exact Subtype.ext (funext fun i => congrArg (fun z : U.dualCoannihilator => z.val)
    (congrFun e i))

lemma row_count (D : Bil K W) (s : ℕ) (hs : 2*s ≤ finrank K D.range)
    (n t : ℕ) (U : Submodule K (Dual K W)) (ht : s ≤ finrank K U + t) :
    Nat.card {x : Fin n → W // permitted D U x} ≤
      (Nat.card K ^ (finrank K W - s))^n * ((n+1)*Nat.card K^s)^t := by
  let q := Nat.card K
  let M := q ^ (finrank K W - s)
  have hq : 0 < q := Nat.card_pos
  have sw : s ≤ finrank K W := le_trans (by omega) D.finrank_range_le
  have eq : Nat.card W = M * q^s := by
    rw [Module.natCard_eq_pow_finrank (K := K)]
    unfold M q
    rw [←pow_add,Nat.sub_add_cancel sw]
  induction n generalizing U t with
  | zero =>
    apply (rows_small D U 0).trans
    rw [pow_zero,pow_zero,one_mul]
    exact Nat.succ_le_of_lt (pow_pos (Nat.mul_pos (by decide) (pow_pos hq _)) _)
  | succ n ih =>
    by_cases hu : s ≤ finrank K U
    · have ba : Nat.card U.dualCoannihilator ≤ M := by
        have e := Subspace.finrank_add_finrank_dualCoannihilator_eq U
        rw [Module.natCard_eq_pow_finrank (K := K)]
        exact Nat.pow_le_pow_right hq (by omega)
      exact ((rows_small D U _).trans (Nat.pow_le_pow_left ba _)).trans
        (Nat.le_mul_of_pos_right _ (pow_pos (Nat.mul_pos (by omega) (pow_pos hq _)) _))
    obtain _ | t := t
    · omega
    have lc : Nat.card (U.comap D) ≤ M := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hq s)
      rw [←eq]
      exact comap_card _ _ (by omega)
    have ih₂ (z : W) (hz : D z ∉ U) := ih t (grow U (D z)) (by
      have inc : U < grow U (D z) := by
        refine lt_of_le_not_ge le_sup_left (fun h => hz ?_)
        have l : Submodule.span K {D z} ≤ grow U (D z) := le_sup_right
        exact h (l (Submodule.subset_span (Set.mem_singleton _)))
      have := Submodule.finrank_lt_finrank_of_lt inc
      omega)
    have hh (x : Fin (n+1) → W) (hx : permitted D U x) :
        (D (x 0) ∈ U → permitted D U (fun i => x i.succ)) ∧
        (D (x 0) ∉ U → permitted D (grow U (D (x 0))) (fun i => x i.succ)) :=
      ⟨fun _ => ⟨fun _ => hx.1 _,fun _ _ => hx.2 _ _⟩,fun _ => tail_permitted hx⟩
    apply (split_card (permitted D U) (fun z => D z ∈ U) (permitted D U)
      (fun z => permitted D (grow U (D z))) hh (ih (t+1) U ht) ih₂).trans
    rw [eq]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ lc) _).trans
      (next_bound M (q^s) n t)

/-- For rank at least twice s, after scaling out the unrestricted count
the loss is at least s(n-s) field digits up to a polynomial factor. -/
lemma isotropic_count (D : Bil K W) (s : ℕ) (hs : 2*s ≤ finrank K D.range)
    (n : ℕ) :
    Nat.card {x : Fin n → W // ∀ i j, D (x i) (x j) = 0} * Nat.card K^(s*n) ≤
      Nat.card (Fin n → W) * ((n+1)*Nat.card K^s)^s := by
  have hrow := row_count D s hs n s ⊥ (by omega)
  have e : (fun x : Fin n → W => permitted D ⊥ x) = fun x => ∀ i j, D (x i) (x j) = 0 := by
    funext x
    simp [permitted]
  rw [e] at hrow
  apply (Nat.mul_le_mul_right _ hrow).trans
  have sw : s ≤ finrank K W := le_trans (by omega) D.finrank_range_le
  rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K) (V := W),mul_right_comm,
    pow_mul,←mul_pow,←pow_add,Nat.sub_add_cancel sw]

end ExteriorSieve
end
