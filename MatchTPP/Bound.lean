import MatchTPP.Width
import MatchTPP.Nil
import MatchTPP.Coordinates
import Mathlib.Algebra.Field.ZMod

/-! The matching bound. The column's diagonal target need not be zero. -/
noncomputable section
namespace MatchTPP
open Multiplicative
variable {p : ℕ} [Fact p.Prime]
variable {J I κ W : Type*} [Fintype J] [Fintype I] [Fintype κ] [AddCommGroup W]

lemma independent (f : I → I → W) (h : ∀ i j, f i j = f j j ↔ i = j) :
    LinearIndependent (ZMod p)
      (fun i j => (AddMonoidAlgebra.single (f i j) 1 : Alg p W)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c e j
  have h1 := congrFun e j
  rw [Finset.sum_apply] at h1
  have h2 := congrArg (fun u : Alg p W => u.coeff (f j j)) h1
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finset_sum_apply,Pi.smul_apply,
    Pi.zero_apply,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at h2
  rw [Finset.sum_eq_single j] at h2
  · change (c j • (AddMonoidAlgebra.single (f j j) 1 : Alg p W)) (f j j) = 0 at h2
    rw [AddMonoidAlgebra.smul_apply,AddMonoidAlgebra.single_apply,if_pos rfl,smul_eq_mul,
      mul_one] at h2
    exact h2
  · intro i _ ne
    change (c i • (AddMonoidAlgebra.single (f i j) 1 : Alg p W)) (f j j) = 0
    rw [AddMonoidAlgebra.smul_apply, AddMonoidAlgebra.single_apply,if_neg (mt (h _ _).mp ne),
      smul_zero]
  · simp

omit [Fintype I] [Fintype κ] in
lemma vanish {R : Type*} [CommRing R] (B : Ideal R) (d : κ → I → R)
    (h : ∀ t i, d t i ∈ B) (s : Multiset κ) (i : I) :
    mon d s i ∈ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [mon,Ideal.one_eq_top]
  | @cons t s ih =>
    rw [Multiset.card_cons,pow_succ']
    simpa only [mon,Multiset.map_cons,Multiset.prod_cons,Pi.mul_apply]
      using Ideal.mul_mem_mul (h t i) ih

theorem matching_bound (p : ℕ) [Fact p.Prime] (g : J → W) (a : J → ℕ)
    (order : ∀ j, (p^(a j)) • g j = 0)
    (gen : ∀ x : W, ∃ r : J → ℕ, ∑ t, r t • g t = x)
    {r : I → κ → ℕ} {c : I → κ → W} (h : Matching (dotN κ W) r c) :
    Fintype.card I ≤ (Fintype.card κ + ∑ j, (p^a j-1)).choose (∑ j, (p^a j-1)) := by
  letI : CharP (Alg p W) p := charP
  let δ := AddMonoidAlgebra.of (ZMod p) W
  let d := fun (t : κ) (i : I) => δ (ofAdd (c i t)) - 1
  let D := ∑ j, (p^a j-1)
  obtain ⟨B,hb,nil⟩ := augmentation (p:=p) δ g a order gen
  have hv (s : Multiset κ) (hs : D < s.card) : mon d s = 0 := by
    have hn : B ^ s.card = 0 := pow_eq_zero_of_le hs nil
    ext i : 1
    have hm := vanish B d (fun t i => hb _) s i
    rwa [hn,Ideal.zero_eq_bot,Ideal.mem_bot] at hm
  apply width (F:=ZMod p) d D hv r
  have e : (fun i => ∏ t, (d t + 1)^r i t) =
      (fun i j => (AddMonoidAlgebra.single (dotN κ W (r i) (c j)) 1 : Alg p W)) := by
    funext i j
    change (∏ t, (d t + 1)^r i t) j = δ (ofAdd (dotN κ W (r i) (c j)))
    simp only [Finset.prod_apply,Pi.pow_apply,Pi.add_apply,d,Pi.one_apply,
      sub_add_cancel,eval,ofAdd_sum,map_prod,ofAdd_nsmul,map_pow]
  rw [e]
  exact independent (fun i j => dotN κ W (r i) (c j)) h

end MatchTPP
