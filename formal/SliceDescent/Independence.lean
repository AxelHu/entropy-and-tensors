import SliceDescent.Carry
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.PowerBasis

/-! Extending a list of p-independent elements by one purely inseparable
generator, without any rational function field hypothesis. -/
namespace SliceDescent.Prime
open Finset ZeroSums
noncomputable section
variable {p r : ℕ} [Fact p.Prime]
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [CharP K p]

lemma new_powers (E : IntermediateField F K) (y : K) (hy : y ∉ E) (he : y^p ∈ E) :
    LinearIndependent E (fun i : ZMod p => y^i.val) := by
  let a : E := ⟨y^p,he⟩
  have irr := X_pow_sub_C_irreducible_of_prime (Fact.out : p.Prime) (a:=a) (by
    intro b hb
    have h : frobenius K p (algebraMap E K b) = frobenius K p y := by
      rw [frobenius_def,← map_pow,hb]
      rfl
    exact hy ((frobenius_inj K p h) ▸ b.property))
  have deg : (minpoly E y).natDegree = p := by
    have h := minpoly.eq_of_irreducible_of_monic (x:=y) irr (by
      rw [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
      exact sub_self _)
      (Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero)
    rw [← h,Polynomial.natDegree_X_pow_sub_C]
  let f : ZMod p → Fin (minpoly E y).natDegree := fun a => ⟨a.val, by rw [deg]; exact a.val_lt⟩
  exact (linearIndependent_pow (K:=E) y).comp f
    (fun _ _ h => ZMod.val_injective p (congrArg Fin.val h))

omit [CharP K p] in
theorem free_cons (E : IntermediateField F K) (t : Fin r → K) (ht : ∀ i, t i ∈ E)
    (h : Free F (weight (p:=p) t)) (y : K)
    (hpow : LinearIndependent E (fun i : ZMod p => y ^ i.val)) :
    Free F (weight (p:=p) (head y t)) := by
  intro x hx
  let b : Fin r → E := fun i => ⟨t i,ht i⟩
  let c (i : ZMod p) := ∑ a : Digits p r, weight b a * algebraMap F E (x (head i a))
  have hc (i : ZMod p) : algebraMap E K (c i) =
      ∑ a : Digits p r, weight t a * algebraMap F K (x (head i a)) := by
    simp only [c,weight,map_sum,map_mul,map_prod,map_pow,← IsScalarTower.algebraMap_apply]
    rfl
  have he : ∑ i, c i • y ^ i.val = 0 := by
    rw [← (Fin.consEquiv (fun _ : Fin (r+1) => ZMod p)).sum_comp,
      Fintype.sum_prod_type] at hx
    rw [← hx]
    apply sum_congr rfl
    intro i _
    rw [Algebra.smul_def,hc,mul_comm,mul_sum]
    apply sum_congr rfl
    intro a _
    change _ = weight (head y t) (head i a) * algebraMap F K (x (head i a))
    simp [weight,head,Fin.prod_univ_succ,mul_assoc]
  have hz := Fintype.linearIndependent_iff.mp hpow c he
  funext f
  obtain ⟨⟨i,a⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (r+1) => ZMod p)).surjective f
  have hh := h (fun a => x (head i a)) (by rw [← hc,hz,map_zero])
  exact congrFun hh a

end
end SliceDescent.Prime
