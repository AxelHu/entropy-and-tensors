import WordSpectrum.Corners

/-! Expansion of the right-nested bracket in every associative ring. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {R : Type} [Ring R] {n : ℕ}

def chain (v : Fin n → R) := (List.ofFn v).prod

lemma chain_front (v : Fin (n+1) → R) (σ : Equiv.Perm (Fin n)) :
    chain (v ∘ front σ) = v 0 * chain ((fun i => v i.succ) ∘ σ) := by
  simp only [chain,List.ofFn_succ,Function.comp_apply,front_zero,front_succ,List.prod_cons]
  rfl

lemma chain_back (v : Fin (n+1) → R) (σ : Equiv.Perm (Fin n)) :
    chain (v ∘ back σ) = chain ((fun i => v i.succ) ∘ σ) * v 0 := by
  rw [chain,List.ofFn_succ',List.concat_eq_append,List.prod_append]
  simp only [chain,Function.comp_apply,back_cast,back_last,List.prod_singleton]
  rfl

lemma chain_expand (v : Fin (n+1) → R) (c : Symbol n) :
    applySymbol (openBracket c) chain v =
      v 0 * applySymbol c chain (fun i => v i.succ) -
        applySymbol c chain (fun i => v i.succ) * v 0 := by
  simp only [applySymbol,openBracket,Finset.sum_smul,sub_smul,Finset.mul_sum,
    Finset.sum_mul,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  simp [-zsmul_eq_mul,Finset.sum_sub_distrib,ite_smul,chain_front,chain_back]

def bracket : (n : ℕ) → (Fin (n+1) → R) → R
  | 0, x => x 0
  | n+1, x =>
    x 0 * bracket n (fun i => x i.succ) - bracket n (fun i => x i.succ) * x 0

theorem bracket_expansion (n : ℕ) (x : Fin (n+1) → R) :
    bracket n x = applySymbol (dynkin n) chain x := by
  induction n with
  | zero => simp [bracket,dynkin,applySymbol,chain,ite_smul,List.ofFn_succ]
  | succ n ih => rw [bracket,dynkin,chain_expand,ih]

end WordSpectrum
