import NilpotentSystems.Newton

/-! Weighted residues lift to nonnegative binomial polynomials without any extra degree. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J : Type} {w : J → ℕ} {d p : ℕ} [NeZero p] {P : Input J → ZMod p}

lemma degree.mask_lift (hw : ∀ i, 0 < w i) (hp : degree w d P) (s : Finset J) :
    ∃ f, Token w d f ∧ ∀ z, (f z : ZMod p) = P (mask s z) := by
  induction s using Finset.induction_on generalizing d P with
  | empty =>
    exact ⟨_,Token.constant d (P 0).val,fun z => by
      rw [show mask ∅ z = 0 by ext;simp [mask],ZMod.natCast_zmod_val]⟩
  | @insert i s hi ih =>
    have h (k : ℕ) : ∃ R, Token w d R ∧ ∀ z,
        (R z : ZMod p) = (z i).choose k • (fwdDiff (unit i))^[k] P (mask s z) := by
      by_cases h : d < k*w i
      · exact ⟨_,Token.constant d 0,fun z => by simp [hp.vanish i h]⟩
      obtain ⟨q,hq,eq⟩ := ih (hp.iter i k)
      refine ⟨_,((Token.binom i k).mul hq).raise (by omega),fun z => ?_⟩
      rw [Nat.cast_mul,eq,nsmul_eq_mul]
    choose R hR hR' using h
    refine ⟨_,Token.sum (Finset.range (d+1)) (fun j _ => hR j),fun z => ?_⟩
    rw [mask_insert _ _ hi,hp.shift _ (hw i),Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => hR' j z)

theorem degree.lift [Fintype J] (hw : ∀ i, 0 < w i) (hp : degree w d P) :
    ∃ f, Token w d f ∧ ∀ z, (f z : ZMod p) = P z := by
  obtain ⟨f,hf,e⟩ := hp.mask_lift hw Finset.univ
  exact ⟨f,hf,fun z => (e z).trans (congrArg P (by ext;simp [mask]))⟩

#print axioms degree.lift

end NilpotentSystems
