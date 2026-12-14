import PolynomialSpectrum.Last
import PolynomialSpectrum.MassUpper
import PolynomialSpectrum.Cube

/-! The exact last nonempty derivative with no bound on the target group. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {d : ℕ} {r s : ℝ}

lemma mass_pair {X Y A B : Type} [Fintype X] [Fintype Y]
    [AddCommGroup A] [AddCommGroup B] (P : X → A) (Q : Y → B) :
    mass (fun v : X × Y => (P v.1,Q v.2)) = mass P * mass Q := by
  rw [mass,prod_real,mass,mass,Fintype.expect_mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  by_cases hx : P x = 0 <;> by_cases hy : Q y = 0 <;> simp [Prod.mk_eq_zero,hx,hy]

lemma actual_mul (hr : r ∈ actualMass d) (hs : s ∈ actualMass d) :
    r*s ∈ actualMass d := by
  obtain ⟨X,A,P,hp,rfl⟩ := hr
  obtain ⟨Y,B,Q,hq,rfl⟩ := hs
  exact ⟨{obj:=X.obj × Y.obj},{obj:=A.obj × B.obj},_,
    (hp.pull (AddMonoidHom.fst X.obj Y.obj)).pair
      (hq.pull (AddMonoidHom.snd X.obj Y.obj)),mass_pair P Q⟩

lemma zeros_mul (r : ℝ) (hr : r ∈ zeros d) (s : ℝ) (hs : s ∈ zeros d) : r*s ∈ zeros d := by
  have hm : MapsTo (fun p : ℝ × ℝ => p.1*p.2) (actualMass d ×ˢ actualMass d)
      (actualMass d) := fun _ h => actual_mul h.1 h.2
  have h := hm.closure continuous_mul
  rw [closure_prod_eq] at h
  exact @h (r,s) ⟨hr,hs⟩

lemma zeros_one (d : ℕ) : 1 ∈ zeros d := by
  apply subset_closure
  exact ⟨{obj:=ZMod 2},{obj:=ZMod 2},fun _ => 0,poly_const _ _,by simp [mass]⟩

lemma fixed_sub (d : ℕ) (A : Type) [AddCommGroup A] [Fintype A] :
    zeroCoord '' cloud d A ⊆ zeros d := by
  have hc : Continuous (zeroCoord (A:=A)) := Complex.continuous_re.comp (atom_cont _)
  refine (image_closure_subset_closure_image hc).trans (closure_mono ?_)
  rintro _ ⟨_,⟨X,P,hp,rfl⟩,rfl⟩
  exact ⟨X,{obj:=A},P,hp,(zeroCoord_law P).symm⟩

lemma zero_one : (0:ℝ) ∈ stage (zeros 1) 1 := by
  let a := (2:ℝ)⁻¹
  have ha : a ∈ zeros 1 := by
    apply subset_closure
    refine ⟨{obj:=ZMod 2},{obj:=ZMod 2},id,poly_additive 0 (AddMonoidHom.id _),?_⟩
    change mass (id : ZMod 2 → ZMod 2) = a
    rw [mass,Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (0 : ZMod 2)]
    · simp [a,ZMod.card,one_div]
    · intro x _ hx;simp [hx]
    · simp
  have hm (n : ℕ) : a^n ∈ zeros 1 := by
    induction n with
    | zero => simpa using zeros_one 1
    | succ n ih => rw [pow_succ];exact zeros_mul _ ih _ ha
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ a by norm_num [a]) (show a < 1 by norm_num [a])
  rw [show (1:Rank) = Order.succ 0 by simp,stage_succ (show IsClosed (zeros 1) from isClosed_closure),stage_zero]
  apply accPt_iff_nhds.mpr
  intro U hu
  obtain ⟨n,hn⟩ := (h.eventually hu).exists
  exact ⟨a^n,⟨hn,hm n⟩,pow_ne_zero _ (by norm_num [a])⟩

theorem zeros_last (d : ℕ) : stage (zeros (d+1)) (ω^(d:Rank)) = {0} := by
  apply Subset.antisymm (zeros_upper d)
  apply singleton_subset_iff.mpr
  cases d with
  | zero => simpa using zero_one
  | succ d =>
    have h := fixed_mass_last d (ZMod 2)
    simp only [Nat.card_eq_fintype_card,ZMod.card,primeLength,
      Nat.primeFactorsList_prime Nat.prime_two,List.length_singleton,Nat.cast_one,mul_one] at h
    have hh : (↑(2:ℕ):ℝ)⁻¹ ∈ stage (zeroCoord '' cloud (d+2) (ZMod 2)) (ω^(d:Rank)) :=
      by rw [h];rfl
    have he := stage_mono (fixed_sub (d+2) (ZMod 2)) _ hh
    rw [Ordinal.natCast_succ]
    exact zero_stage isClosed_closure zeros_mul (zeros_one _) he (by norm_num) (by norm_num)

#print axioms zeros_last

end PolynomialSpectrum
