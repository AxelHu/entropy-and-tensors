import WordSpectrum.Last

/-! Every input is multiplicative in the last layer, including at primes at most the weight. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

open scoped commutatorElement
variable {G : Type} [Group G] {n : ℕ}

def rest {X : Type} (x : Fin (n+1) → X) : Fin n → X := fun i => x i.succ

lemma rest_zero {X : Type} (x y : Fin (n+1) → X) :
    rest (input 0 x y) = rest x := by
  funext i;simp [rest,input,(Fin.succ_ne_zero i).symm]

lemma rest_succ {X : Type} (i : Fin n) (x y : Fin (n+1) → X) :
    rest (input i.succ x y) = input i (rest x) (rest y) := by
  funext j;simp [rest,input]

lemma rest_mul (x y : Fin (n+1) → G) : rest (x*y) = rest x * rest y := rfl

lemma nest_succ (x : Fin (n+2) → G) : nest (n+1) x = ⁅x 0,nest n (rest x)⁆ := rfl

lemma nest_mul (h : lowerCentralSeries G (n+1) = ⊥)
    (i : Fin (n+1)) (x y z : Fin (n+1) → G) :
    nest n (input i x (y*z)) = nest n (input i x y) * nest n (input i x z) := by
  induction n generalizing G with
  | zero => simp [nest,input,show i = 0 from Fin.eq_zero i]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [nest_succ,rest_zero,show ∀ v : Fin (n+2) → G, input 0 x v 0 = v 0
        from fun v => by simp [input],Pi.mul_apply]
      exact product_left h _ _ (nest_mem n _)
    | succ i =>
      simp only [nest_succ,rest_succ,rest_mul,
        show ∀ v : Fin (n+2) → G, input i.succ x v 0 = x 0
        from fun v => by simp [input]]
      rw [←product_right h _ _ (nest_mem n _)]
      apply quotient_replace h
      let π := QuotientGroup.mk' (lowerCentralSeries G (n+1))
      have hp (u v : Fin (n+1) → G) : π ∘ input i u v = input i (π ∘ u) (π ∘ v) := by
        funext j;by_cases hij : i=j <;> simp [input,hij]
      have hm (u v : Fin (n+1) → G) : π ∘ (u*v) = (π ∘ u)*(π ∘ v) := by
        funext j;exact map_mul π _ _
      simp only [←show π = QuotientGroup.mk' (lowerCentralSeries G (n+1)) from rfl,
        map_mul,nest_map,hp,hm]
      exact ih (series_quotient _ le_rfl) _ _ _ _

end WordSpectrum
