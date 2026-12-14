import CatalyticCodes.GraphCoefficients
import CatalyticCodes.CrossRatio
import CatalyticCodes.MonomialAxis

/-! # Recovering edge isometries from monomial equivalence

The four-corner ratio of the actual global coefficient recovers the relevant
perfect pairing. It cancels all other edges and all nonzero on-site weights.
-/

open scoped BigOperators
namespace CatalyticCodes.GraphIsometry

open ClosedStar GraphCoefficients CrossRatio

variable {V : Type*} (G : SimpleGraph V)
variable (A : V → Type*) [∀ i, AddCommGroup (A i)]

/-- Perfect pairings in both directions, with the two directions agreeing
under transposition. -/
structure System where
  edge : ∀ i j, G.Adj i j → A i ≃+ AddChar (A j) ℂ
  symmetric : ∀ i j (h : G.Adj i j) x y,
    edge i j h x y = edge j i (G.symm h) y x

variable {G A} (S : System G A) [∀ i, Fintype (A i)]

noncomputable def System.phases : PairPhases G A :=
  PairPhases.ofBicharacters G A (fun i j h => (S.edge i j h).toAddMonoidHom)
    fun i j h => (S.edge i j h).injective

theorem System.phases_symm (i j : V) (x : A i) (y : A j) :
    S.phases.value i j x y = S.phases.value j i y x := by
  classical
  unfold System.phases PairPhases.ofBicharacters
  by_cases h : G.Adj i j
  · simpa only [dif_pos h, dif_pos (G.symm h), AddEquiv.coe_toAddMonoidHom]
      using S.symmetric i j h x y
  · simp [h, show ¬ G.Adj j i from fun h' => h (G.symm h')]

theorem System.phases_edge {i j : V} (h : G.Adj i j) (x : A i) (y : A j) :
    S.phases.value i j x y = S.edge i j h x y := by
  classical
  simp [System.phases, PairPhases.ofBicharacters, h]

variable [Fintype V]

noncomputable def System.amplitude : Words A → ℂ :=
  graphPhase G A S.phases S.phases_symm

theorem System.amplitude_ne_zero (w : Words A) : S.amplitude w ≠ 0 := by
  intro h
  have hh := graphPhase_unit G A S.phases S.phases_symm w
  change S.amplitude w * star (S.amplitude w) = 1 at hh
  simp [h] at hh

variable [DecidableEq V]

omit [Fintype V] in
private lemma only_target_pair {i j : V} (hij : i ≠ j) (w : Words A) (x x₀ : A i) (y y₀ : A j)
    {p : Sym2 V} (hp : p ≠ s(i,j)) :
    cross (fun u => pairTerm G A S.phases S.phases_symm u p) w i j x x₀ y y₀ = 1 := by
  have nz (u : Words A) : pairTerm G A S.phases S.phases_symm u p ≠ 0 := by
    induction p using Sym2.inductionOn with
    | _ a b =>
      intro h
      have hh := S.phases.unimodular a b (u a) (u b)
      change S.phases.value a b (u a) (u b) = 0 at h
      simp [h] at hh
  induction p using Sym2.inductionOn with
  | _ a b =>
    change (∀ u : Words A, S.phases.value a b (u a) (u b) ≠ 0) at nz
    change cross (fun u => S.phases.value a b (u a) (u b)) w i j x x₀ y y₀ = 1
    have hab : (a ≠ i ∧ b ≠ i) ∨ (a ≠ j ∧ b ≠ j) ∨ a = b := by
      have hp' := fun e => hp (Sym2.eq_iff.mpr e)
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        by_cases hj : a = j <;> by_cases hk : b = j <;> grind
    rcases hab with ⟨ha,hb⟩|⟨ha,hb⟩|rfl
    · apply cross_ignore_left _ w i j x x₀ y y₀ nz
      intro t
      have hl (k : V) (h : k ≠ i) : patch w i j x t k = patch w i j x₀ t k := by
        by_cases hk : k = j
        · subst k; simp
        rw [patch_other _ h hk, patch_other _ h hk]
      rw [hl a ha, hl b hb]
    · apply cross_ignore_right _ w i j x x₀ y y₀ nz
      intro t
      simp [patch, Function.update_of_ne ha, Function.update_of_ne hb]
    · simp [S.phases.off_edge (show ¬ G.Adj a a from fun h => G.irrefl h), cross]

/-- For any background word, taking the four-corner ratio recovers precisely
the chosen edge bicharacter at the two label differences. -/
theorem System.edge_ratio {i j : V} (h : G.Adj i j) (w : Words A)
    (x x₀ : A i) (y y₀ : A j) :
    cross S.amplitude w i j x x₀ y y₀ = S.edge i j h (x - x₀) (y - y₀) := by
  classical
  unfold System.amplitude graphPhase
  rw [cross_prod, Finset.prod_eq_single s(i,j)]
  · unfold cross
    simp only [pairTerm_mk, patch_left _ h.ne, patch_right, S.phases_edge h,
      map_sub, AddChar.map_sub_eq_div, AddChar.sub_apply']
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · intro p _ hp
    exact only_target_pair S h.ne w x x₀ y y₀ hp
  · simp

variable {B : V → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Fintype (B i)]
variable (T : System G B)

/-- Recover a single consistent family of additive isometries from
one coefficient equation with a fixed family of site permutations. -/
theorem isometry_of_monomial
    (adjacent : ∀ i, ∃ j, G.Adj i j)
    (f : ∀ i, A i ≃ B i) (κ : ∀ i, A i → ℂ) (hκ : ∀ i a, κ i a ≠ 0)
    (h : ∀ w, T.amplitude (fun i => f i (w i)) = (∏ i, κ i (w i)) * S.amplitude w) :
    ∃ (e : ∀ i, A i ≃+ B i), (∀ i x, e i x = f i x - f i 0) ∧
      ∀ i j (h : G.Adj i j) x y, S.edge i j h x y = T.edge i j h (e i x) (e j y) := by
  have hedge (i j : V) (hij : G.Adj i j) (x : A i) (y : A j) :
      S.edge i j hij x y = T.edge i j hij (f i x - f i 0) (f j y - f j 0) := by
    have hr := congrArg (fun F => cross F (0 : Words A) i j x 0 y 0) (funext h)
    dsimp only at hr
    rw [cross_comp_values (fun i x => f i x) T.amplitude, cross_mul, cross_weights κ hκ _ hij.ne, one_mul,
      S.edge_ratio hij, T.edge_ratio hij, sub_zero, sub_zero] at hr
    exact hr.symm
  let f₀ (i : V) := MonomialAxis.centered (f i)
  have additive (i : V) (x y : A i) : f₀ i (x+y) = f₀ i x + f₀ i y := by
    obtain ⟨j,hij⟩ := adjacent i
    apply (T.edge i j hij).injective
    ext b
    obtain ⟨a,rfl⟩ := (f₀ j).surjective b
    change T.edge i j hij (f₀ i (x+y)) (f₀ j a) =
      (T.edge i j hij (f₀ i x + f₀ i y)) (f₀ j a)
    simp only [map_add, AddChar.add_apply]
    change T.edge i j hij (f i (x+y) - f i 0) (f j a - f j 0) =
      T.edge i j hij (f i x - f i 0) (f j a - f j 0) *
        T.edge i j hij (f i y - f i 0) (f j a - f j 0)
    rw [← hedge i j hij (x+y) a, ← hedge i j hij x a, ← hedge i j hij y a, map_add,
      AddChar.add_apply]
  let e (i : V) : A i ≃+ B i := {f₀ i with map_add' := additive i}
  exact ⟨e,fun _ _ => rfl,hedge⟩

end CatalyticCodes.GraphIsometry

#print axioms CatalyticCodes.GraphIsometry.System.edge_ratio
#print axioms CatalyticCodes.GraphIsometry.isometry_of_monomial
