import PriceDigits.Inject
import PriceDigits.Digits
import PriceDigits.Slots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Module

/-! Greedy multiplicities: independent as a box and optimal for all surviving products. -/
noncomputable section
namespace PriceDigits
open scoped Classical

variable {J W R : Type*} [Fintype J] [LinearOrder J] [AddCommGroup W]
  [CommRing R] {p : ℕ} [Fact p.Prime] {n : ℕ}

def greedy (p n : ℕ) (g : J → W) (w : J → ℝ) (i : J) :=
  budget p (Pick (n:=n) p g w i)

def cost (w : J → ℝ) (a : J → ℕ) := ∑ i, a i • w i

def Box (g : J → W) (m : J → ℕ) : Prop :=
  ∀ a b : J → ℕ, a ≤ m → b ≤ m → ∑ i, a i • g i = ∑ i, b i • g i → a = b

theorem box {w : J → ℝ} (pos : ∀ i, 0 < w i) {g : J → W}
    (ann : ∀ i, (p^n) • g i = 0) : Box g (greedy p n g w) := by
  intro a b ha hb eq
  have expand (u : J → ℕ) (le : u ≤ greedy p n g w) :
      ∃ x : J × Fin n → ℕ, (∀ i, x i < p) ∧
      (∀ i, x i ≠ 0 → Active (slot p g) (key p w) i) ∧
      (∀ j, ∑ a : Fin n, x (j,a) * p^a.val = u j) ∧
      ∑ i, x i • slot p g i = ∑ j, u j • g j := by
    choose d hp hs he using fun i => PriceDigits.repr
      (Pick (n:=n) p g w i) (down ann i) (u i) (le i)
    refine ⟨fun e => d e.1 e.2,fun e => hp _ _,fun e => hs _ _,he,?_⟩
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← he j,Finset.sum_smul]
    simp only [slot,mul_smul]
  obtain ⟨x,hx,sx,ax,ex⟩ := expand a ha
  obtain ⟨y,hy,sy,byy,ey⟩ := expand b hb
  have step (e : J × Fin n) : p • slot p g e ∈ ahead (slot p g) (key p w) e := by
    rcases next pos ann e with h|⟨j,h,e',_⟩
    · simp [h]
    · exact AddSubgroup.subset_closure ⟨j,h,e'⟩
  have xy := inject (slot p g) (key p w) (unique pos) step hx hy
    (fun i ne => if h : x i = 0 then sy i (by exact fun d => ne (h.trans d.symm)) else sx i h)
    (ex.trans (eq.trans ey.symm))
  funext j
  rw [← ax j,← byy j,xy]

omit [Fact p.Prime] in
theorem value (p n : ℕ) (g : J → W) (w : J → ℝ) :
    capacity p (slot (n:=n) p g) (key p w) (price p w) =
    cost w (greedy p n g w) := by
  rw [capacity,Fintype.sum_prod_type,cost]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [greedy,budget,Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pick,ite_smul,zero_smul,mul_smul,price]

theorem upper [CharP R p] (δ : Multiplicative W →* R)
    {w : J → ℝ} (pos : ∀ i, 0 < w i) {g : J → W} (hn : 0 < n)
    (ann : ∀ i, (p^n) • g i = 0)
    (a : J → ℕ) (h : ∏ i, inc δ (g i) ^ a i ≠ 0) :
    cost w a ≤ cost w (greedy p n g w) := by
  let o := (⟨0,hn⟩ : Fin n)
  let t := (Finset.univ : Finset ((j : J) × Fin (a j))).val.map fun i => (i.1,o)
  have hp : (t.map fun i => inc δ (slot p g i)).prod ≠ 0 := by
    rw [Multiset.map_map]
    change ∏ i : (j : J) × Fin (a j), inc δ (slot p g (i.1,o)) ≠ 0
    rw [Fintype.prod_sigma]
    simpa [slot,o] using h
  have ne (i : J × Fin n) : 0 ≤ price p w i := nsmul_nonneg (pos _).le _
  have mo (i j : J × Fin n) (h : key p w i < key p w j) : price p w i ≤ price p w j := by
    exact (Prod.Lex.toLex_lt_toLex'.mp h).1
  have e := bound δ _ _ _ ne mo (next pos ann) t hp
  rw [value,Multiset.map_map] at e
  change (∑ i : (j : J) × Fin (a j), price p w (i.1,o)) ≤ _ at e
  rw [Fintype.sum_sigma] at e
  simpa [cost,o,price] using e

end PriceDigits
