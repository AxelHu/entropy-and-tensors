import PriceDigits.Optimal

/-! The adic bound with one marked (possibly higher) digit. -/
noncomputable section
namespace PriceDigits
open Multiplicative
open scoped Classical

variable {J W R : Type*} [Fintype J] [LinearOrder J] [AddCommGroup W] [CommRing R]
  {p : ℕ} [Fact p.Prime] {n : ℕ}

def prod (δ : Multiplicative W →* R) (g : J → W) (a : J → ℕ) :=
  ∏ i, inc δ (g i) ^ a i

def bump (i : J) (m : ℕ) (j : J) := if j=i then m else 0

omit [LinearOrder J] in
lemma prod_add (δ : Multiplicative W →* R) (g : J → W) (a b : J → ℕ) :
    prod δ g (a+b) = prod δ g a * prod δ g b := by
  simp [prod,pow_add,Finset.prod_mul_distrib]

omit [LinearOrder J] in
lemma cost_add (w : J → ℝ) (a b : J → ℕ) :
    cost w (a+b) = cost w a + cost w b := by
  simp [cost,add_smul,Finset.sum_add_distrib]

lemma prod_bump (δ : Multiplicative W →* R) (g : J → W) (i : J) (m : ℕ) :
    prod δ g (bump i m) = inc δ (g i) ^ m := by
  unfold prod
  rw [Finset.prod_eq_single i]
  · simp [bump]
  · intro j _ h; simp [bump,h]
  · simp

lemma cost_bump (w : J → ℝ) (i : J) (m : ℕ) :
    cost w (bump i m) = m • w i := by
  unfold cost
  rw [Finset.sum_eq_single i]
  · simp [bump]
  · intro j _ h; simp [bump,h]
  · simp

structure Top (p n : ℕ) (g : J → W) (w : J → ℝ) (e : J × Fin n) : Prop where
  pos : ∀ i, 0 < w i
  ann : ∀ i, (p^n) • g i = 0
  nz : slot p g e ≠ 0
  max : ∀ i : J × Fin n, slot p g i ≠ 0 → key p w i ≤ key p w e

variable {w : J → ℝ} {g : J → W} {e : J × Fin n}

omit [Fintype J] [Fact p.Prime] in
theorem Top.lim (h : Top p n g w e) (i : J × Fin n) (ne : slot p g i ≠ 0) :
    price p w i ≤ price p w e := by
  exact (Prod.Lex.toLex_le_toLex.mp (h.max _ ne)).elim (fun a => a.le) (fun a => a.1.le)

omit [Fintype J] in
theorem Top.pzero (h : Top p n g w e) : p • slot p g e = 0 := by
  rcases next h.pos h.ann e with ok|⟨j,lt,eq,_⟩
  · exact ok
  · by_contra z
    exact (h.max _ (eq ▸ z : slot p g j ≠ 0)).not_gt lt

omit [Fintype J] [Fact p.Prime] in
theorem Top.on (h : Top p n g w e) : Active (slot p g) (key p w) e := by
  intro m
  have le : ahead (slot p g) (key p w) e ≤ ⊥ := by
    apply (AddSubgroup.closure_le ⊥).mpr
    rintro _ ⟨i,lt,rfl⟩
    exact AddSubgroup.mem_bot.mpr (by by_contra n;exact (h.max i n).not_gt lt)
  exact h.nz (AddSubgroup.mem_bot.mp (le m))

omit [Fintype J] in
theorem Top.prefix (h : Top p n g w e) : bump e.1 (p^e.2.val) ≤ greedy p n g w := by
  intro j
  by_cases eq : j = e.1
  · subst j
    rw [bump,if_pos rfl,greedy,budget]
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ e.2))
    rw [if_pos (show Pick p g w e.1 e.2 from h.on)]
    exact Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  · simp [bump,eq]

theorem Top.mixed (h : Top p n g w e) (δ : Multiplicative W →* R)
    (b : ℕ) (u : R) (kill : u * (p:R)^(b+1) = 0)
    (a : J → ℕ) (q : ℕ)
    (nz : u * (inc δ (slot p g e) ^ q * prod δ g a) ≠ 0) :
    q • price p w e + cost w a ≤ cost w (greedy p n g w) + b • ((p-1) • price p w e) := by
  let o := (⟨0,by have ht := e.2.isLt;omega⟩ : Fin n)
  let t := (Finset.univ : Finset ((j : J) × Fin (a j))).val.map fun i => (i.1,o)
  have hp : live δ (slot p g) t = prod δ g a := by
    rw [live,Multiset.map_map]
    change ∏ i : (j : J) × Fin (a j), inc δ (slot p g (i.1,o)) = _
    rw [Fintype.prod_sigma]
    simp [slot,o,prod]
  have hc : (t.map (price p w)).sum = cost w a := by
    rw [Multiset.map_map]
    change (∑ i : (j : J) × Fin (a j), price p w (i.1,o)) = _
    rw [Fintype.sum_sigma]
    simp [cost,o,price]
  have ne (i : J × Fin n) : 0 ≤ price p w i := nsmul_nonneg (h.pos _).le _
  have mo (i j : J × Fin n) (h : key p w i < key p w j) : price p w i ≤ price p w j := by
    exact (Prod.Lex.toLex_lt_toLex'.mp h).1
  have ks : u * live δ (slot p g) (Multiset.replicate q e + t) ≠ 0 := by
    rw [← hp] at nz
    simpa [live] using nz
  have l := adicBound δ _ _ _ ne mo (next h.pos h.ann) _ (ne e) h.lim b u kill _ ks
  simpa only [Multiset.map_add,Multiset.map_replicate,Multiset.sum_add,
    Multiset.sum_replicate,hc,value] using l

end PriceDigits
