import ExteriorSieve.Extract

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι] {n a j : ℕ}

/-- Count all failures for a = h+2, and count failures without a bad
pair for a = h+3. The exterior degree being tested is h+2. -/
def fault (K : Type) [Field K] [Module K W] (a h : ℕ) (x : Fin n → ι → W) : Prop :=
  (∀ i, Surjective (frame (sample K x) i)) ∧
  ¬ Free univ (planes (sample K x)) (h+2) ∧
  (h+2 < a → ∀ s : Finset ι, s.card ≤ 2 → Free s (planes (sample K x)) (h+2))

variable [FiniteDimensional K W] [Fintype K]

lemma dichotomy {x : Fin n → ι → W} (ha : a ≤ h+3) (hx : fault K a h x) :
    heavy K a x ∨ ∃ j : Fin (2^h*a+1), short K j.val a x := by
  obtain ⟨sur,bad,hp⟩ := hx
  obtain ⟨f,r,nn⟩ := extract sur bad
  by_cases hi : (supp f).card ≤ 2^h * a
  · right
    obtain ⟨e,he,re,ne⟩ := r.reindex
    refine ⟨⟨(supp f).card,by omega⟩,sample_short he ?_⟩
    have sur' : ∀ l, Surjective (frame ((select K W e).comp (sample K x)) l) :=
      fun l => sur (e l)
    by_cases hb : a ≤ h+2
    · let i := (⟨0,card_pos.mpr nn⟩ : Fin (supp f).card)
      exact hb.trans (re.defect i (sur' i) (ne i))
    have c := large_support r nn sur (hp (by omega))
    let i : Fin (supp f).card := ⟨0,by omega⟩
    let j : Fin (supp f).card := ⟨1,by omega⟩
    let k : Fin (supp f).card := ⟨2,by omega⟩
    exact ha.trans (re.triple i j k (by simp [i,j]) (by simp [i,k])
      (by simp [j,k]) sur' ne)
  · left
    obtain ⟨g,rg,hg⟩ := r.reduce sur
    have zz : a ≤ (supp g).card := by
      by_contra! z
      exact hi (hg.trans (Nat.mul_le_mul_left _ z.le))
    refine ⟨fun i => duo (g i), (Nat.mul_le_mul_left _ zz).trans (duo_weight g), ?_⟩
    intro i j
    simpa only [sample_row] using rg.isotropic (Pi.basisFun K (Fin n) i) (Pi.basisFun K (Fin n) j)

/-- A fully finite probability estimate. For fixed a, h and field, one
can take g = a*n − O(r + log n) and L proportional to n whenever
r² times the number of positions is little-o of n². -/
theorem nonfree_bound [Finite W] {u L g : ℕ}
    (h₀ : 0 < a) (ha : a ≤ h+3)
    (hn : 2*L + 6*finrank K W + 4*u ≤ n)
    (ht : Nat.card ι ≤ Nat.card K ^ u) (hu : n+1 ≤ Nat.card K ^ u)
    (hg : g + (6*finrank K W+4*u+a)*a ≤ a*n)
    (hz : g + (finrank K W * finrank K W * Nat.card ι + (u+L)*L) ≤ L*n)
    (hj : g + (u*(2^h*a) + (2^h*a)*finrank K W*a) ≤ a*n) :
    Nat.card {x : Fin n → ι → W // fault K a h x} * Nat.card K ^ g ≤
      (2^h*a+2) * ((2*L+1) * Nat.card (Fin n → ι → W)) := by
  let Q : Option (Fin (2^h*a+1)) → (Fin n → ι → W) → Prop :=
    fun j => match j with
    | none => heavy K a
    | some i => short K i.val a
  have cov (x : Fin n → ι → W) (hx : fault K a h x) : ∃ j, Q j x := by
    rcases dichotomy ha hx with h₁|⟨j,hj⟩
    · exact ⟨none,h₁⟩
    · exact ⟨some j,hj⟩
  have each (j) : Nat.card {x // Q j x} * Nat.card K ^ g ≤
      (2*L+1) * Nat.card (Fin n → ι → W) := by
    cases j with
    | none => exact heavy_bound h₀ hn ht hu hg hz
    | some i =>
      apply le_trans _ (Nat.le_mul_of_pos_left _ (by omega))
      have hi : i.val ≤ 2^h*a := by omega
      exact short_bound ht ((Nat.add_le_add_left (Nat.add_le_add
        (Nat.mul_le_mul_left u hi)
        (Nat.mul_le_mul_right a (Nat.mul_le_mul_right (finrank K W) hi))) g).trans hj)
  simpa using scaled_union (fault K a h) Q (pow_pos Nat.card_pos g) cov each

end ExteriorSieve
end
