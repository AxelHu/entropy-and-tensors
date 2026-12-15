import GraphMenus

/-!
Independent interfaces for the geometric and mixed-cost arguments.
No tensor-specific spectral comparisons are assumed in the geometry.
The final theorem explicitly lists its required external hypotheses.
-/

open Finset
open scoped RealInnerProductSpace

section
variable {k : ℕ} {E : Type*} [PseudoMetricSpace E] [Nonempty E]
theorem weighted_radius_test
    (cn : ∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 → ∃ z : E, ∀ u : E,
      dist z u^2 ≤ (1-t)*dist x u^2 + t*dist y u^2 - t*(1-t)*dist x y^2)
    (x : Fin k → E) (a r : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i)
    (cover : ∀ i j, dist (x i) (x j) ≤ r i+r j)
    {P c : ℝ} (hp : 0 ≤ P) (lower : ∀ z, P ≤ ∑ i, a i * dist z (x i))
    (hc : 1 ≤ c) (cost : (2-c^2)*(∑ i, a i)^2 ≤ 2*(∑ i, (a i)^2)) :
    P ≤ c*(∑ i, a i*r i) :=
  GraphMenus.weighted_bound cn x a r ha hr cover hp lower hc cost

theorem simplex_obstruction (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (hs : c < Real.sqrt (2-2/(k:ℝ))) (w : Fin k → Fin k → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hdeg : ∀ i, ∑ j, w i j ≤ 1)
    (z : EuclideanSpace ℝ (Fin k)) :
    let e := fun i : Fin k => (EuclideanSpace.single i (1:ℝ) : EuclideanSpace ℝ (Fin k))
    c*((∑ i, ∑ j, w i j*dist (e i) (e j))/2) < ∑ i, dist z (e i) :=
  GraphMenus.no_smaller_inflation hk hc hs w hw hdeg z
end

theorem trimmed_radius_test {k : ℕ} (hk : 3 ≤ k)
    {E : Type*} [PseudoMetricSpace E] [Nonempty E]
    (cn : ∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 → ∃ z : E, ∀ u : E,
      dist z u^2 ≤ (1-t)*dist x u^2 + t*dist y u^2 - t*(1-t)*dist x y^2)
    (x : Fin k → E) (r : Fin k → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = (k:ℝ))
    (he : ∀ i j, max (dist (x i) (x j) - (r i+r j)) 0 ≤ 4)
    {P : ℝ} (hp : 0 ≤ P) (test : ∀ z, P ≤ ∑ i, dist z (x i)) :
    let S := (∑ i, ∑ j, max (dist (x i) (x j) - (r i+r j)) 0)/2
    let Q := (∑ i, ∑ j, if i=j then (0:ℝ) else max (r i+r j-dist (x i) (x j)) 0)/2
    P ≤ Real.sqrt (2-2/(k:ℝ))*((1/100000)*(k+(S-Q)/(k-1))+
      (1-1/100000)*(k+200000/k*S)) :=
  GraphMenus.Trim.capped cn x k hk (Fintype.card_fin _) r hr hs he hp test

/-- The cost of every mixture is bounded uniformly, given control
of each ray and monotonicity. No submultiplicativity is used. -/
theorem uniform_mixtures {J : Type*} [Fintype J] {C : (J → ℕ) → ℝ} {R : ℝ}
    (pos : 0 ≤ R) (mono : Monotone C)
    (rays : ∀ w : J → ℕ, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n : ℕ, N ≤ n →
      C (fun j => n*w j) ≤ n*(R*((∑ j, w j : ℕ):ℝ)+ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n : ℕ, N ≤ n → ∀ v : J → ℕ, ∑ j, v j = n →
      C v ≤ n*(R+ε) :=
  fun _ h => GraphMenus.uniform pos mono rays h

/-- The spectral and circuit inputs to this implication are stated
as hypotheses. See the article for their verification on tensors. -/
theorem normalized_bound {Φ J : Type*} [Fintype J] {k : ℕ} {E : Φ → Type*}
    [∀ φ, PseudoMetricSpace (E φ)] [∀ φ, Nonempty (E φ)]
    (hk : 2 ≤ k) (x : ∀ φ, Fin k → E φ)
    (cn : ∀ φ, ∀ x y : E φ, ∀ t : ℝ, 0 < t → t < 1 → ∃ z : E φ, ∀ u : E φ,
      dist z u^2 ≤ (1-t)*dist x u^2 + t*dist y u^2 - t*(1-t)*dist x y^2)
    {C : (J → ℕ) → ℝ} {P : Φ → ℝ} {g : Φ → J → ℝ}
    {R L X : ℝ} {D : ℕ → ℕ → ℝ} (hp : ∀ φ, 0 ≤ P φ)
    (star : ∀ φ, ∀ z : E φ, P φ ≤ ∑ i, dist z (x φ i))
    (dual : ∀ φ, ∃ (j : J) (r : Fin k → ℝ), (∀ i, 0 ≤ r i) ∧
      (∀ i l, dist (x φ i) (x φ l) ≤ r i+r l) ∧ (∑ i, r i) ≤ g φ j)
    (pos : 0 ≤ R) (mono : Monotone C)
    (rays : ∀ w : J → ℕ, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n : ℕ, N ≤ n →
      C (fun j => n*w j) ≤ n*(R*((∑ j, w j : ℕ):ℝ)+ε))
    (expand : ∀ b n, ∃ v, ∑ j, v j = b*n ∧ D b n ≤ n*L+C v)
    (compare : ∀ m b : ℕ, 0 < m → 0 < b →
      (∀ φ, ∃ j, m*P φ ≤ b*g φ j) → ∀ r : ℝ,
      (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n : ℕ, N ≤ n → D b n ≤ n*(r+ε)) → m*X ≤ r) :
    X ≤ Real.sqrt (2-2/(k:ℝ))*R :=
  GraphMenus.graph_transfer hk x cn hp star dual pos mono rays expand compare

#print axioms weighted_radius_test
#print axioms simplex_obstruction
#print axioms trimmed_radius_test
#print axioms uniform_mixtures
#print axioms normalized_bound
