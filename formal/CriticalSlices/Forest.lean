import CriticalSlices.Sprout

/-! Subexponential guard costs and directional pruning do not change
the ambient dimension of the coding set. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}

variable {X : Set E} {b : ℝ}

structure Forest (D : SIFS A E) (V : Submodule ℝ E) (d b : ℝ) where
  time : Pace
  alph : ℕ → Type u
  [ft : ∀ n, Fintype (alph n)]
  size : ∀ i, Real.exp ((d-time.loss i)*time.step i) ≤ Fintype.card (alph i)
  node : ∀ i, ∀ g ∈ D.K, Sprout D V b (time.step i) g (alph i)

attribute [instance] Forest.ft

lemma Menu.stage (l : Menu D V S) (hδ : 0 < δ) (hη : 0 < η)
    (he : η ≤ 1) (h : η*(2*finrank ℝ S+1) < δ/2) (hs : D.Stable S)
    (hH : ∀ t : ℝ, 0 < t → ∃ i : Plan D d, d-t < i.sys.dim ∧ d + δ < i.sys.costV S)
    (hk : IsCompact X) (hx : X.Nonempty) (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (hD : dimH X ≤ ENNReal.ofReal d) (ht : 0 < t) :
    ∃ (I : Type u) (_ : Fintype I) (T : ℝ), 1 ≤ T ∧
      Real.exp ((d-t)*T) ≤ Fintype.card I ∧
      ∀ g ∈ D.K, Nonempty (Sprout D V (1-η) T g I) := by
  let k := (finrank ℝ S:ℝ)+1
  have hk' : 0 < k := by unfold k;positivity
  let L := max 1 (max (Real.log l.C / η) ((d*l.wait+Real.log k)/(t/2)))
  obtain ⟨B,ft,p,hp,h₁,h₂⟩ := chase L hδ hs hH hk hx ha hd hD (half_pos ht)
  letI : Nonempty B := Fintype.card_pos_iff.mp <|
    Nat.cast_pos.mp <| (Real.exp_pos _).trans_le h₂.1
  unfold L at hp
  rw [max_le_iff,max_le_iff] at hp
  have hc : l.C ≤ Real.exp (η*p.length) := by
    rw [←Real.log_le_log_iff (zero_lt_one.trans_le l.large) (Real.exp_pos _),Real.log_exp,mul_comm]
    exact (div_le_iff₀ hη).mp hp.2.1
  have hb := (div_le_iff₀ (half_pos ht)).mp hp.2.2
  let T := p.length + l.wait
  let N := Real.exp ((d-t)*T)
  let I := ULift.{u} (Fin ⌈N⌉₊)
  have ht' : 1 ≤ T := hp.1.trans (le_add_of_nonneg_right l.wait_nonneg)
  have eq : Fintype.card I = ⌈N⌉₊ := by simp [I]

  have he' : N ≤ (Fintype.card B:ℝ)/k := by
    rw [le_div_iff₀ hk']
    refine le_trans ?_ h₂.1
    unfold N T
    rw [←Real.exp_log hk',←Real.exp_add]
    apply Real.exp_monotone
    linarith only [hb,mul_nonneg ht.le l.wait_nonneg]
  refine ⟨I,inferInstance,T,ht',?_,?_⟩
  · rw [eq]
    exact Nat.le_ceil N
  intro g hg
  exact l.sprout p h₁ h hc he (eq.le.trans (Nat.ceil_mono he')) g hg

end FixedSlices
