import CyclicCovers.SumLayers

/-! Every cover rounds to a clone-constant cover. The l1 movement is at
most three times the saving. Equality of costs forces equal weights. -/
namespace CyclicCovers.Sparse
open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
  {H : Finset (Finset V)} {Γ : Finset V → (V → I) → Prop}
  {b : Finset V → ℕ} {a : V → ℕ} {w : V → I → ℕ} {K r : ℕ}

def Best (H : Finset (Finset V)) (b : Finset V → ℕ) (a : V → ℕ) : Prop :=
  Meets H b a ∧ ∀ f, Meets H b f → ∑ v, a v ≤ ∑ v, f v

def BestLift (H : Finset (Finset V)) (Γ : Finset V → (V → I) → Prop)
    (b : Finset V → ℕ) (w : V → I → ℕ) : Prop :=
  MeetsLift H Γ b w ∧ ∀ f, MeetsLift H Γ b f → weight w ≤ weight f

omit [DecidableEq V] in
lemma entry (w : V → I → ℕ) (v : V) (i : I) : w v i ≤ weight w := by
  apply le_trans (single_le_sum (f := w v) (fun _ _ => Nat.zero_le _) (mem_univ i))
  exact single_le_sum (f := fun u => ∑ j, w u j) (fun _ _ => Nat.zero_le _) (mem_univ v)

omit [DecidableEq V] in
lemma clone_cost (a : V → ℕ) :
    weight (fun v (_ : I) => a v) = Fintype.card I * ∑ v, a v := by
  simp only [weight,sum_const,card_univ,smul_eq_mul,mul_sum]

omit [DecidableEq V] [Fintype V] [Fintype I] in
lemma clone_feasible (ha : Meets H b a) :
    MeetsLift H Γ b (fun v _ => a v) := fun e he _ _ => ha e he

theorem round (hr : Fintype.card V < r) (hk : 0 < K) (ht : K ≤ Fintype.card I)
    (hb : Boxes H Γ K) (hx : Expands H Γ K (2*r*r)) (hw : MeetsLift H Γ b w) :
    ∃ f, Meets H b f ∧
      weight (minus w f) + weight (plus w f) + 3 * (Fintype.card I * ∑ v, f v)
        ≤ 3 * weight w := by
  obtain ⟨f,hf,ha,hc⟩ := truncate hk ht hb hw
  have := double hr hx hw ha hc
  have := balance f w
  exact ⟨f,hf,by omega⟩

theorem rigidity (hr : Fintype.card V < r) (hk : 0 < K) (ht : K ≤ Fintype.card I)
    (hb : Boxes H Γ K) (hx : Expands H Γ K (2*r*r)) :
    BestLift H Γ b w ↔ ∃ f, Best H b f ∧ ∀ v i, w v i = f v := by
  constructor
  · intro hw
    obtain ⟨f,hf,hm⟩ := round hr hk ht hb hx hw.1
    have hh := hw.2 _ (clone_feasible hf)
    rw [clone_cost] at hh
    refine ⟨f,⟨hf,?_⟩,?_⟩
    · intro g hg
      have hu := hw.2 _ (clone_feasible hg)
      rw [clone_cost] at hu
      exact le_of_mul_le_mul_left (by omega : Fintype.card I * (∑ v, f v) ≤
        Fintype.card I * (∑ v, g v)) (hk.trans_le ht)
    · intro v i
      have h₁ := entry (minus w f) v i
      have h₂ := entry (plus w f) v i
      change f v - w v i ≤ weight (minus w f) at h₁
      change w v i - f v ≤ weight (plus w f) at h₂
      omega
  · rintro ⟨f,hf,he⟩
    rw [show w = fun v _ => f v from funext (fun v => funext (he v))]
    refine ⟨clone_feasible hf.1,?_⟩
    intro g hg
    obtain ⟨a,ha,hm⟩ := round hr hk ht hb hx hg
    rw [clone_cost]
    exact le_trans (Nat.mul_le_mul_left _ (hf.2 _ ha)) (by omega)

end CyclicCovers.Sparse
