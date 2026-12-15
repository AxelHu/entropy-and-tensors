import ExteriorSieve.Bucket

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι]

variable [FiniteDimensional K W] [Finite K] [Finite W] {n : ℕ}

omit [Finite K] [Finite W] in
lemma all_cost :
    Nat.card (ι → Bil K W) = Nat.card K ^ (finrank K W * finrank K W * Nat.card ι) := by
  rw [Nat.card_fun,count_maps,Subspace.dual_finrank_eq,←pow_mul]

lemma shell_cost {d u : ℕ} (ht : Nat.card ι ≤ Nat.card K ^ u) :
    Nat.card {F : ι → Bil K W // weight F = d} ≤
      Nat.card K ^ ((u+2*finrank K W) * d) := by
  apply (weight_count _).trans
  rw [pow_mul (Nat.card K) (u+_),pow_add]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ht) _

private lemma cost_gap {r n d u a L g : ℕ}
    (ha : 0 < a) (hl : 2*a ≤ d) (hh : d < 2*L)
    (hn : 2*L + 6*r + 4*u ≤ n) (hg : g + (6*r+4*u+a)*a ≤ a*n) :
    g + ((u+2*r)*d + (u+d/2)*(d/2)) ≤ d/2*n := by
  let t := d/2
  have x : a ≤ t := by unfold t;omega
  have y : t ≤ L := by unfold t;omega
  have h₁ : (u+2*r)*d + (u+t)*t ≤ (6*r+4*u+t)*t := by
    have h₂ : d ≤ 3*t := by unfold t; omega
    have h₃ := Nat.mul_le_mul_left (u+2*r) h₂
    apply (Nat.add_le_add_right h₃ ((u+t)*t)).trans
    exact le_of_eq (by ring)
  apply (Nat.add_le_add_left h₁ g).trans
  have hz : t+a+(6*r+4*u) ≤ n := by omega
  have h₄ := Nat.mul_le_mul_left (t-a) hz
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le x
  change g + (6*r+4*u+t)*t ≤ t*n
  rw [hb]
  rw [hb,Nat.add_sub_cancel_left] at h₄
  calc
    _ = g + (6*r+4*u+a)*a + b*(a+b+a+(6*r+4*u)) := by ring
    _ ≤ a*n + b*n := Nat.add_le_add hg h₄
    _ = _ := by ring

def heavy (K : Type) [Field K] [Module K W] (a : ℕ) (x : Fin n → ι → W) : Prop :=
  ∃ F : ι → Bil K W, 2*a ≤ weight F ∧ supports F x

/-- Unified bound for all long bivector relations; no independence hypothesis
on the candidate points is built into the count. -/
lemma heavy_bound {a u L g : ℕ} (ha : 0 < a)
    (hn : 2*L + 6*finrank K W + 4*u ≤ n)
    (ht : Nat.card ι ≤ Nat.card K ^ u) (hu : n+1 ≤ Nat.card K ^ u)
    (hg : g + (6*finrank K W+4*u+a)*a ≤ a*n)
    (hz : g + (finrank K W * finrank K W * Nat.card ι + (u+L)*L) ≤ L*n) :
    Nat.card {x : Fin n → ι → W // heavy K a x} * Nat.card K ^ g ≤
      (2*L+1) * Nat.card (Fin n → ι → W) := by
  let test (j : Fin (2*L+1)) (x : Fin n → ι → W) :=
    ∃ F : ι → Bil K W, 2*a ≤ weight F ∧ min (weight F) (2*L) = j.val ∧ supports F x
  have cov (x : Fin n → ι → W) (hx : heavy K a x) : ∃ j, test j x := by
    obtain ⟨F,hf,e⟩ := hx
    exact ⟨⟨min (weight F) (2*L),by omega⟩,F,hf,rfl,e⟩
  have each (j : Fin (2*L+1)) :
      Nat.card {x // test j x} * Nat.card K ^ g ≤ Nat.card (Fin n → ι → W) := by
    by_cases b : j.val = 2*L
    · refine bucket (fun F => 2*L ≤ weight F) _ hu (fun _ h => h) ?_ hz ?_
      · rw [←all_cost]
        exact Nat.card_le_card_of_injective _ Subtype.val_injective
      · rintro x ⟨F,_,ef,hs⟩
        exact ⟨F,by omega,hs⟩
    by_cases low : 2*a ≤ j.val
    · have hgap := cost_gap (r := finrank K W) ha low (by omega) hn hg
      refine bucket (fun F => weight F = j.val) _ hu (fun _ h => by omega)
        (shell_cost ht) hgap ?_
      rintro x ⟨F,_,ef,hs⟩
      exact ⟨F,by omega,hs⟩
    haveI : IsEmpty {x // test j x} := ⟨by
      rintro ⟨x,F,hf,ef,_⟩
      omega⟩
    simp
  simpa using scaled_union (heavy K a) test (pow_pos Nat.card_pos g) cov each

end ExteriorSieve
end
