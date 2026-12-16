import PowerCrust.Set3

/-! The third coordinate recognizes prefixes, even if the plane coordinates overlap. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

/-- A prefix of length n, described by the properties we will use. -/
structure Block (n : ℕ) (W : E → E) : Prop where
  maps : Set.MapsTo W K K
  tag : ∀ z : E, (W z).2.2 - (W 0).2.2 = p^(3*n)*z.2.2
  unique : ∀ y ∈ K, |y.2.2 - (W 0).2.2| < p^(3*n) → ∃ z ∈ K, y = W z

lemma Block.empty : Block 0 id := by
  refine ⟨fun _ h => h,?_,fun y hy _ => ⟨y,hy,rfl⟩⟩
  intro z
  simp

lemma Block.step {n : ℕ} {W : E → E} (h : Block n W) (f : E → E) (hf : f = F ∨ f = G) :
    Block (n+1) (f ∘ W) := by
  have hm : Set.MapsTo f K K := by
    rcases hf with rfl|rfl
    · exact K_left
    exact K_right
  have ht (x y : E) : (f x).2.2 - (f y).2.2 = p^3*(x.2.2-y.2.2) := by
    rcases hf with rfl|rfl <;> dsimp [F,G] <;> ring
  have hpow : p^(3*(n+1)) = p^3 * p^(3*n) := by
    rw [Nat.mul_add,Nat.mul_one,pow_add,mul_comm]
  refine ⟨hm.comp h.maps,?_,?_⟩
  · intro z
    rw [Function.comp_apply,Function.comp_apply,ht,h.tag,hpow,mul_assoc]
  intro y hy hy'
  have hx : ∃ x ∈ K, y = f x := by
    have ha := pm (show 3 ≤ 3*(n+1) by omega)
    have hd : |y.2.2 - (f (W 0)).2.2| < 1/8 :=
      hy'.trans_le (ha.trans (by norm_num [p]))
    rw [abs_lt] at hd
    rw [K_invariant] at hy
    rcases hy with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩ <;> rcases hf with rfl|rfl
    · exact ⟨x,hx,rfl⟩
    · linarith [cube_gap (K_sub hx) (K_sub (h.maps K_start))]
    · linarith [cube_gap (K_sub (h.maps K_start)) (K_sub hx)]
    · exact ⟨x,hx,rfl⟩
  obtain ⟨x,hx,rfl⟩ := hx
  rw [Function.comp_apply,ht,abs_mul,abs_of_pos (pw 3),hpow] at hy'
  obtain ⟨z,hz,rfl⟩ := h.unique x hx ((mul_lt_mul_iff_right₀ (pw 3)).mp hy')
  exact ⟨z,hz,rfl⟩

def run (k : ℕ) (x : E) : E := F^[k] (G x)

lemma Block.extend {n : ℕ} {W : E → E} (h : Block n W) (k : ℕ) :
    Block (n+k+1) (run k ∘ W) := by
  induction k with
  | zero => exact h.step G (Or.inr rfl)
  | succ k ih =>
    have e : run (k+1) ∘ W = F ∘ (run k ∘ W) := by
      funext x
      simp only [Function.comp_apply,run,Function.iterate_succ_apply']
    rw [e]
    exact ih.step F (Or.inl rfl)
end

end PowerCrust
