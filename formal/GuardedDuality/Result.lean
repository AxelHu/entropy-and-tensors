import GuardedDuality.Strict
import GuardedDuality.Normal
import GuardedDuality.MMRV

/-!
# Operational lower bounds from an access certificate

Finite entropy ranks are treated from first principles. On the normal
quotient side, logarithms with an arbitrary real base greater than one
allow normalization by any positive secret size.
-/
namespace GuardedDuality
open SecretForcing
variable {α : Type*} [Fintype α] {r : Rank α} {d : α}

def Beats (s : Rank α) (C : ℝ) : Prop := ∃ i, C < s.h {i}

theorem separation {g : Sheet α} {o E : Set α} {C H q : ℝ} {f : Point → α}
    (whole : r.c {d} {d}ᶜ = 0)
    (inj : Function.Injective f) (hd : Disjoint (slots f Finset.univ) E)
    (plan : g.Plan o f (target q) H 128) (amplified : g.Amplifies r {d} E C)
    (hq : 1 < q) (hQ : q ≤ 128) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ (G : Type) [Group G] [Finite G] (N : α → Subgroup G) {b : ℝ} (hb : 1 < b),
       (∀ i, (N i).Normal) → Same r (Coset.rank N hb) {d} →
         Beats (Coset.rank N hb) (C + ε)) ∧
      (∀ (Ω B : Type) [Fintype Ω] (u : Law Ω) (ξ : α → Ω → B) (s : Rank α) {k : ℝ},
        0 ≤ k → (∀ S, s.h S = k * u.H ξ S) → (∀ S, s.c {d} S = opposite r d S) →
          Beats s (C + ε)) := by
  obtain ⟨⟨x,hx,left⟩,⟨y,hy,right⟩⟩ := strict_gaps whole inj hd plan amplified hq hQ
  refine ⟨min x y,lt_min hx hy,?_,?_⟩
  · intro G _ _ N b hb hn same
    by_contra! h
    unfold Beats at h
    push Not at h
    exact left (Coset.rank N hb) (fun S => (same S).symm)
      (Normal.conditioned hb N hn E f)
      (fun i => (h i).trans (add_le_add le_rfl (min_le_left _ _)))
  · intro Ω B _ u ξ s k pos scale opp
    by_contra! h
    unfold Beats at h
    push Not at h
    exact right s opp (u.normalized ξ _ pos scale inj)
      (fun i => (h i).trans (add_le_add le_rfl (min_le_right _ _)))

end GuardedDuality
