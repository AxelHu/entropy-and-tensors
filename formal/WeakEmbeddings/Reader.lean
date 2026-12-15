import WeakEmbeddings.Factor

/-! Build a prefix-coherent assignment backwards, choosing the same parent for equal maps. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {s : ℕ → ℝ} {y : Ω → F}
    {T i j : ℕ}

structure Reads (ψ : A → Sim F) (Y : Set F) (s : ℕ → ℝ) (y : Ω → F)
    (T : ℕ) (f : Ω → ℕ → Sim F) : Prop where
  valid : ∀ a, ∀ i ≤ T, Node ψ (s i) (f a i) ∧ (f a i).back (y a) ∈ Y
  follows : ∀ a, ∀ i j, i ≤ j → j ≤ T →
    Node ψ (s j / (f a i).r) (part (f a i) (f a j))
  earlier : ∀ a b, ∀ i j, i ≤ j → j ≤ T → f a j = f b j → f a i = f b i

lemma Node.prev (ψ : A → Sim F) {u v : ℝ} (hu : u ≤ v) :
    ∃ P : Sim F → Sim F, ∀ q : Sim F, Node ψ u q →
      Node ψ v (P q) ∧ Node ψ (u/(P q).r) (part (P q) q) := by
  have hx (q : Sim F) : ∃ p : Sim F, Node ψ u q →
      Node ψ v p ∧ Node ψ (u/p.r) (part p q) := by
    by_cases hq : Node ψ u q
    · obtain ⟨p,w,hp,hw,he⟩ := hq.split hu
      refine ⟨p,fun _ => ⟨hp,?_⟩⟩
      rwa [show part p q = w from chain_inj ((chain_part p q).trans he)]
    exact ⟨q,fun h => (hq h).elim⟩
  choose P hP using hx
  exact ⟨P,hP⟩

lemma reads_terminal (hy : Attr ψ Y) (hs : Antitone s) (g : Ω → Sim F)
    (hg : ∀ a, Node ψ (s T) (g a) ∧ (g a).back (y a) ∈ Y) :
    ∃ f, Reads ψ Y s y T f ∧ ∀ a, f a T = g a := by
  induction T generalizing g with
  | zero =>
    refine ⟨fun a _ => g a,⟨fun a i hi => by simpa [show i = 0 by omega] using hg a,
      ?_,fun _ _ _ _ _ _ he => he⟩,fun _ => rfl⟩
    intro a i j _ hj
    rw [show j = 0 by omega,part_self]
    exact ⟨[],(le_div_iff₀ (g a).pos).mpr (by simpa using (hg a).1.upper),rfl⟩
  | succ T ih =>
    obtain ⟨P,hP⟩ := Node.prev ψ (hs (Nat.le_succ T))
    have hh (a : Ω) := hP (g a) (hg a).1
    obtain ⟨f,hf,he⟩ := ih (fun a => P (g a))
      (fun a => ⟨(hh a).1,decrease_back hy (hh a).2 (hg a).2⟩)
    refine ⟨fun a i => if i ≤ T then f a i else g a,⟨?_,?_,?_⟩,fun a => by simp⟩
    · intro a i hi
      split
      · exact hf.valid a _ (by omega)
      rw [show i = T+1 by omega]
      exact hg a
    · intro a i j hij hj
      by_cases h : j ≤ T
      · simpa only [if_pos h,if_pos (hij.trans h)] using hf.follows a i j hij h
      rw [show j = T+1 by omega,if_neg (by omega : ¬T+1 ≤ T)]
      split
      · rename_i h
        have step := (hh a).2
        rw [← he a] at step
        have hw := (hf.follows a i T h le_rfl).join
          (r:=s (T+1)/(f a i).r) (q:=part (f a T) (g a))
          (by rw [part_r,div_div_div_cancel_right₀ (f a i).ne]; exact step)
          (div_le_div_of_nonneg_right (hs (Nat.le_succ T)) (f a i).pos.le)
        rwa [part_mul] at hw
      rw [part_self]
      exact ⟨[],(le_div_iff₀ (g a).pos).mpr (by simpa using (hg a).1.upper),rfl⟩
    intro a b i j hij hj eq
    by_cases hi : i ≤ T
    · rw [if_pos hi,if_pos hi]
      split at eq
      · rename_i hj'
        exact hf.earlier a b i j hij hj' eq
      exact hf.earlier a b i T hi le_rfl (by rw [he,he,eq])
    simpa only [if_neg hi,if_neg (by omega : ¬j ≤ T)] using eq

lemma reads_exists [Fintype A] (hy : Attr ψ Y) (hs : Antitone s) (hp : 0 < s T)
    (h : ∀ a, y a ∈ Y) :
    ∃ f, Reads ψ Y s y T f := by
  choose g hg hg' using fun a => Node.stop hy hp (h a)
  obtain ⟨f,hf,_⟩ := reads_terminal hy hs g (fun a => ⟨hg a,hg' a⟩)
  exact ⟨f,hf⟩

end WeakEmbeddings
