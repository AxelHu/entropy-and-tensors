import GuardedDuality.Boundary
import GuardedDuality.Carousel

/-! # From a realizable price sheet to a connected access structure -/
namespace GuardedDuality.Channel
open SecretForcing
open scoped Classical
noncomputable section

/-- A finite perfect scheme: uniform secret, independent uniform coins
and at most q^C possible values for each share. The quantified lower
bounds use only the resulting access equations. -/
def Achievable (q C : ℕ) : Prop :=
  ∃ (K Ω α : Type) (_ : Field K) (_ : Fintype K) (_ : Fintype Ω)
    (_ : Nonempty Ω) (_ : Fintype α) (d : α) (f : Shares α K Ω),
    Fintype.card K = q ∧ f d = Setoid.ker Prod.fst ∧
    Perfect f ∧ Connected f d ∧ (∀ i, Pay q C (f i)) ∧
    Boundary (rank f) d C

namespace Chart
open Role
variable {α I Ω K : Type} {C : ℕ} {c : Chart α I C} [Field K] {f : Shares α K Ω}

theorem connected (c : Chart α I C) (solo : ∀ x, Hides f {x})
    (pair : ∀ x, ∃ y, c.key y = 1 ∧ Reads f {y,x}) :
    Connected (c.share f) dealer := by
  intro x ne
  cases x with
  | dealer => exact (ne rfl).elim
  | node v =>
    cases v with
    | inl x =>
      obtain ⟨y,_,q⟩ := pair x
      refine ⟨{c.old y},by simp [old],(private_old (c := c) (solo y)).less ?_,read_old ?_⟩
      · simp
      · exact q.more (by rintro _ (rfl|rfl) <;> simp [old])
    | inr i =>
      refine ⟨{last i},by simp,hidden ?_ ?_ ?_ ?_,read_last (i := i) ?_ ?_⟩
      · simpa [Set.preimage,old] using hidden_empty f
      all_goals simp [sel]
  | last i =>
    refine ⟨{c.sel i},by simp [sel],hidden ?_ ?_ ?_ ?_,read_last (i := i) ?_ ?_⟩
    · simpa [Set.preimage,old,sel] using hidden_empty f
    all_goals simp [sel]
  | edge e =>
    refine ⟨{c.sel (c.source e),node e.1},by simp [sel],
      hidden ?_ ?_ ?_ ?_,read_edge (e := e) (by simp) (by simp) (by simp)⟩
    · rcases e with ⟨x,j⟩
      cases x with
      | inl x => simpa [Set.preimage,sel,old] using solo x
      | inr i => simpa [Set.preimage,sel,old] using hidden_empty f
    all_goals simp [sel]

variable [Fintype α] [Fintype I] [Fintype K] [Fintype Ω] [Nonempty Ω]

lemma tight (solo : ∀ x, Hides f {x}) {x y : α}
    (hx : c.key x = 1) (hy : c.key y = 1) (pair : Reads f {y,x}) :
    ∀ s : Rank c.Role, Same (rank (c.share f)) s {dealer} →
      ∃ i, (C : ℝ) ≤ s.h {i} := by
  have a := invoice (c := c) solo hy pair
  rw [hx,Nat.cast_one] at a
  exact fun _ same => a.tight (c.static (solo y)) same

theorem realizes [Nonempty I] {H : ℝ} {q : ℕ} (hq : Fintype.card K = q) (hQ : q ≤ 128)
    (c : Chart α I C) (big : 1 < C)
    (cert : Perfect f) (solo : ∀ x, Hides f {x})
    (costs : ∀ x, Pay q (c.key x) (f x))
    (has : ∀ x, ∃ y, c.key y = 1 ∧ Reads f {y,x}) (unit : ∃ x, c.key x = 1)
    (main : Point → α) (inj : Function.Injective main) {o : Set c.Role}
    (plan : (c.sheet f).Plan o (c.old ∘ main) (target q) H 128) :
    Achievable q C := by
  subst q
  have cheap := c.charged f costs
  refine ⟨K,c.Noise K Ω,c.Role,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,(dealer : c.Role),c.share f,rfl,rfl,
    c.perfect cert,c.connected solo has,cheap,?_⟩
  have whole : Reads (c.share f) {dealer}ᶜ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact read_last (i := i) (by simp [sel]) (by simp)
  have one := (hidden_empty (c.share f)).one (d := dealer) rfl
  obtain ⟨x,hx⟩ := unit
  obtain ⟨y,hy,r⟩ := has x
  refine at_boundary (by exact_mod_cast big) (by simpa using one) (whole.zero rfl)
    (fun i => budget (cheap i)) (tight (c := c) solo hx hy r) ?_ ?_
    plan (amplification solo has) (field_many K) (by exact_mod_cast hQ)
  · exact fun _ _ h => inj (Sum.inl.inj (Role.node.inj h))
  · rw [Set.disjoint_left]
    rintro _ ⟨i,_,rfl⟩
    simp [aux,old]

end Chart
end
end GuardedDuality.Channel
