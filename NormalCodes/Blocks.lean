import NormalCodes.Split

/-! # Removing one independent coset digit -/
namespace NormalCodes
open Subgroup
variable {G : Type*} [Group G] [Finite G] {P H : Subgroup G}
variable {A B : Type*} [Group A] [Group B]

/-- Digits of a subgroup are the left cosets it meets. -/
def Digit (H : Subgroup G) (a : A →* G) : Type _ :=
  Set.range fun x => (a x : G ⧸ H)

instance (H : Subgroup G) (a : A →* G) : Finite (Digit H a) := by
  unfold Digit
  infer_instance

omit [Finite G] in
private lemma rep (a : A →* G) (b : B →* G)
    (hr : b.range = a.range ⊓ H)
    (hc : ∀ x, ∃ y, a x * (b y)⁻¹ ∈ P) (d : Digit H a) :
    ∃ r : G, r ∈ a.range ∧ r ∈ P ∧ (r : G ⧸ H) = d.val := by
  obtain ⟨d,x,rfl⟩ := d
  obtain ⟨y,hy⟩ := hc x
  have hb : b y ∈ a.range ⊓ H := by rw [← hr]; exact ⟨y, rfl⟩
  refine ⟨_, a.range.mul_mem (show a x ∈ a.range from ⟨x, rfl⟩) (a.range.inv_mem hb.1), hy, ?_⟩
  apply QuotientGroup.eq.mpr
  simpa using hb.2

omit [Finite G] in
private lemma relate (s : Split P H) {D : Type*} (r : D → G)
    (rp : ∀ d, r d ∈ P)
    (rd : Function.Injective fun d => (r d : G ⧸ H))
    (K : Subgroup G) [K.Normal] (d d' : D) (x y : G) (hx : x ∈ H) (hy : y ∈ H) :
    (r d * x)⁻¹ * (r d' * y) ∈ K ↔ (P ≤ K ∨ d = d') ∧ x⁻¹ * y ∈ K := by
  by_cases h : P ≤ K
  · simp only [h, true_or, true_and, ← QuotientGroup.eq]
    let q := QuotientGroup.mk' K
    have hz (a : D) : q (r a) = 1 := (QuotientGroup.eq_one_iff (r a)).mpr (h (rp a))
    change q (r d * x) = q (r d' * y) ↔ q x = q y
    rw [map_mul, map_mul, hz, hz, one_mul, one_mul]
  have hk := (s.dichotomy K inferInstance).resolve_left h
  constructor
  · intro hxy
    have eq : d = d' := by
      apply rd
      have he : ((r d * x : G) : G ⧸ H) = ↑(r d' * y) := QuotientGroup.eq.mpr (hk hxy)
      have hv (d : D) (x : G) (hx : x ∈ H) : ((r d * x : G) : G ⧸ H) = ↑(r d) :=
        QuotientGroup.eq.mpr (by simpa using H.inv_mem hx)
      exact (hv d x hx).symm.trans (he.trans (hv d' y hy))
    subst d'
    exact ⟨Or.inr rfl, by simpa using hxy⟩
  · rintro ⟨hh,hxy⟩
    obtain rfl := hh.resolve_left h
    simpa using hxy

omit [Finite G] in
/-- Split an embedded subgroup into one digit and its intersection with `H`.
The same equivalence simultaneously treats all normal subgroups. -/
lemma Split.blocks (s : Split P H) (a : A →* G) (b : B →* G)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hr : b.range = a.range ⊓ H)
    (hc : ∀ x, ∃ y, a x * (b y)⁻¹ ∈ P) :
    ∃ e : Digit H a × B ≃ A, ∀ K : Subgroup G, K.Normal →
      ∀ d d' : Digit H a, ∀ x y : B,
        (a (e (d,x)))⁻¹ * a (e (d',y)) ∈ K ↔
          (P ≤ K ∨ d = d') ∧ (b x)⁻¹ * b y ∈ K := by
  classical
  choose r hra hrp hrd using rep a b hr hc
  have hrd' : Function.Injective fun d => (r d : G ⧸ H) := by
    intro i j he
    exact Subtype.ext ((hrd i).symm.trans (he.trans (hrd j)))
  have hbr (y : B) : b y ∈ a.range ⊓ H := by rw [← hr]; exact ⟨y, rfl⟩
  have hex (z : Digit H a × B) : ∃ c : A, a c = r z.1 * b z.2 :=
    a.range.mul_mem (hra _) (hbr _).1
  choose f hf using hex
  have hm (d : Digit H a) (x : B) : (a (f (d,x)) : G ⧸ H) = d.val := by
    rw [hf, ← hrd]
    apply QuotientGroup.eq.mpr
    simpa using H.inv_mem (hbr x).2
  have hin : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hi : i = j := Subtype.ext (by rw [← hm i x, he, hm])
    subst j
    have he' := congrArg a he
    rw [hf, hf] at he'
    exact Prod.ext rfl (hb (mul_left_cancel he'))
  have hsur : Function.Surjective f := by
    intro z
    let d : Digit H a := ⟨↑(a z), z, rfl⟩
    have hz : (r d)⁻¹ * a z ∈ H := QuotientGroup.eq.mp (hrd d)
    have hbz : (r d)⁻¹ * a z ∈ b.range := by
      rw [hr]
      exact ⟨a.range.mul_mem (a.range.inv_mem (hra d)) (show a z ∈ a.range from ⟨z, rfl⟩), hz⟩
    obtain ⟨y,hy⟩ := hbz
    exact ⟨(d,y), ha (by rw [hf]; simpa using (mul_eq_of_eq_inv_mul hy))⟩
  refine ⟨Equiv.ofBijective f ⟨hin, hsur⟩, fun K hK d d' x y => ?_⟩
  simp only [Equiv.ofBijective_apply, hf]
  exact relate s r hrp hrd' K d d' _ _ (hbr x).2 (hbr y).2

end NormalCodes
