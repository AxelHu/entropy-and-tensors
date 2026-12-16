import BinaryHyperplanes.GramRank

/-! Ordered representations as the incidences with the normal map. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module Function
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]
variable {B : V →ₗ[K] V →ₗ[K] W} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype V]

noncomputable def reps (B : V →ₗ[K] V →ₗ[K] W) (e : W) :=
  Nat.card {p : V × V // B p.1 p.2 = e}

omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem Parameter.number (P : Parameter B) (h : Regular B)
    {e : W} (ne : e ≠ 0) :
    #(univ.filter fun x => P.g x e = 0) = reps B e + 1 := by
  classical
  let S := univ.filter fun x => P.g x e = 0
  have zero : (0 : V) ∈ S := mem_filter.mpr ⟨mem_univ _,by rw [P.zero];rfl⟩
  let R := {p : V × V // B p.1 p.2 = e}
  have nx (p : R) : p.val.1 ≠ 0 := by
    intro k
    have w := p.property
    simp [k] at w
    exact ne w.symm
  let f : R → (S.erase 0) := fun p =>
    ⟨p.val.1,mem_erase.mpr ⟨nx p,mem_filter.mpr ⟨mem_univ _,(P.fibre _ (nx p) e).mpr
      ⟨p.val.2,p.property⟩⟩⟩⟩
  have inj : Injective f := by
    rintro ⟨⟨x,y⟩,a⟩ ⟨⟨z,t⟩,b⟩ q
    have ex : x = z := congrArg Subtype.val q
    subst z
    have ey : y = t := h x (nx ⟨(x,y),a⟩) (a.trans b.symm)
    subst t
    rfl
  have surj : Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨xn,xh⟩ := mem_erase.mp hx
    obtain ⟨y,hy⟩ := (P.fibre _ xn e).mp (mem_filter.mp xh).2
    exact ⟨⟨(x,y),hy⟩,rfl⟩
  have eq := Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  change reps B e = Nat.card ↥(S.erase 0) at eq
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at eq
  rw [eq]
  exact (card_erase_add_one zero).symm

variable [Fintype (Dual K W)]
omit [FiniteDimensional K V] [FiniteDimensional K W] in
theorem Parameter.size (P : Parameter B) (s : ∀ x y, B x y = B y x) (h : Regular B)
    (low : Thin B) (b : Basis ι K V) (nt : ∃ x : V, x ≠ 0)
    (dim : finrank K V + 1 = finrank K W) {e : W} (ne : e ≠ 0) :
    #(defects (table B b) e) = 2 * (reps B e + 1) := by
  rw [P.count s low b nt dim ne,P.number h ne]
end BinaryHyperplanes
