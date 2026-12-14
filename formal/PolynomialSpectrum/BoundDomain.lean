import PolynomialSpectrum.Period
import PolynomialSpectrum.Dilation
import PolynomialSpectrum.Split

/-! Period reduction to a common exponent in both input blocks. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
  {d M N : ℕ}

lemma input_period (ann : ∀ a : A, N • a = 0) {P : X → A} (hp : Poly d P) (h : X) :
    N^d • h ∈ periods P := by
  induction d generalizing P with
  | zero =>
    rw [Poly] at hp
    exact fun x => hp _ _
  | succ d ih =>
    let a := N^d • h
    have hh (x : X) : P (x+a) = P x + (P a - P 0) := by
      have e := ih (poly_succ.mp hp x) 0
      change P (0+a+x) - P (0+a) = P (0+x) - P 0 at e
      rw [zero_add,zero_add,add_comm a x] at e
      rw [sub_eq_iff_eq_add.mp e]
      abel
    have he (m : ℕ) (x : X) : P (x+m • a) = P x + m • (P a - P 0) := by
      induction m with
      | zero => simp
      | succ m u => rw [succ_nsmul,←add_assoc,hh,u,succ_nsmul,add_assoc]
    intro x
    rw [pow_succ',mul_smul]
    change P (x + N • a) = P x
    rw [he,ann,add_zero]

lemma descend_poly (π : X →+ Y) (hs : Function.Surjective π)
    {P : Y → A} (h : Poly d (fun x => P (π x))) : Poly d P := by
  induction d generalizing P with
  | zero =>
    rw [Poly] at *
    intro x y
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := hs y
    exact h u v
  | succ d ih =>
    apply poly_succ.mpr
    intro y
    obtain ⟨x,rfl⟩ := hs y
    apply ih
    convert poly_succ.mp h x using 1
    funext t
    rw [diff,diff,map_add]

abbrev reduced (M : ℕ) (X : Type) [AddCommGroup X] := X ⧸ (times X M).range

def reduce (M : ℕ) (X : Type) [AddCommGroup X] : X →+ reduced M X :=
  QuotientAddGroup.mk' _

lemma reduce_onto (M : ℕ) (X : Type) [AddCommGroup X] :
    Function.Surjective (reduce M X) := QuotientAddGroup.mk'_surjective _

lemma killed (a : reduced M X) : M • a = 0 := by
  obtain ⟨x,rfl⟩ := reduce_onto M X a
  rw [←map_nsmul,←map_zero (reduce M X)]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨x,(sub_zero _).symm⟩

def proj (M : ℕ) (X Y : Type) [AddCommGroup X] [AddCommGroup Y] :=
  (reduce M X).prodMap (reduce M Y)

lemma proj_onto (M : ℕ) (X Y : Type) [AddCommGroup X] [AddCommGroup Y] :
    Function.Surjective (proj M X Y) := (reduce_onto M X).prodMap (reduce_onto M Y)

lemma reduce_factor (ann : ∀ a : A, N • a = 0) {P : X × Y → A} (hp : Poly d P) :
    ∃ R : reduced (N^d) X × reduced (N^d) Y → A,
      Poly d R ∧ ∀ p, R (proj (N^d) X Y p) = P p := by
  let m := N^d
  obtain ⟨g,hg⟩ := (proj_onto m X Y).hasRightInverse
  let R (p : reduced m X × reduced m Y) := P (g p)
  have e (p : X × Y) : R (proj m X Y p) = P p := by
    let q := g (proj m X Y p)
    have he : proj m X Y q = proj m X Y p := hg _
    obtain ⟨x,hx⟩ := QuotientAddGroup.eq_iff_sub_mem.mp
      (show reduce m X q.1 = reduce m X p.1 from congrArg Prod.fst he)
    obtain ⟨y,hy⟩ := QuotientAddGroup.eq_iff_sub_mem.mp
      (show reduce m Y q.2 = reduce m Y p.2 from congrArg Prod.snd he)
    have eq : m • (x,y) = q - p := Prod.ext hx hy
    change P q = P p
    have hh : P (p+m • (x,y)) = P p := input_period ann hp (x,y) p
    rwa [eq,add_sub_cancel] at hh
  exact ⟨R,descend_poly _ (proj_onto m X Y) (by simpa only [e] using hp),e⟩

end PolynomialSpectrum
