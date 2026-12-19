import BinaryHyperplanes

open Finset Module Function

namespace BinaryHyperplanes.DistanceStatement

/-- Section 5 of the manuscript: the exact minimum of the Hamming
distance to order N−3 Reed–Muller polynomials, when N≥4. The witness
chart uses the actual diagonal evaluations and a transverse coordinate. -/
theorem distance {I V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype (Dual K W)]
    (B : V→ₗ[K] V→ₗ[K] W) (b : Basis I K V) (sym : ∀ x y,B x y=B y x)
    (reg : ∀ x,x≠0 → Injective (B x))
    (thin : ∀ c : Dual K W, c≠0 → ∀ x y, x≠0 → y≠0 →
      (∀ t,c (B x t)=0) → (∀ t,c (B y t)=0) → x=y)
    (dim : finrank K V+1=finrank K W) (N4 : 4≤finrank K W) :
    ∃ (q : W) (E : Dual K W ≃ Finset (Option I)),
      (∀ c i, Syndrome.atBit (E c) (some i)=c (B (b i) (b i))) ∧
      (∀ c, Syndrome.atBit (E c) none=c q) ∧
      let D := fun X => (pencil (table B b) (E.symm X)).det
      let r := 2*((finrank K W-1)/2)+2
      (∃ g, Syndrome.ReedMuller g ∧ Syndrome.hamming D g=r) ∧
        ∀ g, Syndrome.ReedMuller g → r≤Syndrome.hamming D g :=
  ExactDistance.intrinsic_distance B b sym reg thin dim N4

end BinaryHyperplanes.DistanceStatement
