import ClassThree.Level
import ClassThree.Radicals

/-! # Descent for a cyclic polar tensor over arbitrary finite abelian groups -/
namespace ClassThree
open Subgroup
variable {L W : Type*} [CommGroup L] [CommGroup W] [Finite L] [Finite W]

def Cyclic (f : L → L →* W) :=
  ∀ x y z, pol f x y z * pol f y z x * pol f z x y = 1

theorem cut (f : L → L →* W) (hcyc : Cyclic f) (K : Subgroup L)
    (D U : Subgroup (L →* W)) (hD : D ≤ U) (hDK : ∀ u ∈ D, ∀ x ∈ K, u x = 1)
    (hf : ∀ x ∈ K, f x ∈ U) :
    ∃ (J : Subgroup L) (V : Subgroup (L →* W)), J ≤ K ∧ D ≤ V ∧
      (∀ x ∈ J, f x ∈ V) ∧ (∀ a ∈ V, ∀ x ∈ J, a x = 1) ∧
      Nat.card K * Nat.card V ^ 2 ≤ Nat.card J * Nat.card U ^ 2 := by
  by_cases ht : ∀ u ∈ U, ∀ x ∈ K, u x = 1
  · exact ⟨K,U,le_rfl,hD,hf,ht,le_rfl⟩
  push Not at ht
  obtain ⟨u,hu,x,hx,hn⟩ := ht
  obtain ⟨χ,P,R,hP,hR,ha,hb,hsize⟩ := radicals K U hu hx hn
  have hDR : D ≤ R := by
    intro a h
    exact hb a (hD h) fun z hz => by rw [hDK a h z hz, map_one]
  have hp (x : L) (hx : x ∈ K) (y : L) (hy : y ∈ K) : pol f x y ∈ U :=
    U.div_mem (hf _ (K.mul_mem hx hy)) (U.mul_mem (hf x hx) (hf y hy))
  have hpp (x : L) (hx : x ∈ P) (y : L) (hy : y ∈ P) : pol f x y ∈ R := by
    refine hb _ (hp x (hP hx) y (hP hy)) ?_
    intro z hz
    have eq := congrArg χ (hcyc x y z)
    rwa [map_mul,map_mul,ha _ hx _ (hp y (hP hy) z hz),
      ha _ hy _ (hp z hz x (hP hx)),mul_one,mul_one,map_one] at eq
  obtain ⟨Q,hQ,hfQ,hsizeQ⟩ := level P hR.le (fun x h => hf x (hP h)) hpp
  obtain ⟨J,V,hJ,hV,hfJ,hvJ,hsJ⟩ := cut f hcyc Q D R hDR
    (fun a h x h' => hDK a h x (hP (hQ h'))) hfQ
  refine ⟨J,V,hJ.trans (hQ.trans hP),hV,hfJ,hvJ,?_⟩
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < Nat.card R ^ 2 from pow_pos Nat.card_pos _)
  calc
    _ = Nat.card V ^ 2 * Nat.card R * (Nat.card K * Nat.card R) := by ring
    _ ≤ Nat.card V ^ 2 * Nat.card R * (Nat.card P * Nat.card U) := Nat.mul_le_mul_left _ hsize
    _ = Nat.card V ^ 2 * Nat.card U * (Nat.card P * Nat.card R) := by ring
    _ ≤ Nat.card V ^ 2 * Nat.card U * (Nat.card Q * Nat.card U) := Nat.mul_le_mul_left _ hsizeQ
    _ = Nat.card U ^ 2 * (Nat.card Q * Nat.card V ^ 2) := by ring
    _ ≤ Nat.card U ^ 2 * (Nat.card J * Nat.card R ^ 2) := Nat.mul_le_mul_left _ hsJ
    _ = _ := by ring
termination_by Nat.card U
decreasing_by
  apply lt_of_not_ge
  intro h
  exact hR.ne (Subgroup.eq_of_le_of_card_ge hR.le h)

end ClassThree
