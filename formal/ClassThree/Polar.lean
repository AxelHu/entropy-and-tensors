import ClassThree.Frame
import ClassThree.Triad

/-! # Polarizing the discrepancy of a lift -/
namespace ClassThree
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G L : Type*} [Group G] [Low G] [CommGroup L] {A B C D : Subgroup G}

namespace Wing
variable {X Y P : L →* G} (s : Wing A C D X Y P)

omit [Low G] in
lemma ctr (x : L) {u : G} (hu : u ∈ A) : Commute (s.a x).val u :=
  guard s.ca (s.a x).property.1 (s.a x).property.2 hu

include s in
lemma shunt (x y : L) :
    (Y x)⁻¹ * X y = ⁅X y,Y x⁆ * (X y * (Y x)⁻¹) := by
  have k := guard s.ca (mulComm (s.ax y) (s.ay x).1) (low _ _) (s.ay x).1
  apply mul_left_cancel (a := Y x)
  rw [← mul_assoc (Y x) ⁅X y,Y x⁆,k.symm.eq,commutatorElement_def]
  group

lemma polar (x y : L) :
    (s.a (x*y)).val = (s.a x).val * (s.a y).val * ⁅X y,Y x⁆ := by
  have k := guard s.ca (mulComm (s.ax y) (s.ay x).1) (low _ _)
    (A.mul_mem (A.mul_mem (s.ax y) (A.inv_mem (s.ay x).1)) (A.inv_mem (s.ay y).1))
  have ax := s.ctr x (s.ap y).1
  have ay : Commute (Y x) (Y y) := ((Commute.all x y).map Y)
  have az := (s.ctr x (mulComm (s.ax y) (s.ay x).1)).symm
  have bz := (s.ctr y (mulComm (s.ax y) (s.ay x).1)).symm
  apply mul_left_cancel (a := X (x*y) * (Y (x*y))⁻¹)
  calc
    _ = P x * P y := by rw [← s.lift,map_mul]
    _ = X x * ((Y x)⁻¹ * X y) * (Y y)⁻¹ * (s.a y).val * (s.a x).val := by
      rw [s.lift x,mul_assoc _ _ (P y),ax.eq,s.lift y]
      simp only [mul_assoc]
    _ = X x * (X y * (Y x)⁻¹ * (Y y)⁻¹) * ⁅X y,Y x⁆ *
        (s.a y).val * (s.a x).val := by
      rw [s.shunt,← mul_assoc _ (X y * (Y x)⁻¹),mul_assoc (X x) _ (Y y)⁻¹,
        mul_assoc ⁅X y,Y x⁆,k.eq]
      simp only [mul_assoc]
    _ = _ := by
      rw [map_mul,map_mul,ay.eq,mul_inv_rev]
      have r := s.ctr y (s.a x).property.1
      simp only [mul_assoc]
      rw [r.eq,(az.mul_right bz).eq]
      simp only [mul_assoc]

end Wing
end ClassThree
