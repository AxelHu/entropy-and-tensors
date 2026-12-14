import TwinFiltration.Step

/-! The three towers imply layer vanishing without any pencil estimate. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
  {m n t : ℕ} {T : Tri X Y Z W} {x a : X} {y b : Y} {z c : Z}

lemma compare_level (hz : BoxZero T U V L) (hm : 2^n = m) (ht : 16*m ≤ t)
    (tx : Tower p m t n U x) (ty : Tower p m t n V y) (tz : Tower p m t n L z)
    (i : ℕ) (hi : i ≤ n)
    (xa : Approx p m t (2^i) U x a) (yb : Approx p m t (2^i) V y b)
    (zc : Approx p m t (2^i) L z c) :
    p^t • T x y z = p^(level t (2^i)) • T a b c := by
  induction i generalizing a b c with
  | zero =>
    have ex : p^t • x = p^t • a := by simpa [offset] using xa.agree
    have ey : p^t • y = p^t • b := by simpa [offset] using yb.agree
    have ez : p^t • z = p^t • c := by simpa [offset] using zc.agree
    calc
      _ = T (p^t • x) y z := by simp
      _ = T a (p^t • y) z := by rw [ex];simp
      _ = T a b (p^t • z) := by rw [ey];simp
      _ = _ := by rw [ez];simp [level,offset]
  | succ i ih =>
    have le := Nat.le_of_succ_le hi
    obtain ⟨a',ha⟩ := tx.levels i le
    obtain ⟨b',hb⟩ := ty.levels i le
    obtain ⟨c',hc⟩ := tz.levels i le
    refine (ih le ha hb hc).trans ?_
    have hs := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans hm.le
    rw [pow_succ'] at xa yb zc hs ⊢
    exact move hz hs ht ha xa hb yb hc zc

lemma terminal (tu : t ≤ 32*m) (ht : 16*m ≤ t)
    (tx : Tower p m t n U x) (xa : Approx p m t m U x a) :
    ∃ a' ∈ depth p m U, a' ∈ guard p m (level t m) (32*m) U ∧
      p^(level t m+32*m) • a = p^(level t m+32*m) • a' := by
  obtain ⟨h,hh,eq⟩ := tx.ceiling
  have hs := (depth p m U).nsmul_mem hh (p^(offset m))
  refine ⟨_,hs,short_guard (by unfold level offset;omega) hs,?_⟩
  apply lift_eq (t:=32*m) _ (by omega)
  rw [←lift_eq xa.agree tu,smul_comm (p^(32*m)),eq,smul_comm]

theorem tower_zero (hz : BoxZero T U V L) (hm : 2^n = m)
    (ht : 16*m ≤ t) (tu : t ≤ 32*m)
    (tx : Tower p m t n U x) (ty : Tower p m t n V y) (tz : Tower p m t n L z) :
    p^t • T x y z = 0 := by
  obtain ⟨a,ha⟩ := tx.levels n le_rfl
  obtain ⟨b,hb⟩ := ty.levels n le_rfl
  obtain ⟨c,hc⟩ := tz.levels n le_rfl
  rw [compare_level hz hm ht tx ty tz n le_rfl ha hb hc,hm]
  rw [hm] at ha hb hc
  obtain ⟨a',_,ga,ea⟩ := terminal tu ht tx ha
  obtain ⟨b',sb,gb,eb⟩ := terminal tu ht ty hb
  obtain ⟨c',sc,gc,ec⟩ := terminal tu ht tz hc
  have hr : t-12*m ≤ level t m := by unfold level offset;omega
  rw [swap_three hz (ha.guarded hr le_rfl) ga (hb.guarded hr le_rfl) gb
    (hc.guarded hr le_rfl) gc ea eb ec]
  exact short_kill hz ga sb sc

#print axioms tower_zero

end
end TwinFiltration
