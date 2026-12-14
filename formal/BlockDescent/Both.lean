import BlockDescent.Label
import BlockDescent.Table
import BlockDescent.Sample

/-! A linear sketch on the kernel enforces the prescribed side of every rectangle. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {n k l : ℕ}
    {a d : ℤ} {x : Fin n → X}

lemma forced {φ : Pencil H (grid U d) (grid V d) C}
    {S : Submodule ℤ (grid U d)} {T : Submodule ℤ (grid V d)}
    {w : Fin k → Fin n → H} (f : H → family U V C)
    (hf : ∀ h r s, φ h r s = d • (f h).val (rep r) (rep s))
    (hc : ∀ z : C, d • z = a • z)
    (hit : Hits φ S T w)
    (hx : a • x ∈ label (fun j i => f (w j i)))
    (r : Fin n → grid U d) (hr : ∀ i, U.mkQ (x i) = (r i).val) : ∀ i, r i ∈ S := by
  apply hit
  intro j y _
  refine (Finset.sum_congr rfl (fun i _ =>
    show φ (w j i) (r i) y = (f (w j i)).val ((a • x) i) (rep y) from ?_)).trans
      ((row_apply _ _ _).symm.trans (hx.2 j (rep y)))
  rw [hf,←rep_change (f (w j i)) (r i) y (hr i) (rep_eq y),hc,Pi.smul_apply,
    map_smul,LinearMap.smul_apply]

variable {ι : Type*} {b : ι → ℤ}
    {S : ∀ i, Submodule ℤ (grid U (b i))}
    {T : ∀ i, Submodule ℤ (grid V (b i))}
    {w : Fin k → Fin n → (table U V C b).range}
    {z : Fin l → Fin n → (table U V C b).range}

lemma forceLeft (i : ι) (hc : ∀ z : C, b i • z = a • z)
    (hit : Hits (test U V C b i) (S i) (T i) w)
    (hx : a • x ∈ label (fun j t => realize (w j t)))
    (r : Fin n → grid U (b i)) (hr : ∀ j, U.mkQ (x j) = (r j).val) : ∀ j, r j ∈ S i :=
  forced (U:=U) (V:=V) (φ:=test U V C b i) (w:=w) (x:=x)
    (fun h => realize h) (fun h => realizes h i) hc hit hx r hr

lemma forceRight (i : ι) (hc : ∀ z : C, b i • z = a • z)
    (hit : Hits (swap (test U V C b i)) (T i) (S i) z)
    {y : Fin n → Y} (hy : a • y ∈ label (fun j t => reverse (realize (z j t))))
    (s : Fin n → grid V (b i)) (hs : ∀ j, V.mkQ (y j) = (s j).val) : ∀ j, s j ∈ T i :=
  forced (U:=V) (V:=U) (φ:=swap (test U V C b i)) (w:=z) (x:=y)
    (fun h => reverse (realize h)) (fun h t r => realizes h i r t) hc hit hy s hs

lemma liftZero (i : ι) (zero : ZeroOn (test U V C b i) (S i) (T i))
    (f : family U V C) (r : grid U (b i)) (s : grid V (b i))
    (hr : r ∈ S i) (hs : s ∈ T i) : b i • f.val (rep r) (rep s) = 0 :=
  zero ⟨table U V C b f,f,rfl⟩ r hr s hs

theorem both (all : Complete U V C b)
    (zero : ∀ i, ZeroOn (test U V C b i) (S i) (T i))
    (hit : ∀ i, Hits (test U V C b i) (S i) (T i) w)
    (hit' : ∀ i, Hits (swap (test U V C b i)) (T i) (S i) z)
    (hx : a • x ∈ label (fun j i => realize (w j i)))
    {y : Fin n → Y} (hy : a • y ∈ label (fun j i => reverse (realize (z j i))))
    (f : family U V C) (u v : Fin n) : a • f.val (x u) (y v) = 0 := by
  obtain ⟨i,h₁,h₂,h₃⟩ := all a
  have pa (j : Fin n) : b i • x j ∈ U := by
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (b i • x j) = 0
    rw [map_smul,h₁,←map_smul]
    exact (Submodule.Quotient.mk_eq_zero U).mpr (hx.1 j)
  have pb (j : Fin n) : b i • y j ∈ V := by
    apply (Submodule.Quotient.mk_eq_zero V).mp
    change V.mkQ (b i • y j) = 0
    rw [map_smul,h₂,←map_smul]
    exact (Submodule.Quotient.mk_eq_zero V).mpr (hy.1 j)
  let r j := atLayer U (b i) (x j) (pa j)
  let s j := atLayer V (b i) (y j) (pb j)
  have ha := forceLeft (S:=S) (T:=T) (w:=w) (x:=x) i h₃ (hit i) hx r (fun j => rfl)
  have hb := forceRight (S:=S) (T:=T) (z:=z) (y:=y) i h₃ (hit' i) hy s (fun j => rfl)
  rw [←h₃,rep_change f (r u) (s v) (u:=x u) (v:=y v) rfl rfl]
  exact liftZero (S:=S) (T:=T) i (zero i) f (r u) (s v) (ha u) (hb v)

end
end BlockDescent
