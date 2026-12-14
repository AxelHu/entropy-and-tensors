import LayerTree.Stairs
import LayerTree.All

/-! One cyclic observation, repeated against itself, on finite primary inputs. -/
namespace LayerTree
open LayerPacking Submodule Function TwinFiltration.Tensor LayerCriterion BiasCompression Filter
noncomputable section
universe w j v
variable {A : Type v} [AddCommGroup A] {p n k : ℕ} {H : Submodule ℤ A}

def Repeats (H D : Submodule ℤ A) (k : ℕ) : Prop :=
  ∀ {ι : Type j} [Fintype ι], Fintype.card ι ≤ k →
    Uniform.{w} (fun _ : ι => H) (fun _ => D)

def Common (H : Submodule ℤ A) (k : ℕ) : Prop :=
  ∃ D ≤ H, budget D ≤ (1+tri k)*budget H ∧ Repeats.{w,j} H D k

def Slim (H : Submodule ℤ A) : Prop :=
  ∀ p : ℕ, p.Prime → Narrow p H 1

lemma Slim.pull (h : Slim H) {B : Type*} [AddCommGroup B] (f : B →ₗ[ℤ] A) :
    Slim (H.comap f) :=
  fun p hp => Narrow.pull (h p hp) f

variable [Finite A]

lemma march (hp : p.Prime) (hX : Primary p A) (h : Slim H) :
    Common.{w,j} H k := by
  classical
  have q := Narrow.drop hp (h p hp)
  obtain ⟨a,h⟩ := slim_profile hp hX H q
  obtain ⟨K,ku,g,c⟩ := stairs hp H (a:=a) (fun d => (h d).2) k
  refine ⟨K,ku,?_,?_⟩
  · have t : 0 ≤ tri k := by
      simpa [tri] using tri_inc 0 k
    have b : cod p K ≤ (1+tri k)*cod p H := by
      unfold tri at *
      linarith [mul_le_mul_of_nonneg_left q (mul_nonneg t (cod_nonneg (p:=p) H))]
    rw [cod,cod,←mul_div_assoc] at b
    exact (div_le_div_iff_of_pos_right (lg_pos hp)).mp b
  intro ι _ l W _ T hz m y hm
  have r := one_route (S:=Finset.univ (α:=ι)) (U:=fun _ => H) (K:=fun _ => K)
    (a:=a) (fun _ d => (h d).1) (fun _ => g) (n:=0) (by simpa using l)
  have u := routed_layers hp (fun _ => hX) r hz (m:ℤ) y (fun i => by
    rw [natCast_zsmul];exact (qtest K).mpr (hm i))
  rwa [natCast_zsmul] at u

end
end LayerTree
