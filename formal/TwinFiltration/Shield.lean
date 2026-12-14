import TwinFiltration.Forward

/-! A forward sweep arranges enough depth to annihilate any pair
of short inputs even after the *next* step. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

def shelter (p m : ℕ) (U : Submodule ℤ X) :=
  depth p (3*m) (U.map (scale p (2*m)))

lemma safe (U : Submodule ℤ X) (m : ℕ) :
    depth p m U ≤ shelter p m U := by
  intro x hx
  refine ⟨p^m • x,hx,?_⟩
  change p^(2*m) • (p^m • x) = p^(3*m) • x
  rw [←mul_smul,←pow_add,show 2*m+m=3*m by omega]

lemma shield [Finite X] (hp : p.Prime) {U H : Submodule ℤ X} (hu : U ≤ H)
    (m r j N : ℕ) :
    ∃ K ≤ U, ((j:ℝ)+1) * (cod p K - cod p U) ≤
      ((N+(3*m+r):ℕ) * (r:ℝ) + ((j:ℝ)+1)*(3*m+r:ℕ)) *
        dropP p (depth p m U) ∧
      ∀ t ≤ N, 3*m+r ≤ t → ∀ x ∈ H, p^t • x ∈ K →
        ∃ y ∈ H, p^t • (p^j • x) = p^t • y ∧
          p^(t-r) • y ∈ U.map (scale p (2*m)) := by
  let A := depth p m U
  let J := shelter p m U
  let R := depth p r J
  let k := 3*m+r
  have ua : U ≤ A := fun _ hx => U.nsmul_mem hx _
  have aj : A ≤ J := safe U m
  have jr : J ≤ R := fun _ hx => J.nsmul_mem hx _
  have eq : R = depth p k (U.map (scale p (2*m))) := (depth_add _ _ _).symm
  have hr : R ≤ depth p k U := by
    rw [eq]
    apply depth_mono
    rintro _ ⟨x,hx,rfl⟩
    exact U.nsmul_mem hx _
  have ht : depth p k ⊥ ≤ R := by rw [eq];exact depth_mono bot_le _
  obtain ⟨D,du,d,cD⟩ := launch hp ua (aj.trans jr) hr ht
  obtain ⟨E,eu,cE,e⟩ := forward_sweep hp (ua.trans aj) hu jr hr N j
  refine ⟨D ⊓ E,inf_le_left.trans du,?_,?_⟩
  · have a : cod p J - cod p R ≤ r * dropP p A :=
      (scales J r).2.trans (mul_le_mul_of_nonneg_left (drop_anti aj) (Nat.cast_nonneg _))
    have b := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (N+k))
    have c := mul_le_mul_of_nonneg_left cD (show 0 ≤ (j:ℝ)+1 by positivity)
    have g := mul_le_mul_of_nonneg_left (cod_mod (p:=p) du eu)
      (show 0 ≤ (j:ℝ)+1 by positivity)
    change _ ≤ ((N+k:ℕ) * (r:ℝ) + ((j:ℝ)+1)*k) * dropP p A
    linarith
  intro t hn hk x hx xt
  have xr : p^(t-k) • x ∈ R := d (show p^k • (p^(t-k) • x) ∈ D by
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le (show k ≤ t from hk)];exact xt.1)
  obtain ⟨y,hy,h,g⟩ := e t hn hk x hx xt.2 xr
  refine ⟨y,hy,h,?_⟩
  have ge := mem_depth.mp g
  rwa [←mul_smul,←pow_add,show 3*m+(t-k)=t-r by unfold k;omega] at ge

end
end TwinFiltration
