import MixedSubstitution.CubicGrid

/-! One-slot decomposition into an order-bounded part and a part for
the mixed substitution. -/
namespace MixedSubstitution
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


open SlidingPencil
variable [Finite X]

lemma slot_tight (hp : p.Prime) (hX : Primary p X) (U : Submodule ℤ X) {v m : ℕ}
    (hv : 1 ≤ v) (hm : v^3 = m) :
    ∃ I : Submodule ℤ X, cod p I ≤ 2048 * (v:ℝ) * cod p U ∧
      ∀ t : ℕ, 4*m ≤ t → t < 32*m → ∀ x : X, p^t • x ∈ I →
      (∃ a ∈ depth p m U, ∃ b : X, p^t • (x - a) = p^(t+v) • b) ∧
      (∃ xs xg : X, p^t • x = p^t • (xs+xg) ∧ p^(t+v) • xs = 0 ∧
        (∃ a ∈ depth p m U, ∃ b : X, xs = a + p^v • b) ∧
        (∃ a ∈ depth p m U, ∃ y z : X, p^(t-5*v^2) • y = 0 ∧
          p^(v^2) • xg = a + y + p^(4*v^2) • z)) := by
  let A := depth p m U
  let H := plusPower p v A
  let K := plusPower p (4*v^2) A
  obtain ⟨J,cJ,eJ⟩ := plusPower_grid hp hX U m v
  obtain ⟨D,cD,eD⟩ := cubic_grid hp U hv hm
  refine ⟨J ⊓ D,by linarith [cod_inf (p:=p) J D],?_⟩
  intro t _ ht x hx
  obtain ⟨x',hx',e⟩ := eJ t ht x hx.1
  constructor
  · obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx'
    refine ⟨a,ha,b,?_⟩
    change p^t • x = p^t • (a+p^v • b) at e
    rw [smul_sub,e,smul_add,add_sub_cancel_left,pow_add,mul_smul]
  have h : x' ∈ H ⊓ depth p t D := ⟨hx',show p^t • x' ∈ D from e ▸ hx.2⟩
  obtain ⟨x₁,h₁,x₂,h₂,rfl⟩ := Submodule.mem_sup.mp (eD t ht h)
  obtain ⟨k,hk,xs,hs,rfl⟩ := Submodule.mem_sup.mp h₁
  have hg : p^(v^2) • (k+x₂) ∈ profile p H K (t-5*v^2) := by
    rw [smul_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (K.nsmul_mem hk _)) h₂
  refine ⟨xs,k+x₂,by rw [e,add_comm k xs,add_assoc],hs.2,?_,?_⟩
  · obtain ⟨a,ha,_,⟨b,hb⟩,ee⟩ := Submodule.mem_sup.mp hs.1
    exact ⟨a,ha,b,by rw [←ee,←hb];rfl⟩
  obtain ⟨k',hk',y,hy,e₁⟩ := Submodule.mem_sup.mp hg
  obtain ⟨a,ha,_,⟨z,hz⟩,e₂⟩ := Submodule.mem_sup.mp hk'
  refine ⟨a,ha,y,z,hy.2,?_⟩
  rw [←e₁,←e₂,←hz]
  change a + p^(4*v^2) • z + y = _
  abel

end
end MixedSubstitution
