import NilpotentSystems.Haar

/-! A common cyclic grid parametrizes the uniform law on every subgroup of a finite nilpotent group. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {G I : Type} [Group G] [Finite G] {c : ℕ}

def reps {M : ℕ} (x : Grid M I) : Input I := fun i => (x i).val

lemma grid_haar (hc : lowerCentralSeries G c = ⊥) (H : Subgroup G) :
    ∃ (J : Type) (_ : Fintype J) (f : Input J → G),
      Expr (fun _ => 1) 0 f ∧ ∀ (M : ℕ) [NeZero M], Nat.card G ∣ M →
        Haar H (fun z : Grid M J => f (reps z)) := by
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    by_cases hn : H = ⊥
    · refine ⟨Unit,inferInstance,1,Expr.one _,fun M _ _ => ⟨fun _ => one_mem _,?_⟩⟩
      intro y hy r
      have h := mem_bot.mp (hn ▸ hy)
      simp [h]
    obtain ⟨d,hd,_,hh,hn⟩ := layer_start hc hn
    obtain ⟨p,hp,φ,hr,_,a,ha,he⟩ := prime_step hd hh hn
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨J,t,f,hf,hg⟩ := ih _ (hr.strict ha he)
    let F (z : Input (Option J)) := a^(z none) * f (z ∘ some)
    have hF : Expr (fun _ => 1) 0 F :=
      (Expr.power (show a ∈ layer G 1 from mem_top _) (Token.coord (fun _ => 1) none)).mul
        (hf.rename some (fun _ => rfl))
    refine ⟨Option J,inferInstance,F,hF,?_⟩
    intro M _ hM
    have hm : a^M = 1 := by
      obtain ⟨u,rfl⟩ := hM
      rw [pow_mul,pow_card_eq_one',one_pow]
    let e : Grid M (Option J) ≃ ZMod M × Grid M J := Equiv.piOptionEquivProd
    convert (hr.lift_haar ha he hm (hg M hM)).pull e using 1

theorem grid_uniform (G : Type) [Group G] [Fintype G] {c : ℕ}
    (hc : lowerCentralSeries G c = ⊥) :
    ∃ (J : Type) (_ : Fintype J) (f : Input J → G),
      Expr (fun _ => 1) 0 f ∧ ∀ (M : ℕ) [NeZero M], Nat.card G ∣ M →
        ∀ r : G → ℝ, (𝔼 z : Grid M J, r (f (reps z))) = 𝔼 g, r g := by
  obtain ⟨J,t,f,hf,hg⟩ := grid_haar hc ⊤
  exact ⟨J,t,f,hf,fun M _ hM => (hg M hM).uniform⟩

#print axioms grid_uniform

end NilpotentSystems
