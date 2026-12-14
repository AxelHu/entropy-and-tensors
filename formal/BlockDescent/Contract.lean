import BlockDescent.Exact
import BlockDescent.Sample

/-! The contracted pencil on a maximal rectangle expands, with no loss. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


variable {φ : Pencil H X Y C} {S : Submodule ℤ X} {T : Submodule ℤ Y}

def contract (z : ZeroOn φ S T) : Probe H (X ⧸ S) (T →ₗ[ℤ] C) where
  toFun h := S.liftQ ((inside (swap φ) T h).flip)
    (by
      intro x hx
      exact LinearMap.ext (fun t => z h x hx t.val t.property))
  map_add' := by
    intro a b
    ext x t
    change φ (a+b) x t.val = φ a x t.val + φ b x t.val
    simp
  map_smul' := by
    intro r a
    ext x t
    change φ (r • a) x t.val = r • φ a x t.val
    simp

lemma contract_mk (z : ZeroOn φ S T) (h : H) (x : X) (y : T) :
    contract z h (S.mkQ x) y = φ h x y.val := rfl

theorem expanding [Finite X] [Finite Y] [Finite C] [IsAddCyclic C]
    (opt : Best φ p q S T) : Hall (contract opt.zero) p q := by
  intro D
  let L := D.comap S.mkQ
  let M := reach (contract opt.zero) D
  have sl : S ≤ L := by
    intro x hx
    change S.mkQ x ∈ D
    rw [show S.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact D.zero_mem
  have z : ZeroOn φ L ((readout M).ker.map T.subtype) := by
    rintro h x hx _ ⟨y,hy,rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hy)
      ⟨_,reach_mem (contract opt.zero) h (show S.mkQ x ∈ D from hx)⟩
  have b := opt.max _ _ z
  rw [card_emb] at b
  have e := card_cut sl
  rw [show L.map S.mkQ = D from Submodule.map_comap_eq_of_surjective S.mkQ_surjective D] at e
  exact compare Nat.card_pos Nat.card_pos e (readout_bound M) b

lemma contracted_hits {n k : ℕ} {w : Fin k → Fin n → H}
    {z : ZeroOn φ S T} (h : Solves (contract z) w) : Hits φ S T w := by
  intro x hx i
  refine (Submodule.Quotient.mk_eq_zero S).mp
    ((solves_iff _ _).mp h (fun j => S.mkQ (x j)) ?_ i)
  intro j
  ext y
  simpa only [LinearMap.sum_apply,contract_mk,LinearMap.zero_apply] using hx j y.val y.property

end
end BlockDescent
