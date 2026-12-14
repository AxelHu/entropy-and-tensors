import GroupCompression.Size

/-! Shift by an element inducing a central automorphism of the acting image. -/
noncomputable section
namespace GroupCompression
open Subgroup QuotientGroup
open scoped commutatorElement
variable {G : Type*} [Group G]

def fix (B K : Subgroup G) [K.Normal] (x : G) : Subgroup G :=
  B ⊓ (centralizer {mk' K x}).comap (mk' K)

lemma mem_fix {B K : Subgroup G} [K.Normal] {x y : G} :
    y ∈ fix B K x ↔ y ∈ B ∧ ⁅x,y⁆ ∈ K := by
  rw [fix, mem_inf, mem_comap, mem_centralizer_singleton_iff, eq_comm,
    ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact and_congr_right fun _ => QuotientGroup.eq_one_iff _

lemma fix_le (B K : Subgroup G) [K.Normal] (x : G) : fix B K x ≤ B := inf_le_left

def shift (B K : Subgroup G) (x : G) : Prop :=
  ∀ g : G, ∀ b ∈ B, ⁅⁅x,g⁆,b⁆ ∈ K

lemma pivot [Group.IsNilpotent G] (B K : Subgroup G) [K.Normal]
    (bad : ¬ ⁅(⊤ : Subgroup G),B⁆ ≤ K) : ∃ x : G, shift B K x ∧ fix B K x < B := by
  classical
  have key : ∃ n : ℕ, ¬ ⁅upperCentralSeries G n, B⁆ ≤ K := by
    obtain ⟨n,e⟩ := Group.IsNilpotent.nilpotent G
    exact ⟨n, e.symm ▸ bad⟩
  let n := Nat.find key
  have hi : ¬ ⁅upperCentralSeries G n,B⁆ ≤ K := Nat.find_spec key
  have hn : 0 < n := Nat.pos_of_ne_zero fun he => by simp [he] at hi
  have lo : ⁅upperCentralSeries G (n-1),B⁆ ≤ K :=
    not_not.mp (Nat.find_min key (by omega : n-1 < n))
  rw [← Nat.sub_add_cancel hn, commutator_le] at hi
  push Not at hi
  obtain ⟨x,hx,b,hb,he⟩ := hi
  refine ⟨x,?_,fix_le _ _ _,fun h => he (mem_fix.mp (h hb)).2⟩
  intro g c hc
  exact commutator_le.mp lo _ (mem_upperCentralSeries_succ_iff.mp hx g) _ hc

variable {B K : Subgroup G} [K.Normal] {x : G}

lemma shift_central (s : shift B K x) (b : G) (hb : b ∈ B) (a : G) :
    Commute (⁅mk' K x,mk' K a⁆) (mk' K b) := by
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (s _ b hb)

def stepHom (s : shift B K x) : B →* G ⧸ K :=
  MonoidHom.mk' (fun b => ⁅mk' K x,mk' K b.val⁆) (by
    intro b c
    dsimp only
    rw [coe_mul,map_mul]
    have h := (shift_central s b b.property c).symm.eq
    rw [show ⁅mk' K x,mk' K b.val * mk' K c.val⁆ =
        ⁅mk' K x,mk' K b.val⁆ * (mk' K b.val * ⁅mk' K x,mk' K c.val⁆ * (mk' K b.val)⁻¹)
        by simp only [commutatorElement_def]; group]
    rw [h,mul_inv_cancel_right])

lemma stepHom_eq (s : shift B K x) (b : B) :
    stepHom s b = mk' K ⁅x,b.val⁆ := (map_commutatorElement _ _ _).symm

lemma stepKer (s : shift B K x) :
    (stepHom s).ker = (fix B K x).subgroupOf B := by
  ext b
  rw [MonoidHom.mem_ker,stepHom_eq,mem_subgroupOf,mem_fix,and_iff_right b.property]
  exact QuotientGroup.eq_one_iff _

lemma step_conj [B.Normal] (s : shift B K x) (g : G) (b : G) (hb : b ∈ B) :
    mk' K ⁅x,g*b*g⁻¹⁆ = mk' K (g * ⁅x,b⁆ * g⁻¹) := by
  have hb' : g*b*g⁻¹ ∈ B := Normal.conj_mem (inferInstance : B.Normal) b hb g
  rw [conjugate_commutatorElement]
  rw [show g*x*g⁻¹ = (⁅x,g⁆)⁻¹ * x by simp only [commutatorElement_def]; group]
  simp only [map_commutatorElement,map_mul,map_inv]
  have d : Commute (⁅mk' K x,mk' K g⁆) (mk' K x * (mk' K g * mk' K b * (mk' K g)⁻¹) * (mk' K x)⁻¹) := by
    simpa only [map_mul,map_inv] using shift_central s _
      (Normal.conj_mem (inferInstance : B.Normal) _ hb' x) g
  rw [commutatorElement_def,commutatorElement_def ((⁅_,_⁆)⁻¹ * _)]
  simp only [mul_inv_rev,inv_inv]
  rw [show (⁅mk' K x,mk' K g⁆)⁻¹ * mk' K x * (mk' K g * mk' K b * (mk' K g)⁻¹) *
      ((mk' K x)⁻¹ * ⁅mk' K x,mk' K g⁆) =
      (⁅mk' K x,mk' K g⁆)⁻¹ * (mk' K x * (mk' K g * mk' K b * (mk' K g)⁻¹) * (mk' K x)⁻¹) *
        ⁅mk' K x,mk' K g⁆ by group, mul_assoc (⁅mk' K x,mk' K g⁆)⁻¹ _ ⁅mk' K x,mk' K g⁆,← d.eq, inv_mul_cancel_left]

end GroupCompression
