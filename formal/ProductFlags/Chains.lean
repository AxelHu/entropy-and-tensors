import ProductFlags.Rigidity
import Mathlib.Algebra.Field.Subfield.Basic

/-! Exact dyadic equality determines nested group and division
subalgebra flags, up to their initial translations. -/

noncomputable section
open Finset Module
open scoped Pointwise

namespace ProductFlags.Chains

private theorem dyadic_cost {d : ℕ→ℕ} (h : Schedule d) (d0 : d 0=1)
    (unbound : ∀ m : ℕ,∃ k≥m, integrated d (2^k)=minimal (2^k)) (j : ℕ) :
    d (2^j-1)=2^j := by
  cases j with
  | zero => simpa using d0
  | succ r =>
    obtain ⟨k,hk,eq⟩ := unbound (r+1)
    have b0 : 0<2^r := by positivity
    have bb : 2^(r+1)=2^r*2 := pow_succ _ _
    have lo : 2^r≤2^(r+1)-1 := by omega
    have hi : 2^(r+1)-1<2^(r+1) := by omega
    have hk' : 2^(r+1)≤2^k := Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) hk
    have hm : 2^(r+1)-1∈Ico 1 (2^k) := mem_Ico.mpr ⟨by omega,hi.trans_le hk'⟩
    rw [Rigidity.dyadic_equality h k eq _ hm,block,Nat.log_eq_of_pow_le_of_lt_pow lo hi]

theorem normalized_group_chain {G : Type*} [Group G] [DecidableEq G]
    (A B : ℕ→Finset G) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n,(A n).card=n) (bb : ∀ n,(B n).card=n)
    (a1 : 1∈A 1) (b1 : 1∈B 1)
    (unbound : let d := fun n => (A (n+1)*B (n+1)).card
      ∀ m : ℕ,∃ k≥m, integrated d (2^k)=minimal (2^k)) :
    ∃ H : ℕ→Subgroup G, Monotone H ∧ ∀ j,
      ((A (2^j):Finset G):Set G)=(H j:Set G) ∧
      ((B (2^j):Finset G):Set G)=(H j:Set G) := by
  let d := fun n => (A (n+1)*B (n+1)).card
  have ae : A 1={1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr a1) (by simp [aa])).symm
  have be : B 1={1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr b1) (by simp [bb])).symm
  have d0 : d 0=1 := by simp [d,ae,be]
  have dd (j : ℕ) := dyadic_cost (group_schedule A B ha hb aa bb) d0 unbound j
  have subgroup (j : ℕ) : ∃ H : Subgroup G,
      (A (2^j):Set G)=(H:Set G) ∧ (B (2^j):Set G)=(H:Set G) := by
    have p : 1≤2^j := Nat.succ_le_of_lt (by positivity)
    have e := dd j
    change (A ((2^j-1)+1)*B ((2^j-1)+1)).card=2^j at e
    rw [Nat.sub_add_cancel p] at e
    exact Rigidity.normalized_product_subgroup _ _ (ha p a1) (hb p b1)
      ((aa _).trans (bb _).symm) (e.trans (aa _).symm)
  choose C eq using subgroup
  refine ⟨C,fun j k jk => ?_,eq⟩
  change (C j:Set G)⊆(C k:Set G)
  rw [←(eq j).1,←(eq k).1]
  exact ha (Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) jk)


private theorem group_translate_mul {G : Type*} [Group G] [DecidableEq G]
    (A B : Finset G) (x y : G) :
    A.image (x*·)*B.image (·*y)=(A*B).image (fun z => x*z*y) := by
  ext z
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨a*b,mem_mul.mpr ⟨a,ha,b,hb,rfl⟩,by simp [mul_assoc]⟩
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hu
    exact mem_mul.mpr ⟨x*a,mem_image_of_mem _ ha,b*y,mem_image_of_mem _ hb,by simp [mul_assoc]⟩

/-- The fixed translations are determined by choices in the two
first terms and do not depend on the cutoff. -/
theorem group_chain {G : Type*} [Group G] [DecidableEq G]
    (A B : ℕ→Finset G) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n,(A n).card=n) (bb : ∀ n,(B n).card=n)
    (unbound : let d := fun n => (A (n+1)*B (n+1)).card
      ∀ m : ℕ,∃ k≥m, integrated d (2^k)=minimal (2^k)) :
    ∃ (x y : G) (H : ℕ→Subgroup G), Monotone H ∧ ∀ j,
      (((A (2^j)).image (x*·):Finset G):Set G)=(H j:Set G) ∧
      (((B (2^j)).image (·*y):Finset G):Set G)=(H j:Set G) := by
  obtain ⟨a,ha1⟩ := card_pos.mp (by rw [aa]; decide : 0<(A 1).card)
  obtain ⟨b,hb1⟩ := card_pos.mp (by rw [bb]; decide : 0<(B 1).card)
  let X (n : ℕ) := (A n).image (a⁻¹*·)
  let Y (n : ℕ) := (B n).image (·*b⁻¹)
  have hx : Monotone X := fun _ _ h => image_subset_image (ha h)
  have hy : Monotone Y := fun _ _ h => image_subset_image (hb h)
  have xx (n : ℕ) : (X n).card=n := by
    unfold X
    rw [card_image_of_injective _ (fun _ _ => mul_left_cancel),aa]
  have yy (n : ℕ) : (Y n).card=n := by
    unfold Y
    rw [card_image_of_injective _ (fun _ _ => mul_right_cancel),bb]
  have x1 : 1∈X 1 := mem_image.mpr ⟨a,ha1,by simp⟩
  have y1 : 1∈Y 1 := mem_image.mpr ⟨b,hb1,by simp⟩
  have same : (fun n => (X (n+1)*Y (n+1)).card) =
      (fun n => (A (n+1)*B (n+1)).card) := by
    funext n
    unfold X Y
    rw [group_translate_mul,card_image_of_injective _ (fun _ _ h => mul_left_cancel (mul_right_cancel h))]
  have un' := unbound
  dsimp only at un'
  rw [←same] at un'
  obtain ⟨H,hm,h⟩ := normalized_group_chain X Y hx hy xx yy x1 y1 un'
  exact ⟨a⁻¹,b⁻¹,H,hm,fun j => (h j)⟩


section Linear

variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]

/-- Equality of finite-dimensional factors containing the unit
identifies them with a division subalgebra. -/
theorem normalized_product_subfield (A B : Submodule K D) [FiniteDimensional K A]
    [FiniteDimensional K B] (a1 : (1:D)∈A) (b1 : (1:D)∈B)
    (eq : finrank K A=finrank K B) (m : finrank K ↥(A*B)=finrank K A) :
    ∃ H : Subfield D, (A:Set D)=(H:Set D) ∧ (B:Set D)=(H:Set D) ∧
      ∀ k : K,algebraMap K D k∈H := by
  letI := product_finite A B
  have subA : A≤A*B := fun x hx => by simpa using Submodule.mul_mem_mul hx b1
  have subB : B≤A*B := fun x hx => by simpa using Submodule.mul_mem_mul a1 hx
  have ae : A=A*B := Submodule.eq_of_le_of_finrank_eq subA m.symm
  have be : B=A*B := Submodule.eq_of_le_of_finrank_eq subB (eq.symm.trans m.symm)
  have ab := ae.trans be.symm
  have prod (x y : D) (hx : x∈A) (hy : y∈A) : x*y∈A := by
    rw [ae]
    exact Submodule.mul_mem_mul hx (ab ▸ hy)
  have inv (x : D) (hx : x∈A) : x⁻¹∈A := by
    by_cases z : x=0
    · simp [z]
    let L := LinearMap.mulLeft K x
    have le : A.map L≤A := by rintro _ ⟨a,ha,rfl⟩; exact prod x a hx ha
    have inj : Function.Injective L := fun _ _ => mul_left_cancel₀ z
    have em : A.map L=A := Submodule.eq_of_le_of_finrank_eq le (image_rank L inj A)
    obtain ⟨a,ha,eq⟩ : (1:D)∈A.map L := em.symm ▸ a1
    have ax : a=x⁻¹ := mul_left_cancel₀ z (eq.trans (mul_inv_cancel₀ z).symm)
    exact ax ▸ ha
  let H : Subfield D :=
    { carrier := (A:Set D)
      zero_mem' := Submodule.zero_mem A
      one_mem' := a1
      add_mem' := fun x y => Submodule.add_mem A x y
      neg_mem' := fun x => Submodule.neg_mem A x
      mul_mem' := fun hx hy => prod _ _ hx hy
      inv_mem' := fun x hx => inv x hx }
  refine ⟨H,rfl,congrArg (fun C : Submodule K D => (C:Set D)) ab.symm,fun k => ?_⟩
  have h := A.smul_mem k a1
  change algebraMap K D k∈A
  simpa [Algebra.smul_def] using h


theorem normalized_linear_chain
    (A B : ℕ→Submodule K D) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n,finrank K (A n)=n) (bb : ∀ n,finrank K (B n)=n)
    (a1 : (1:D)∈A 1) (b1 : (1:D)∈B 1)
    (unbound : let d := fun n => finrank K ↥(A (n+1)*B (n+1))
      ∀ m : ℕ,∃ k≥m, integrated d (2^k)=minimal (2^k)) :
    ∃ H : ℕ→Subfield D, Monotone H ∧ ∀ j,
      (A (2^j):Set D)=(H j:Set D) ∧ (B (2^j):Set D)=(H j:Set D) ∧
      ∀ k : K,algebraMap K D k∈H j := by
  let d := fun n => finrank K ↥(A (n+1)*B (n+1))
  let P := (K ∙ (1:D))
  have one : (1:D)∈P := Submodule.mem_span_singleton_self _
  have rankP : finrank K P=1 := finrank_span_singleton one_ne_zero
  haveI : FiniteDimensional K (A 1) := Module.finite_of_finrank_pos (by rw [aa]; decide)
  haveI : FiniteDimensional K (B 1) := Module.finite_of_finrank_pos (by rw [bb]; decide)
  have ae : P=A 1 := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr a1)) (rankP.trans (aa 1).symm)
  have be : P=B 1 := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr b1)) (rankP.trans (bb 1).symm)
  have pp : P*P=P := by
    apply le_antisymm (Submodule.mul_le.mpr ?_) (fun x hx => by simpa using Submodule.mul_mem_mul hx one)
    intro x hx y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨a*b,by simp [Algebra.smul_def]⟩
  have d0 : d 0=1 := by
    change finrank K ↥(A 1*B 1)=1
    rw [←ae,←be,pp,rankP]
  have dd (j : ℕ) := dyadic_cost (linear_schedule A B ha hb aa bb) d0 unbound j
  have subgroup (j : ℕ) : ∃ H : Subfield D,
      (A (2^j):Set D)=(H:Set D) ∧ (B (2^j):Set D)=(H:Set D) ∧ ∀ k : K,algebraMap K D k∈H := by
    have p : 1≤2^j := Nat.succ_le_of_lt (by positivity)
    letI : FiniteDimensional K (A (2^j)) := Module.finite_of_finrank_pos (by rw [aa]; omega)
    letI : FiniteDimensional K (B (2^j)) := Module.finite_of_finrank_pos (by rw [bb]; omega)
    have e := dd j
    change finrank K ↥(A ((2^j-1)+1)*B ((2^j-1)+1))=2^j at e
    rw [Nat.sub_add_cancel p] at e
    exact normalized_product_subfield _ _ (ha p a1) (hb p b1)
      ((aa _).trans (bb _).symm) (e.trans (aa _).symm)
  choose C eq using subgroup
  refine ⟨C,fun j k jk => ?_,eq⟩
  change (C j:Set D)⊆(C k:Set D)
  rw [←(eq j).1,←(eq k).1]
  exact ha (Nat.pow_le_pow_right (by norm_num : 0<(2:ℕ)) jk)

private theorem linear_translate_mul (A B : Submodule K D) (x y : D) :
    A.map (LinearMap.mulLeft K x)*B.map (LinearMap.mulRight K y) =
      (A*B).map ((LinearMap.mulLeft K x).comp (LinearMap.mulRight K y)) := by
  let L := LinearMap.mulLeft K x
  let R := LinearMap.mulRight K y
  let F := L.comp R
  have eq (a b : D) : F (a*b)=L a*R b := by simp [F,L,R,mul_assoc]
  change A.map L*B.map R=(A*B).map F
  apply le_antisymm
  · apply Submodule.mul_le.mpr
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨a*b,Submodule.mul_mem_mul ha hb,eq a b⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.mul_le.mpr
    intro a ha b hb
    change F (a*b)∈A.map L*B.map R
    rw [eq]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem ha) (Submodule.mem_map_of_mem hb)

/-- The linear equality classification: fixed left and right changes
of scale identify the dyadic prefixes with a single nested chain of
division subalgebras. No commutativity of the division ring is used. -/
theorem linear_chain (A B : ℕ→Submodule K D) (ha : Monotone A) (hb : Monotone B)
    (aa : ∀ n,finrank K (A n)=n) (bb : ∀ n,finrank K (B n)=n)
    (unbound : let d := fun n => finrank K ↥(A (n+1)*B (n+1))
      ∀ m : ℕ,∃ k≥m, integrated d (2^k)=minimal (2^k)) :
    ∃ (x y : D) (H : ℕ→Subfield D), x≠0 ∧ y≠0 ∧ Monotone H ∧ ∀ j,
      ((A (2^j)).map (LinearMap.mulLeft K x):Set D)=(H j:Set D) ∧
      ((B (2^j)).map (LinearMap.mulRight K y):Set D)=(H j:Set D) ∧
      ∀ k : K,algebraMap K D k∈H j := by
  have has (U : Submodule K D) (rk : finrank K U=1) : ∃ a∈U,a≠0 := by
    by_contra! no
    have e : U=⊥ := le_bot_iff.mp fun a h => (Submodule.mem_bot K).mpr (no a h)
    rw [e,finrank_bot] at rk
    contradiction
  obtain ⟨a,ha1,an⟩ := has (A 1) (aa 1)
  obtain ⟨b,hb1,bn⟩ := has (B 1) (bb 1)
  let L := LinearMap.mulLeft K a⁻¹
  let R := LinearMap.mulRight K b⁻¹
  let X (n : ℕ) := (A n).map L
  let Y (n : ℕ) := (B n).map R
  have il : Function.Injective L := fun _ _ => mul_left_cancel₀ (inv_ne_zero an)
  have ir : Function.Injective R := fun _ _ => mul_right_cancel₀ (inv_ne_zero bn)
  have hx : Monotone X := fun _ _ h => Submodule.map_mono (ha h)
  have hy : Monotone Y := fun _ _ h => Submodule.map_mono (hb h)
  have xx (n : ℕ) : finrank K (X n)=n := (image_rank L il _).trans (aa n)
  have yy (n : ℕ) : finrank K (Y n)=n := (image_rank R ir _).trans (bb n)
  have x1 : (1:D)∈X 1 := ⟨a,ha1,by simp [L,an]⟩
  have y1 : (1:D)∈Y 1 := ⟨b,hb1,by simp [R,bn]⟩
  have same : (fun n => finrank K ↥(X (n+1)*Y (n+1))) =
      (fun n => finrank K ↥(A (n+1)*B (n+1))) := by
    funext n
    unfold X Y L R
    rw [linear_translate_mul]
    exact image_rank (L.comp R) (show Function.Injective (L.comp R) from il.comp ir) _
  have un' := unbound
  dsimp only at un'
  rw [←same] at un'
  obtain ⟨C,hm,h⟩ := normalized_linear_chain X Y hx hy xx yy x1 y1 un'
  exact ⟨a⁻¹,b⁻¹,C,inv_ne_zero an,inv_ne_zero bn,hm,h⟩


end Linear
end ProductFlags.Chains
