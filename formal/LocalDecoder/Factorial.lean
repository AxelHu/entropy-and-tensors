import LocalDecoder.Fragments
import TwinFiltration.Extension

/-! A common sequence of moduli for all objects. A fixed modulus
need not see all initial quotients at once; each finite tuple is
eventually represented, with repetition allowed. -/
namespace LocalDecoder.Policy
open LayerPacking Submodule Function
open TwinFiltration TwinFiltration.Tensor
open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression
noncomputable section
universe w j v z
variable {S : Type z} {X : S → Type v} [∀ i, AddCommGroup (X i)]
  {p u n : ℕ} {U : ∀ i, Submodule ℤ (X i)}
  {q : S → ℕ} {c : S → ℝ}
open Filter
open scoped Nat

def F := Ultrafilter.of (atTop : Filter ℕ)

lemma cofinal (h : 0 < n) : ∀ᶠ r : ℕ in (F : Filter ℕ), n ∣ r ! :=
  ((eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)).mono fun _ hr =>
    Nat.dvd_factorial h hr

variable {A : Type*} [AddCommGroup A]

def fixedPart (D : ℕ → Submodule ℤ A) : Submodule ℤ A where
  carrier := {x | ∀ᶠ r in (F : Filter ℕ), x ∈ D r}
  zero_mem' := Eventually.of_forall fun _ => zero_mem _
  add_mem' h₁ h₂ := by
    change ∀ᶠ r in (F : Filter ℕ), _ at h₁ h₂ ⊢
    filter_upwards [h₁,h₂] with r a b using (D r).add_mem a b
  smul_mem' z x hx := by
    change ∀ᶠ r in (F : Filter ℕ), _ at hx ⊢
    filter_upwards [hx] with r h using (D r).smul_mem z h

lemma fixed_size (D : ℕ → Submodule ℤ A) {b : ℝ} (h : ∀ r, Sized (D r) b) :
    Sized (fixedPart D) b := by
  intro n hn f hf
  have u : ∀ᶠ r in (F : Filter ℕ), ∀ i j, f i - f j ∈ D r → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall (fun _ _ => e)
    have q : ¬ ∀ᶠ r in (F : Filter ℕ), f i - f j ∈ D r := fun a => e (hf _ _ a)
    exact (Ultrafilter.eventually_not.mpr q).mono fun _ g b => (g b).elim
  obtain ⟨r,e⟩ := u.exists
  exact h r hn f e

theorem portfolio (hu : 0 < u)
    (h : ∀ i, Sized (U i) (c i)) (hc : ∀ i, c i ≤ (2:ℝ)^(q i)*Real.log 2) :
    Limited.{w,j} U u q c := by
  let d := fun i => Nat.card (X i ⧸ U i)
  haveI : ∀ i, Finite (X i ⧸ U i) := fun i => Sized.finite (h i)
  have h₀ (i) (x : X i) : d i • x ∈ U i := (qtest _).mp card_nsmul_eq_zero'
  let f := fun (r : ℕ) i => (multiples (r !) (X i)).mkQ
  let V := fun (r : ℕ) i => (U i).map (f r i)
  have v (r : ℕ) (i) : Sized (V r i) (c i) := Sized.transfer (h i)
    (multiples (r !) (X i)).mkQ_surjective (le_comap_map _ _)
  choose D du dc de using fun r => limited.{w,j} hu (v r) hc (Nat.factorial_pos r)
    (fun i => kills_reduced (X i) (r !))
  let C := fun (r : ℕ) i => (D r i).comap (f r i)
  have e (i) : ∀ᶠ r in (F : Filter ℕ), (V r i).comap (f r i) = U i := by
    refine (cofinal (show 0 < d i from Nat.card_pos)).mono ?_
    rintro r ⟨a,hra⟩
    apply multiple_test
    intro x
    rw [hra,mul_comm,mul_smul]
    exact (U i).nsmul_mem (h₀ i x) _
  refine ⟨fun i => fixedPart (fun r => C r i),?_,
    fun i => fixed_size _ (fun r => Sized.comap (dc r i) (f r i)),?_⟩
  · intro i x hx
    change ∀ᶠ r in (F : Filter ℕ), x ∈ C r i at hx
    obtain ⟨r,hx,hr⟩ := (hx.and (e i)).exists
    exact hr ▸ (show x ∈ (V r i).comap (f r i) from du r i hx)
  intro ι _ g hk W _ T hz a x hx
  have ed : ∀ᶠ r in (F : Filter ℕ), ∀ i, (V r (g i)).comap (f r (g i)) = U (g i) :=
    eventually_all.mpr fun i => e (g i)
  have xd : ∀ᶠ r in (F : Filter ℕ), ∀ i, a • x i ∈ C r (g i) := eventually_all.mpr hx
  let M := ∏ i, d (g i)
  have hM : 0 < M := Finset.prod_pos fun i _ => Nat.card_pos
  obtain ⟨r,er,xr,b,hb⟩ := (ed.and (xd.and (cofinal hM))).exists
  have kill (y) : (r !) • T y = 0 := by
    rw [hb,mul_comm,mul_smul,kills_all (fun i => d (g i)) (fun i => h₀ (g i)) hz,smul_zero]
  obtain ⟨P,eq⟩ := reduces kill
  have s : Vanishes P (fun i => V r (g i)) := by
    intro y hy
    choose z he using fun i => (multiples (r !) (X (g i))).mkQ_surjective (y i)
    rw [←show (fun i => f r (g i) (z i)) = y from funext he,eq]
    apply hz
    intro i
    change z i ∈ U (g i)
    rw [←er i,Submodule.mem_comap]
    simpa only [f,he] using hy i
  rw [←eq]
  refine de r g hk P s a _ (fun i => ?_)
  rw [←map_nsmul]
  exact xr i

end
end LocalDecoder.Policy
