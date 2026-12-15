import FactorialThreshold.Thicken

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable {N : ℕ}

def supportKernel (v : Fin N → Alt K V 2) := ⨅ i, rad (v i)
def total (v : Fin N → Alt K V 2) := ∑ i, v i

def Frugal (F : Finset (Alt K V 2)) (b d : ℕ) (v : Fin N → Alt K V 2) :=
  (∀ i, v i ∈ F) ∧ supportKernel v ≤ rad (total v) ∧
  cod (supportKernel v) ≤ N*d ∧ N*d ≤ arank (total v) + 2*N*b

omit [FiniteDimensional K V] in
lemma total_cons (v : Fin N → Alt K V 2) (f : Alt K V 2) :
    total (Matrix.vecCons f v) = f + total v := by
  simp [total,Fin.sum_univ_succ]

omit [FiniteDimensional K V] in
lemma support_cons (v : Fin N → Alt K V 2) (f : Alt K V 2) :
    supportKernel (Matrix.vecCons f v) = rad f ⊓ supportKernel v := by
  apply le_antisymm
  · exact le_inf (iInf_le_of_le (0 : Fin (N+1)) le_rfl)
      (le_iInf fun i => iInf_le_of_le (Fin.succ i) le_rfl)
  exact le_iInf fun i => Fin.cases inf_le_left
    (fun j => inf_le_right.trans (iInf_le _ j)) i

lemma frugal_cons {v : Fin N → Alt K V 2} (hv : Frugal F b d v)
    (hf : f ∈ F) (hd : arank f = d) (hb : cod (rad f ⊔ supportKernel v) ≤ b) :
    Frugal F b d (Matrix.vecCons f v) := by
  obtain ⟨hi,hr,hc,ht⟩ := hv
  unfold Frugal
  rw [total_cons,support_cons]
  have ht' := (cod_antitone (sup_le_sup_left hr (rad f))).trans hb
  have hm := cod_lattice (rad f) (supportKernel v)
  have hh := rank_sum f (total v)
  change cod (rad f) = d at hd
  refine ⟨fun i => Fin.cases hf hi i,(inf_le_inf_left _ hr).trans (rad_add ..),?_,?_⟩
  · rw [Nat.succ_mul]
    omega
  rw [Nat.succ_eq_add_one,mul_add,mul_one,add_mul,add_mul]
  unfold arank at *
  omega

lemma make_frugal (hd : ∀ f ∈ F, arank f = d)
    (ha : ∀ A : Submodule K V, cod A ≤ N*d →
      F.card ≤ 2*(F.filter (fun f => cod (rad f ⊔ A) ≤ b)).card) :
    ∃ I : Finset (Fin N → Alt K V 2),
      F.card^N ≤ 2^N*I.card ∧ ∀ v ∈ I, Frugal F b d v := by
  induction N with
  | zero =>
    let v := (fun _ : Fin 0 => (0 : Alt K V 2))
    have hu : supportKernel v = ⊤ := by simp [supportKernel]
    have hx : cod (⊤ : Submodule K V) = 0 := by simpa using cod_add (⊤ : Submodule K V)
    refine ⟨{v},by simp,?_⟩
    intro t ht
    rw [mem_singleton.mp ht]
    have hr : rad (total v) = ⊤ := by
      ext x
      change (total v).curryLeft x = 0 ↔ _
      simp [total]
    unfold Frugal
    rw [hu,hr,hx]
    exact ⟨fun i => Fin.elim0 i,le_rfl,by omega,by omega⟩
  | succ N ih =>
    obtain ⟨I,hI,hb⟩ := ih (fun A h => ha A (h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))
    let G := fun v : Fin N → Alt K V 2 => F.filter (fun f => cod (rad f ⊔ supportKernel v) ≤ b)
    let p : (Σ _ : Fin N → Alt K V 2, Alt K V 2) → (Fin (N+1) → Alt K V 2) :=
      fun u => Matrix.vecCons u.2 u.1
    have hp : Injective p := by
      rintro ⟨v,f⟩ ⟨w,g⟩ h
      have h1 : f = g := congrFun h 0
      have h2 : v = w := funext fun i => congrFun h i.succ
      rw [h1,h2]
    refine ⟨(I.sigma G).image p,?_,?_⟩
    · have h1 : I.card*F.card ≤ 2*(I.sigma G).card := by
        rw [card_sigma,mul_sum,show I.card*F.card = ∑ _v ∈ I, F.card by simp]
        exact sum_le_sum fun v hv => ha _ ((hb v hv).2.2.1.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      rw [card_image_of_injective _ hp,pow_succ,pow_succ]
      nlinarith only [Nat.mul_le_mul_right F.card hI,Nat.mul_le_mul_left (2^N) h1]
    intro v hv
    obtain ⟨⟨w,f⟩,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨hw,hf⟩ := mem_sigma.mp hy
    have hf' := mem_filter.mp hf
    exact frugal_cons (hb w hw) hf'.1 (hd f hf'.1) hf'.2


end FactorialThreshold
end
