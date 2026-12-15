import FactorialThreshold.Frugal
import FactorialThreshold.Bookkeeping

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


variable [Finite K] {N y : ℕ}

lemma elements_of {E : Finset V} (h : ∀ x ∈ E, x ∈ A) :
    E.card ≤ Nat.card K ^ finrank K A :=
  coset_bound (fun x hx y hy => A.sub_mem (h x hx) (h y hy))

omit [Finite K] [FiniteDimensional K V] in
lemma support_split (v : Fin (N+1) → Alt K V 2) :
    supportKernel v = rad (v 0) ⊓ supportKernel (v ∘ Fin.succ) := by
  have hv : Matrix.vecCons (v 0) (v ∘ Fin.succ) = v := cons_tail v
  exact (congrArg supportKernel hv.symm).trans (support_cons ..)

set_option maxHeartbeats 900000 in
lemma read_rows (h : Increment F a y d) (hd : ∀ f ∈ F, arank f = d)
    (hy : 0 < y) {I : Finset (Fin N → Alt K V 2)} (hp : 0 < cod A)
    (hb : cod A ≤ 3*y) (hf : ∀ v ∈ I, ∀ i, v i ∈ F)
    (hk : ∀ v ∈ I, cod (A ⊓ supportKernel v) ≤ 3*y)
    (hu : ∀ v ∈ I, cod (A ⊓ supportKernel v) ≤ cod A + u) :
    I.card ≤ Nat.card K ^ ((2*a+128*y)*u + (17*y*d)*N) := by
  induction N generalizing A u with
  | zero =>
    have hh : I.card ≤ 1 := card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    exact hh.trans (Nat.one_le_pow _ _ Nat.card_pos)
  | succ N ih =>
    let height := fun v : Fin (N+1) → Alt K V 2 => cod (A ⊓ rad (v 0)) - cod A
    have h0 (v) (hv : v ∈ I) : height v ≤ d := by
      have h1 : cod (rad (v 0)) = d := hd _ (hf v hv 0)
      have := cod_lattice A (rad (v 0))
      unfold height
      omega
    rcases I.eq_empty_or_nonempty with he|hin
    · simp [he]
    obtain ⟨r,hr,hT,hbig⟩ := largest_layer I height hin h0
    let T := I.filter (fun v => height v = r)
    have ht : T ⊆ I := filter_subset ..
    have hh (v) (hv : v ∈ T) : cod (A ⊓ rad (v 0)) = cod A + r := by
      have := (mem_filter.mp hv).2
      have := cod_antitone (inf_le_left : A ⊓ rad (v 0) ≤ A)
      unfold height at *
      omega
    have hh' (v) (hv : v ∈ T) : cod A + r ≤ cod (A ⊓ supportKernel v) := by
      rw [←hh v hv]
      exact cod_antitone (inf_le_inf_left _ (iInf_le _ 0))
    obtain ⟨v,hv⟩ := hT
    have hr' : r ≤ u := Nat.le_of_add_le_add_left ((hh' v hv).trans (hu v (ht hv)))
    have huv : (T.image (fun v => v 0)).card ≤ Nat.card K ^ ((2*a+128*y)*r + 16*y*d) := by
      refine h A hp hb r _ ?_ ?_
      · intro f hmem
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hmem
        exact hf w (ht hw) 0
      intro f hmem
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hmem
      exact (hh w hw).le
    have hrest : T.card ≤ Nat.card K ^ ((2*a+128*y)*(u-r) + (17*y*d)*N) *
        Nat.card K ^ ((2*a+128*y)*r + 16*y*d) := by
      apply mult_code T huv
      intro U hU hsame
      rcases U.eq_empty_or_nonempty with h0|⟨x,hx⟩
      · simp [h0]
      let tail := fun x : Fin (N+1) → Alt K V 2 => x ∘ Fin.succ
      have htail : Set.InjOn tail ↑U := by
        intro v hv w hw he
        exact funext (fun i => Fin.cases (hsame v hv w hw) (fun j => congrFun he j) i)
      let B := A ⊓ rad (x 0)
      have hb₁ : cod B = cod A + r := hh x (hU hx)
      have hb₂ : cod B ≤ 3*y := hb₁.le.trans ((hh' x (hU hx)).trans (hk x (ht (hU hx))))
      have he (z) (hz : z ∈ U) : B ⊓ supportKernel (tail z) = A ⊓ supportKernel z := by
        rw [support_split z,←inf_assoc,←hsame x hx z hz]
      rw [←card_image_of_injOn htail]
      apply ih (A := B) (by omega) hb₂
      · intro w hw i
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
        exact hf z (ht (hU hz)) i.succ
      · intro w hw
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
        rw [he z hz]
        exact hk z (ht (hU hz))
      intro w hw
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
      rw [he z hz,hb₁]
      have := hu z (ht (hU hz))
      omega
    have htag : d+1 ≤ Nat.card K ^ d :=
      (show d+1 ≤ 2^d from Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (two_field K) _)
    apply (hbig.trans (Nat.mul_le_mul htag hrest)).trans
    rw [←pow_add,←pow_add]
    apply Nat.pow_le_pow_right Nat.card_pos
    nlinarith only [congrArg ((2*a+128*y)*·) (Nat.sub_add_cancel hr'),
      Nat.le_mul_of_pos_left d hy]


end FactorialThreshold
end
