import DigitTPP.Product
import DigitTPP.Decode
import DigitTPP.Sets
import Mathlib.SetTheory.Cardinal.Finite

/-! An indexed family of three sets in a split metacyclic group. -/
noncomputable section
namespace DigitTPP
variable {r q : ℕ}

abbrev Off (r : ℕ) := {t : Cyc r // t ≠ 1}
abbrev Data (r q : ℕ) := Fin q × (Off r → Fin (q-2))
abbrev Label (r q : ℕ) := Cyc r × Data r q

def word (x : Data r q) (t : Cyc r) : ℤ :=
  if h : t = 1 then x.1.val else (x.2 ⟨t,h⟩).val+1

lemma legal (x : Data r q) : Legal q (word x) := by
  have e : word x 1 = x.1.val := dif_pos rfl
  refine ⟨by rw [e];omega,by rw [e];omega,?_⟩
  intro t h
  have a := (x.2 ⟨t,h⟩).isLt
  rw [word,dif_neg h]
  omega

lemma word_inj : Function.Injective (word (r:=r) (q:=q)) := by
  intro x x' h
  refine Prod.ext (Fin.ext ?_) (funext fun ⟨t,e⟩ => Fin.ext ?_)
  · have a := congrFun h 1
    simpa [word] using a
  · have a := congrFun h t
    simpa [word,e] using a

variable [NeZero r]
def put (hq : 1 < q^3) (f : ℤ → Word r → Word r) (u : Label r q) : Wheel r hq :=
  element hq (f q (word u.2)) u.1

theorem packing (hr : 1 < r) (hn : 3 ≤ q) (hq : 1 < q^3) :
    UniqueTriple (put (r:=r) hq X) (put hq Y) (put hq Z) := by
  rintro ⟨i,x⟩ ⟨i',x'⟩ ⟨j,y⟩ ⟨j',y'⟩ ⟨k,z⟩ ⟨k',z'⟩ h
  simp only [put] at h
  obtain ⟨u,v⟩ := coordinates _ _ _ _ _ _ _ _ _ _ _ _ _ h
  let a := i*i'⁻¹
  let b := a*(j*j'⁻¹)
  change b*(k*k'⁻¹)=1 at u
  have legalWords : Good q (word x) (word x') (word y) (word y') (word z) (word z') :=
    ⟨by omega, legal _, legal _, legal _, legal _, legal _, legal _⟩
  simp_rw [← collect] at v
  obtain ⟨c,s⟩ := stride legalWords a b hq v
  obtain ⟨ha,hb⟩ := align hr legalWords s
  rw [ha,hb] at s
  obtain ⟨ex,ey,ez⟩ := decode hr legalWords s
  have ei := mul_inv_eq_one.mp ha
  have ej : j = j' := by
    change a * (j*j'⁻¹) = 1 at hb
    rwa [ha,one_mul,mul_inv_eq_one] at hb
  have ek : k = k' := by rwa [hb,one_mul,mul_inv_eq_one] at u
  exact ⟨Prod.ext ei (word_inj ex),Prod.ext ej (word_inj ey),Prod.ext ek (word_inj ez)⟩

end DigitTPP
