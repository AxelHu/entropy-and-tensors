import NilpotentSystems.Substitution

/-! Congruence loci given by a single bounded-degree vector map on every large enough cover. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

open PolynomialSpectrum BiasSpectrum
variable {I : Type} {S T : Set (Input I)} {n m d : ℕ} {p : Input I → ℕ}

def Cut (d : ℕ) (S : Set (Input I)) :=
  ∃ b : ℕ, 0 < b ∧ ∀ (M : ℕ) [NeZero M], b ∣ M →
    ∃ (A : Alphabet) (P : Grid M I → A.obj), Poly d P ∧
      ∀ z, P (digits M z) = 0 ↔ z ∈ S

lemma Cut.all (d : ℕ) : Cut d (univ : Set (Input I)) := by
  refine ⟨1,by decide,fun M _ _ => ⟨{obj:=ZMod 2},_,poly_const d 0,fun z => ?_⟩⟩
  simp

lemma Cut.inter (hs : Cut d S) (ht : Cut d T) : Cut d (S ∩ T) := by
  obtain ⟨b,hb,h⟩ := hs
  obtain ⟨c,hc,g⟩ := ht
  refine ⟨b*c,mul_pos hb hc,fun M _ hd => ?_⟩
  obtain ⟨A,P,hp,he⟩ := h M ((Nat.dvd_mul_right b c).trans hd)
  obtain ⟨B,Q,hq,hf⟩ := g M ((Nat.dvd_mul_left c b).trans hd)
  refine ⟨{obj:=A.obj × B.obj},_,hp.pair hq,fun z => ?_⟩
  exact Prod.mk_eq_zero.trans (and_congr (he z) (hf z))

lemma Cut.divisible (hs : Cut d S) (hp : Shadow S n p) (hn : n ≤ d) (hm : 0 < m) :
    Cut d {z | z ∈ S ∧ m ∣ p z} := by
  obtain ⟨b,hb,h⟩ := hs
  obtain ⟨D,hd,k⟩ := hp
  refine ⟨b*(D*m),by positivity,fun M _ hM => ?_⟩
  obtain ⟨A,P,hP,he⟩ := h M ((Nat.dvd_mul_right _ _).trans hM)
  obtain ⟨Q,hQ,hf⟩ := k M
  obtain ⟨r,hr⟩ := ((Nat.dvd_mul_left (D*m) b).trans hM)
  have hr' : 0 < r := Nat.pos_of_ne_zero fun hh => (NeZero.ne M) (by rw [hr,hh,mul_zero])
  refine ⟨{obj:=A.obj × ZMod M},_,hP.pair ((increase hQ hn).scale r),fun z => ?_⟩
  rw [Prod.mk_eq_zero,he]
  refine and_congr_right fun hz => ?_
  rw [hf z hz,nsmul_eq_mul,← Nat.cast_mul,ZMod.natCast_eq_zero_iff,hr,
    Nat.mul_comm (D*m),Nat.mul_dvd_mul_iff_left hr',Nat.mul_dvd_mul_iff_left hd]

end NilpotentSystems
