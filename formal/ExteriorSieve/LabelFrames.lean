import ExteriorSieve.UniformFrames
import ExteriorSieve.Listings

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} {j n T : ℕ} {H : ι → Submodule K (Fin n → K)}

def entries (u : Fin j → Full K n W) (i : Fin n) (l : Fin j) :=
  (u l).val (Pi.basisFun K (Fin n) i)

lemma readback (u : Fin j → Full K n W) (l : Fin j) :
    frame (sample K (entries u)) l = (u l).val := by
  apply (Pi.basisFun K (Fin n)).ext
  intro i
  rw [frame,LinearMap.comp_apply,sample_row]
  rfl

variable [Fintype ι] [FiniteDimensional K W]
variable (F : ι → Grass K n (finrank K W)) (h T j : ℕ)

abbrev fromList :=
  Listing (gate (fun i => (F i).val) (h+2) T) j × (Fin j → W ≃ₗ[K] W)

def rows (z : fromList F h T j) (l : Fin j) :=
  sendFrame (F (listAt z.1 l)) (z.2 l)

lemma bad_rows (hj : j < T) (z : fromList F h T j) :
    fault K (h+2) h (entries (rows F h T j z)) := by
  refine ⟨fun l => ?_,?_,by omega⟩
  · rw [readback]
    exact (rows F h T j z l).property
  · have eq : planes (sample K (entries (rows F h T j z))) =
        (fun i => (F i).val) ∘ listAt z.1 := by
      ext l : 1
      rw [planes,readback]
      exact which _ _
    rw [eq]
    exact list_failure z.1 hj

lemma row_inj (hin : Injective F) :
    Injective (fun z => entries (rows F h T j z)) := by
  rintro ⟨x,v⟩ ⟨y,w⟩ e
  have q (l : Fin j) : sendFrame (F (listAt x l)) (v l) =
      sendFrame (F (listAt y l)) (w l) := by
    apply Subtype.ext
    change (rows F h T j (x,v) l).val = (rows F h T j (y,w) l).val
    rw [←readback,←readback,show entries (rows F h T j (x,v)) =
      entries (rows F h T j (y,w)) from e]
  have g : x = y := by
    apply listings_inj
    ext l
    apply hin
    exact Subtype.ext (by rw [←which _ (v l),q,which])
  subst y
  exact Prod.ext rfl (funext fun l => frame_injective _ (q l))

lemma bad_from_frames [Finite K] [Finite W] (hin : Injective F) (hj : j < T) :
    (failures (gate (fun i => (F i).val) (h+2) T) j).card * j.factorial *
        Nat.card (W ≃ₗ[K] W)^j ≤
      Nat.card {x : Fin n → Fin j → W // fault K (h+2) h x} := by
  let map : fromList F h T j → {x : Fin n → Fin j → W // fault K (h+2) h x} :=
    fun z => ⟨_, bad_rows F h T j hj z⟩
  have hi : Injective map :=
    fun _ _ e => row_inj F h T j hin (congrArg Subtype.val e)
  have hb := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,size_list,Nat.card_fun,Nat.card_fin] at hb
  exact hb

end ExteriorSieve
end
