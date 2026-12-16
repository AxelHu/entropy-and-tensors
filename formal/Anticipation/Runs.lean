import Anticipation.Extension

/-! The complementary estimates for an early exit and for continuing down the spine. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

def stays (e : ℕ) (x : Stream) := ∀ i, line e i → (pixel x i).1 = false

theorem follows {e : ℕ} {x : Stream} (h : live x e) : stays e x :=
  fun _ hline => (face (line_mem hline) _).2 (.inl ⟨hline.2,h⟩)

theorem echo {x y : Stream} {e : ℕ} (h : Same x y (start e))
    (u : stays e x) (v : stays e y) : Same x y (core e) := by
  intro i hi
  by_cases p : i < start e
  · exact h i p
  have l : line e i := ⟨not_lt.mp p,hi⟩
  apply Prod.ext
  · exact (u i l).trans (v i l).symm
  · apply Bool.eq_iff_iff.mpr
    rw [place (line_mem l),place (line_mem l)]
    constructor <;> rintro ⟨_,j,_,rfl,_⟩ <;> exact ((slot_core e j).not_gt hi).elim

theorem keep_before {e : ℕ} {x y : Stream} (h : ∀ j < start e, x j = y j) :
    Same x y (start e) := by
  intro i hi
  have ht := atBlock_mem i
  have k : atBlock i < e := (smono.lt_iff_lt).mp (ht.1.trans_lt hi)
  exact depends ht (fun j hj => h j (hj.2.trans_le (smono.monotone k)))

noncomputable def run (e : ℕ) := Ico (start e) (start (e+1))

theorem in_run {e i : ℕ} : i ∈ run e ↔ block e i := mem_Ico

theorem run_card (e : ℕ) : (run e).card = span (width e) := by
  rw [run,Nat.card_Ico,step]
  omega

theorem leave_cover (e : ℕ) (x : Stream) :
    ∃ S : Finset Stream, S.card ≤ 2 ^ (span (width e) - width e) ∧
      (∀ y ∈ S, Same y x (start e)) ∧
      ∀ z, Same z x (start e) → ¬stays e z → ∃ y ∈ S, Same z y (start (e+1)) := by
  let U := run e \ marks e
  obtain ⟨S,hs,hp,hq⟩ := label_cover (start (e+1))
    (fun y => Same y x (start e) ∧ ¬stays e y) (fun y (i : U) => y i) (by
      intro y z hy hz he i hi
      by_cases h : i < start e
      · exact (hy.1.trans hz.1.symm) i h
      refine depends (e := e) ⟨not_lt.mp h,hi⟩ ?_
      intro j hj
      by_cases p : j ∈ marks e
      · obtain ⟨l,hl,rfl⟩ := mem_marks.mp p
        rw [(dead.mp (show ¬live y e from fun u => hy.2 (follows u))) l hl,
            (dead.mp (show ¬live z e from fun u => hz.2 (follows u))) l hl]
      · exact congrFun he ⟨j,mem_sdiff.mpr ⟨in_run.mpr hj,p⟩⟩)
  have eq : U.card = span (width e) - width e := by
    rw [show U = run e \ marks e from rfl,
      card_sdiff_of_subset (show marks e ⊆ run e from fun _ h => in_run.mpr (mark_block h)),
      run_card,nmarks]
  refine ⟨S,?_,fun y h => (hp y h).1,fun z u v => hq z ⟨u,v⟩⟩
  change S.card ≤ Fintype.card (Labels U) at hs
  rw [cards,eq] at hs
  exact hs

theorem stay_pack (e : ℕ) (x : Stream) :
    ∃ S : Finset Stream, S.card = 2 ^ (span (width e)-1) ∧
      (∀ y ∈ S, Same y x (start e) ∧ stays e y) ∧ Apart S (start (e+1)) := by
  let U := (run e).erase (slot e 0)
  let f (z : Labels U) : Stream := fun i =>
    if h : i ∈ U then z ⟨i,h⟩ else if i = slot e 0 then true else x i
  have hp : slot e 0 ∈ run e := in_run.mpr (slot_mem (pos e))
  have hc : U.card = span (width e) - 1 := (card_erase_of_mem hp).trans (by rw [run_card])
  rw [← hc]
  apply label_pack U (start (e+1)) (fun y => Same y x (start e) ∧ stays e y) f
  · intro z
    constructor
    · refine keep_before ?_
      intro j hj
      have u : j ∉ U := fun h => hj.not_ge (in_run.mp (mem_erase.mp h).2).1
      have v : j ≠ slot e 0 := fun h => hj.not_ge (h.symm ▸ (in_run.mp hp).1)
      simp [f,u,v]
    · apply follows
      exact ⟨0,pos e,by simp [f,U]⟩
  · intro u v h
    funext i
    have g := decoded (in_run.mp (mem_erase.mp i.property).2)
      (x := f u) (y := f v) (fun j hj => h j hj.2)
    simpa only [f,dif_pos i.property] using g

end Anticipation
