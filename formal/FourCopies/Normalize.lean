import FourCopies.Count

/-!
An elementary proof that equal cyclic norm images give a unit
matching the two form coefficients modulo traces.
-/
namespace FourCopies
open Finset
variable {R : Type*} [Ring R] [StarRing R]

theorem translate {a b d x y z : R} (ha : Symm a) (hd : Symm d)
    (hx : Match a (star x*d*x)) (hy : Match b (star y*d*y))
    (hz : Match a (star z*d*z)) :
    Match b (star (z-x+y)*d*(z-x+y)) := by
  have zero : Match 0 (a+a) := by
    exact ⟨-a,by unfold Symm at ha; simp [tr,ha]⟩
  have hn : Match a (star (-x)*d*(-x)) := by simpa using hx
  have m := (zero.trans (hz.add hn)).trans (norm_add hd z (-x))
  simpa only [sub_eq_add_neg,zero_add] using
    (m.add hy).trans (norm_add hd (z + -x) y)

section
variable [Fintype R] [DecidableEq R]
def principal (x : R) : Finset R := univ.image (x * ·)

omit [StarRing R] in
theorem factor (x p : R) : principal x ⊆ principal p ↔ ∃ t, p*t=x := by
  constructor
  · intro le
    have z := le (show x ∈ principal x from mem_image.mpr ⟨1,mem_univ _,mul_one _⟩)
    simpa [principal] using z
  · rintro ⟨t,rfl⟩ z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨t*w,mem_univ _,(mul_assoc _ _ _).symm⟩

open scoped Classical in
noncomputable def solutions (a b : R) : Finset R := univ.filter (fun x => Match a (star x*b*x))

omit [DecidableEq R] in
theorem mem_solutions {a b x : R} :
    x ∈ solutions a b ↔ Match a (star x*b*x) := by simp [solutions]

noncomputable def restricted (a b p : R) := (solutions a b).filter (fun x => principal x ⊆ principal p)

theorem res_map {a b c p x y : R} (g : x ∈ restricted a b p)
    (h : Match c (star y*a*y)) : x*y ∈ restricted c b p := by
  obtain ⟨u,m⟩ := mem_filter.mp g
  obtain ⟨z,hz⟩ := (factor _ _).mp m
  refine mem_filter.mpr ⟨mem_solutions.mpr ?_,(factor _ _).mpr ⟨z*y,?_⟩⟩
  · simpa only [star_mul,mul_assoc] using h.trans ((mem_solutions.mp u).sandwich y)
  · rw [← mul_assoc,hz]

theorem res_translate {a b c p x y z : R} (ha : Symm a) (hb : Symm b)
    (u : x ∈ restricted a b p) (v : y ∈ restricted c b p)
    (w : z ∈ restricted a b p) : z-x+y ∈ restricted c b p := by
  obtain ⟨i,j⟩ := mem_filter.mp u
  obtain ⟨k,l⟩ := mem_filter.mp v
  obtain ⟨r,s⟩ := mem_filter.mp w
  obtain ⟨f,hf⟩ := (factor _ _).mp j
  obtain ⟨g,hg⟩ := (factor _ _).mp l
  obtain ⟨t,ht⟩ := (factor _ _).mp s
  exact mem_filter.mpr ⟨mem_solutions.mpr (translate ha hb (mem_solutions.mp i)
    (mem_solutions.mp k) (mem_solutions.mp r)),(factor _ _).mpr
    ⟨t-f+g,by rw [mul_add,mul_sub,ht,hf,hg]⟩⟩

theorem restricted_counts {a b : R} (ha : Symm a) (hb : Symm b)
    (e : Reach a b) (f : Reach b a) (p : R) :
    (restricted a b p).card = (restricted b b p).card := by
  obtain ⟨u,g⟩ := e
  obtain ⟨v,h⟩ := f
  by_cases yes : (restricted a b p).Nonempty
  · obtain ⟨x,hx⟩ := yes
    have hy := res_map hx h
    exact card_bij' (fun z _ => z-x+x*v) (fun z _ => z-x*v+x)
      (fun _ hz => res_translate ha hb hx hy hz) (fun _ hz => res_translate hb hb hy hx hz)
      (by intro z _; simp) (by intro z _; simp)
  · have no : ¬ (restricted b b p).Nonempty :=
      fun ⟨z,hz⟩ => yes ⟨z*u,res_map hz g⟩
    rw [not_nonempty_iff_eq_empty.mp yes,not_nonempty_iff_eq_empty.mp no]

end

theorem normalize [Finite R] {a b : R} (ha : Symm a) (hb : Symm b)
    (e : Reach a b) (f : Reach b a) :
    ∃ x, IsUnit x ∧ Match a (star x*b*x) := by
  classical
  letI := Fintype.ofFinite R
  have ct := generators principal (solutions a b) (solutions b b)
    (restricted_counts ha hb e f) (principal 1)
  have nh : 0 < ((solutions b b).filter (fun z => principal z = principal 1)).card :=
    card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_solutions.mpr (by simp [Match.refl]),rfl⟩⟩
  rw [← ct] at nh
  obtain ⟨x,hx⟩ := card_pos.mp nh
  obtain ⟨s,m⟩ := mem_filter.mp hx
  obtain ⟨t,ht⟩ := (factor (1:R) x).mp (by rw [m])
  exact ⟨x,IsUnit.of_mul_eq_one t ht,mem_solutions.mp s⟩

end FourCopies
