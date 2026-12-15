import DiagonalOverlap.Selection

/-! Measurable selection on finite observations without exposing untested scores. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {J : Type*}

/-- Hide all untested coordinates before selecting the packet.
No decidable equality instance on the index type is required. -/
def report (s : Finset J) (v : J → ℝ) (j : J) := if j ∈ s then v j else 0

def retain (s : Finset J) (v : J → ℝ) := packet (report s v) s

theorem report_on {s : Finset J} (v : J → ℝ) {j : J} (hj : j ∈ s) :
    report s v j = v j := if_pos hj

theorem retain_congr (s : Finset J) {v u : J → ℝ}
    (h : ∀ j ∈ s, v j = u j) : retain s v = retain s u := by
  have eq : report s v = report s u := by
    funext j
    by_cases hj : j ∈ s
    · exact (report_on _ hj).trans ((h _ hj).trans (report_on _ hj).symm)
    simp [report, hj]
  rw [retain, retain, eq]

theorem qualifies_report {s a : Finset J} (v : J → ℝ) (h : a ⊆ s) :
    qualifies (report s v) a ↔ qualifies v a := by
  have he : ∑ j ∈ a, report s v j = ∑ j ∈ a, v j :=
    sum_congr rfl (fun _ hj => report_on v (h hj))
  simp only [qualifies, he]

/-- Both the selected set and the decision to keep it are functions
of the scores at the tested positions alone. -/
theorem retain_decision (s : Finset J) {v u : J → ℝ}
    (h : ∀ j ∈ s, v j = u j) :
    (retain s v ⊆ s ∧ qualifies v (retain s v)) ↔
    (retain s u ⊆ s ∧ qualifies u (retain s u)) := by
  rw [retain_congr _ h]
  apply and_congr_right
  intro ha
  have he := sum_congr rfl (fun i (hi : i ∈ retain s u) => h i (ha hi))
  simp only [qualifies, he]


variable {Ω : Type*} [Fintype Ω] (v : Ω → J → ℝ) (s : Ω → Finset J)

def screened := success (fun w => report (s w) (v w)) s

theorem certify {x : Ω} (hx : x ∈ screened v s) :
    retain (s x) (v x) ⊆ s x ∧ qualifies (v x) (retain (s x) (v x)) := by
  unfold screened success at hx
  obtain ⟨sub,ok⟩ := (mem_filter.mp hx).2
  exact ⟨sub,(qualifies_report (v x) sub).mp ok⟩

end DiagonalOverlap
