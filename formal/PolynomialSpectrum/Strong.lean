import PolynomialSpectrum.Compression
import PolynomialSpectrum.Round
import PolynomialSpectrum.Correct

/-! Closing the induction: conditional compression implies exact inversion. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal



variable {N d : ℕ} [NeZero N] {u : Ultrafilter ℕ}
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)]

lemma simultaneous (P : ∀ n, X n → ZMod N)
    (hb : ¬ Tendsto (fun n => bias ZMod.stdAddChar (P n)) u (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (T : ∀ n, Fin k → X n) (g : (Fin k → ZMod N) → ZMod N),
      ∀ᶠ n in u, (𝔼 x, if P n x = g (fun j => diff (P n) (T n j) x)
        then (0:ℝ) else 1) ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := gap (fun n => norm_nonneg _) hb
  obtain ⟨k,hk⟩ := coarse hδ hε N
  have hall (n : ℕ) :
      ∃ (T : Fin k → X n) (g : (Fin k → ZMod N) → ZMod N),
        δ ≤ bias ZMod.stdAddChar (P n) →
        (𝔼 x, if P n x = g (fun j => diff (P n) (T j) x) then (0:ℝ) else 1) ≤ ε := by
    by_cases h' : δ ≤ bias ZMod.stdAddChar (P n)
    · obtain ⟨T,g,hg⟩ := hk (X n) (P n) h'
      exact ⟨T,g,fun _ => hg⟩
    exact ⟨0,0,fun hn => (h' hn).elim⟩
  choose T g hg using hall
  obtain ⟨g',hg'⟩ := fixed u g
  refine ⟨k,T,g',?_⟩
  filter_upwards [hd,hg'] with n hn hgn
  rw [←hgn]
  exact hg n hn

lemma corrected_rep {I : Type} [Fintype I] (dec : (I → ZMod N) → ZMod N)
    {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Fintype (Y n)]
    (V : ∀ n, X n →+ X n) (W : ∀ n, Y n →+ Y n)
    (L : ∀ n, I → X n × Y n →+ X n)
    (hV : ∀ n i p, L n i ((V n).prodMap (W n) p) = V n (L n i p))
    {k : ℕ} (T : ∀ n, Fin k → X n) (g : (Fin k → ZMod N) → ZMod N)
    (P : ∀ n, X n → ZMod N) (hp : ∀ n, Good (V n) (d+1) (P n)) (h : Means N d u) :
    Rep N d u V (fun n x => 𝔼 y,
      ZMod.stdAddChar (dec fun i => g fun j => diff (P n) (T n j) (L n i (x,y)))) := by
  let Q (n : ℕ) (p : X n × Y n) (ij : I × Fin k) :=
    diff (P n) (T n ij.2) (L n ij.1 p)
  have hQ (n : ℕ) : Good ((V n).prodMap (W n)) d (Q n) := good_pi.mpr fun ij =>
    ((hp n).delta (T n ij.2)).pull (L n ij.1) (hV n ij.1)
  let θ (v : I × Fin k → ZMod N) :=
    ZMod.stdAddChar (dec fun i => g fun j => v (i,j))
  exact h.table V W Q hQ θ

lemma recover (V : ∀ n, X n →+ X n) (P : ∀ n, X n → ZMod N) (hp : ∀ n, Good (V n) (d+1) (P n))
    (h : Means N d u) (hb : ¬ Tendsto (fun n => bias ZMod.stdAddChar (P n)) u (𝓝 0))
    {I : Type} [Fintype I] (dec : (I → ZMod N) → ZMod N)
    {Y : ℕ → Alphabet} (W : ∀ n, (Y n).obj →+ (Y n).obj)
    (L : ∀ n, I → X n × (Y n).obj →+ X n)
    (hV : ∀ n i p, L n i ((V n).prodMap (W n) p) = V n (L n i p))
    (hL : ∀ n i x (v : X n → ℝ), (𝔼 y, v (L n i (x,y))) = 𝔼 z, v z)
    (he : ∀ n x y, dec (fun i => P n (L n i (x,y))) = P n x) :
    ∃ (J : Type) (_ : Fintype J) (Q : ∀ n, X n → J → ZMod N)
      (θ : (J → ZMod N) → ZMod N), (∀ n, Good (V n) d (Q n)) ∧
        ∀ᶠ n in u, ∀ x, P n x = θ (Q n x) := by
  obtain ⟨ρ,hρ,hs⟩ := separate (ZMod.stdAddChar : AddChar (ZMod N) ℂ)
    ZMod.injective_stdAddChar
  let ε := ρ / (8 * (Fintype.card I + 1))
  obtain ⟨k,T,g,hg⟩ := simultaneous P hb (show 0 < ε by unfold ε;positivity)
  have hr := corrected_rep dec (Y:=fun n => (Y n).obj) V W L hV T g P hp h
  let b (n : ℕ) (x : X n) := g fun j => diff (P n) (T n j) x
  let F (n : ℕ) (x : X n) := 𝔼 y, ZMod.stdAddChar (dec fun i => b n (L n i (x,y)))
  have ht : ∀ᶠ n in u, ∀ x, ‖ZMod.stdAddChar (P n x) - F n x‖ ≤ ρ/4 := by
    filter_upwards [hg] with n hv
    exact correct dec (L n) (hL n) (f:=P n) (g:=b n) (he n) hρ hv
  exact rounding (P:=P) (g:=F) (fun n => (hp n).poly) hρ hs hr ht

lemma strong_of_means (h : Means N d u) : Strong N d u := by
  intro X _ _ V P hp hb
  obtain ⟨I,t,dec,H⟩ := cube (ZMod N) (d+1)
  choose Y W L hV hL he using fun n => H (X n) (V n)
  exact recover V P hp h hb dec (Y:=Y) W L hV hL (fun n => he n (P n) (hp n).poly)

theorem strong (N d : ℕ) [NeZero N] (u : Ultrafilter ℕ) : Strong N d u := by
  apply strong_of_means
  induction d with
  | zero => exact means_zero N u
  | succ d ih => exact means_succ ih (strong_of_means ih)

#print axioms strong

end PolynomialSpectrum
