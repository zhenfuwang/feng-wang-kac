import FengWangKac.OrderedScale
import FengWangKac.HigherBernsteinGaussian

/-!
# The ordered logarithmic induction of Section 2.3

The bound on the logarithmic gradient starts the induction. In the step
from m to m+1 the logarithmic estimates through order m give the inputs
to both differential inequalities. At the initial time use only the
finite-order product rule to pass to the density derivatives.
-/

noncomputable section
open Real Set
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Ordered
open Higher Bernstein HigherBernstein

variable {l L G A : ℝ} {f : Velocity → ℝ}

theorem log_one (h : ∀ v, ‖logGradient f v‖ ≤ G * bracket v) : LogBounds 1 G f := by
  intro I hi hj v
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (le_antisymm hj hi)
  change |D (basis i) (logDensity f) v| ≤ _
  rw [← gradient_inner]
  simpa [basis,logGradient] using (abs_real_inner_le_norm (logGradient f v) (basis i)).trans
    (mul_le_mul_of_nonneg_right (h v) (norm_nonneg _))

theorem log_induction (m : ℕ) (hm : 0 < m)
    (hl : 0 < l) (hL : 0 < L) (hG : 0 < G) (hA : 0 ≤ A) :
    ∃ C > (0:ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      (∀ t, 0 ≤ t → GaussianProfile l L (u t)) →
      (∀ t, 0 ≤ t → ∀ v, ‖logGradient (u t) v‖ ≤ G * bracket v) →
      (∀ j, 0 < j → j ≤ m → Trace j u) →
      Jets m (logDensity (u 0)) → LogBounds m A (u 0) →
      ∀ t, 0 ≤ t → LogBounds m C (u t) := by
  induction m,hm using Nat.le_induction with
  | base =>
    exact ⟨G,hG,fun _ _ _ _ _ hgrad _ _ _ t ht => log_one (hgrad t ht)⟩
  | succ m hm ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨P,hP,hp⟩ := density_bounds m hB.le
    obtain ⟨I,hI,hi⟩ := density_bounds (m+1) hA
    obtain ⟨Q,hQ,hq⟩ := positive_order_inequality_of_gaussian m hm hl hL hG.le hP
    obtain ⟨R,hR,hr⟩ := positive_order_inequality_of_gaussian (m+1) (by omega) hl hL hG.le hP
    obtain ⟨K,hK,hk⟩ := propagate hm hl hL hG.le
      (tensorBound_nonneg (m+1) I) (tensorBound_nonneg m P) hQ hR
    refine ⟨B + √K + 2 ^ m * P * B,by positivity,?_⟩
    intro u σ h hu hg hgrad htr hj hin t ht
    have hpos (s) (hs : 0 ≤ s) := (hg s hs).pos
    have jets (s) (hs : 0 ≤ s) : Jets (m+1) (logDensity (u s)) := by
      rcases hs.eq_or_lt with rfl|hs
      · exact hj
      · exact jets_of_smooth _ ((smooth_space hu hs).log fun v => (hpos s hs.le v).ne')
    have hlow := hb u σ h hu hg hgrad (fun j hj' hj'' => htr j hj' (by omega))
      (hj.mono (Nat.le_succ m)) (hin.mono (Nat.le_succ m))
    have hd (s) (hs : 0 ≤ s) := hp (u s) (hpos s hs)
      ((jets s hs).mono (Nat.le_succ m)) (hlow s hs)
    have hd₀ := hi (u 0) (hpos 0 le_rfl) hj hin
    have htop := hk u σ h hu hg hgrad (htr m hm (Nat.le_succ _))
      (htr (m+1) (by omega) le_rfl) (fun s hs => (hd s hs).scaled_le (hpos s hs))
      (hd₀.scaled_le (hpos 0 le_rfl))
      (fun s hs => hq u σ h hu s hs (hg s hs.le) (hgrad s hs.le)
        (fun j hj' => (hd s hs.le).tuple j hj'.le))
      (fun s hs => hr u σ h hu s hs (hg s hs.le) (hgrad s hs.le)
        (fun j hj' => (hd s hs.le).tuple j (Nat.le_of_lt_succ hj'))) t ht
    exact log_bounds_step hP.le hB.le (sqrt_nonneg K) (hpos t ht) (jets t ht)
      (hlow t ht) (hd t ht) (top_of_scaled hK.le (hpos t ht) htop)

end FengWangKac.Ordered
