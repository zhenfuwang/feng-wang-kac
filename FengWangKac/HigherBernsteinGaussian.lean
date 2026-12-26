import FengWangKac.HigherBernsteinAbsorption
import FengWangKac.HigherGaussian
import FengWangKac.HigherDiffusion

/-!
# The Bernstein differential inequality at every order

The lower relative derivative estimates and Gaussian upper bound supply
the data of Lemma 2.7. Its coefficient bounds, along with ellipticity,
then give Lemma 2.8. The constant is chosen before the solution or time.
-/

noncomputable section
open Real Set MeasureTheory
open scoped ContDiff

namespace FengWangKac
open Bernstein Higher HigherBernstein

variable {l L G P : ℝ}

private theorem upper_continuous {f : Velocity → ℝ}
    (hg : GaussianProfile l L f) (hf : Continuous f) :
    ∀ v, f v ≤ L * exp (-l * ‖v‖ ^ 2) := by
  let g := fun v : Velocity => L * exp (-l * ‖v‖ ^ 2)
  have hc : Continuous g := by unfold g; fun_prop
  have he : (fun v => min (f v) (g v)) =ᵐ[volume] f :=
    hg.upper.mono fun _ hu => min_eq_left hu
  have h := Measure.eq_of_ae_eq he (hf.min hc) hf
  exact fun v => min_eq_left_iff.mp (congrFun h v)

/-- The assumptions on the lower derivatives include the density itself
at order zero. No derivative of order m or higher is assumed bounded. -/
theorem positive_order_inequality_of_gaussian (m : ℕ) (hm : 0 < m)
    (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) (hP : 0 < P) :
    ∃ C > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ∀ t, 0 < t → GaussianProfile l L (u t) →
      (∀ w, ‖logGradient (u t) w‖ ≤ G * bracket w) →
      (∀ j, j < m → ∀ (J : Fin j → Fin 3) w,
        |orderedD J (u t) w| ≤ P * bracket w ^ j * u t w) → ∀ v,
      higherOperator (σ t v) (8 * π * u t v)
        (fun s x => orderedSquare m (u s) x / u s x) t v ≤
        -(orderedDissipation m (σ t v) (u t) v / u t v) +
        C * (orderedSquare m (u t) v / u t v / bracket v +
          bracket v ^ (2*m-1) * u t v) := by
  obtain ⟨_,_,B,hB,c,hc,hb⟩ := higher_bounds_of_gaussian hl hL hG
  obtain ⟨A,hA,ha⟩ := landau_higher_entries m (mul_pos hP hL) hl
  refine ⟨cost (total m A B G P) c,cost_pos (total_pos m hA hB hG hP) hc,?_⟩
  intro u σ h hu t ht hg hs hp v
  have hf : ContDiff ℝ ∞ (u t) := smooth_space hu ht
  have hx := hb _ _ (hf.differentiable (by simp)) hg hs (h.factor t ht)
  have hd := HigherDiffusion.Data.of_relative hL hl hP hf (upper_continuous hg hf.continuous) hp
  obtain ⟨hr,he⟩ := ha hd (h.factor t ht)
  exact h.ordered_inequality hm hu ht
    ⟨hA,hB,hG,hP,hc,hg.pos,hx.weight,hs,hx.lower,hp,hr,he⟩ v

/-- Lemma 2.8 in the order range used in the paper. -/
theorem ordered_inequality_of_gaussian (m : ℕ) (hm : 2 ≤ m)
    (hl : 0 < l) (hL : 0 < L) (hG : 0 ≤ G) (hP : 0 < P) :
    ∃ C > (0 : ℝ), ∀ u σ, IsClassicalLandauSolution u σ →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) →
      ∀ t, 0 < t → GaussianProfile l L (u t) →
      (∀ w, ‖logGradient (u t) w‖ ≤ G * bracket w) →
      (∀ j, j < m → ∀ (J : Fin j → Fin 3) w,
        |orderedD J (u t) w| ≤ P * bracket w ^ j * u t w) → ∀ v,
      higherOperator (σ t v) (8 * π * u t v)
        (fun s x => orderedSquare m (u s) x / u s x) t v ≤
        -(orderedDissipation m (σ t v) (u t) v / u t v) +
        C * (orderedSquare m (u t) v / u t v / bracket v +
          bracket v ^ (2*m-1) * u t v) := by
  exact positive_order_inequality_of_gaussian m (by omega) hl hL hG hP

end FengWangKac
