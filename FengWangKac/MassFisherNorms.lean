import FengWangKac.MassFisherTrace
import FengWangKac.MassFisherCeiling
import FengWangKac.LocalLandauFiniteBound
import FengWangKac.LocalLandauFiniteHardy
import FengWangKac.LandauLocalNorms

/-!
# Finite-interval norm bounds from mass and Fisher information

Hardy's inequality controls the diffusion on each time interval.
The compact-cylinder gradient trace allows the interior estimate
without any continuity hypothesis on the initial Hessian. Together
with the propagated sixteenth moment this yields a finite ceiling.
-/

noncomputable section
open MeasureTheory Real Set
open scoped ContDiff

namespace FengWangKac

/-- The information bound is allowed to depend on each finite interval. -/
def LocallyBoundedFisher (f : ℝ → Velocity → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ I : ℝ, ∀ t, 0 < t → t ≤ T →
    Integrable (fun v => ‖logGradient (f t) v‖ ^ 2 * f t v) ∧
    (∫ v, ‖logGradient (f t) v‖ ^ 2 * f t v) ≤ I

namespace IsClassicalLandauSolution
open FiniteCeiling

variable {a : InitialBounds} {f : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}

/-- No a priori bounds at spatial infinity or initial derivative traces
are needed beyond the assumptions on the initial density. -/
theorem local_norms_of_mass_fisher (h : IsClassicalLandauSolution f σ)
    (hi : InitialDensity a (f 0))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry f) (Ioi 0 ×ˢ univ))
    (hm : ∀ t, 0 < t → (∫ v, f t v) = 1)
    (hF : LocallyBoundedFisher f) : LocallyBoundedLandau f := by
  have hw (T : ℝ) (hT : 0 < T) :
      ∃ I > (0:ℝ), ∀ t, 0 < t → t ≤ T → Data (f t) I := by
    obtain ⟨B,hB⟩ := hF T hT
    refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun t ht htT => ?_⟩
    obtain ⟨hint,hb⟩ := hB t ht htT
    have hn := h.nonneg t ht.le
    have hmass := hm t ht
    have hdiff := (h.space t ht).differentiable (by simp)
    exact ⟨hdiff.continuous,hn,hmass,hardy_nonnegative hdiff hn
      (Integrable.of_integral_ne_zero (hmass.trans_ne one_ne_zero)) hint
      (hb.trans (le_max_right _ _))⟩
  have hp (t : ℝ) (ht : 0 ≤ t) (v : Velocity) : 0 < f t v := by
    rcases ht.eq_or_lt with rfl|ht
    · exact hi.pos v
    obtain ⟨I,hI,hb⟩ := hw t ht
    have hlo := h.finite_lower_until hi (by positivity : 0 < 1 + I)
      (fun s hs hst => (hb s hs hst).upper) t ht.le le_rfl v
    exact (gaussianBarrier_pos (exp_pos _) _ _ _ _).trans_le hlo
  have hg : ContinuousOn (fun z : ℝ × Velocity => gradient (f z.1) z.2) (Ici 0 ×ˢ univ) := by
    obtain ⟨I,hI,hb⟩ := hw 1 zero_lt_one
    obtain ⟨c,hc,ha⟩ := coefficients h hi zero_lt_one hI hb
    exact MassFisher.gradient_continuous h hi hs (FisherCoefficient.upper_pos _) hc
      (fun t ht => ha t ht.1 ht.2)
  intro T hT
  obtain ⟨I,hI,hb⟩ := hw T hT
  obtain ⟨c,hc,ha⟩ := coefficients h hi hT hI hb
  obtain ⟨M,hM,he⟩ := moments h hi hs hT hI hb 16
  obtain ⟨P,hP⟩ := MassFisher.ceiling hi h hs hg hp (FisherCoefficient.upper_pos _) hc ha hI
    (fun t ht htT => (hb t ht htT).hardy) (by decide : 15 ≤ 16) hM he
  refine ⟨max 1 P,fun t ht htT => ⟨Integrable.of_integral_ne_zero
    ((hm t ht).trans_ne one_ne_zero),(hm t ht).trans_le (le_max_left _ _),?_⟩⟩
  exact fun v => (hP t ht.le htT v).trans (le_max_right _ _)

end IsClassicalLandauSolution
end FengWangKac
