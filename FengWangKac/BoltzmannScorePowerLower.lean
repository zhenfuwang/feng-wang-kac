import FengWangKac.BoltzmannScorePowerSupport

/-! # Lower semicontinuity of the weighted score moment under weak gradient convergence -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

variable {V₀ : Velocity → Velocity} {W₀ : Velocity → ℝ}

theorem cancel (hn : 0 < ν₀) (h : X ≤ 2/(2+ν₀)*K + ν₀/(2+ν₀)*X) : X ≤ K := by
  have hp : 0 < 2+ν₀ := by positivity
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hp] at h
  linarith

def captured (k : ℕ) (ν₀ : ℝ) (g : Velocity → ℝ) (V₀ : Velocity → Velocity)
    (n : ℕ) (v : Velocity) :=
  ‖((fun x => √(mask n (multiplier k ν₀ g V₀) x)) • V₀) v‖^2

theorem captured_bound (h : S.Limit φ u) (ht : 0 ≤ t) (hn : 0 < ν₀)
    (hg : SobolevSlice (u t) V₀)
    (hh : ∃ᶠ i in atTop, Expected volume (target k ν₀ (S.path (φ i) t)) K) (n : ℕ) :
    Expected volume (captured k ν₀ (u t) V₀ n) K := by
  let L := (atTop : Filter ℕ) ⊓ principal
    {i | Expected volume (target k ν₀ (S.path (φ i) t)) K}
  haveI : L.NeBot := frequently_iff_neBot.mp hh
  let 𝒰 := Ultrafilter.of L
  have hu : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le L).trans inf_le_left
  have hv : (𝒰 : Filter ℕ) ≤ principal
      {i | Expected volume (target k ν₀ (S.path (φ i) t)) K} :=
    (Ultrafilter.of_le L).trans inf_le_right
  have hw := mask_meas (multiplier_meas (h.density t ht).measurable hg.measurable k ν₀) n
  have ha := moving_scalar h ht hw (mask_nn (multiplier_nn _ _ _ _) n) (mask_le n _)
  have he := (h.weak_gradient ht hg hu).scale hu ha
  refine ⟨(memLp_two_iff_integrable_sq_norm he.limit.aestronglyMeasurable).mp he.limit,?_⟩
  apply cancel hn
  apply he.lower
  filter_upwards [le_principal_iff.mp hv] with i hi
  exact weighted_bound h ht hn hg i n hi

def weakTarget (k : ℕ) (ν₀ : ℝ) (g : Velocity → ℝ) (V₀ : Velocity → Velocity)
    (v : Velocity) :=
  bracket v ^ k * g v * ‖weakScore g V₀ v‖ ^ (2+ν₀)

theorem weak_eq (k : ℕ) (ν₀ : ℝ) (g : Velocity → ℝ) (V₀ : Velocity → Velocity)
    (hg : 0 < g v) (hn : 0 < ν₀) :
    weakTarget k ν₀ g V₀ v = multiplier k ν₀ g V₀ v * ‖V₀ v‖^2 := by
  rw [weakTarget,multiplier,← score_square hg,Real.rpow_add_of_nonneg (norm_nonneg _)
    (by norm_num) hn.le,Real.rpow_two]
  ring

/-- The same bound holds for the logarithmic gradient of the limit, without
pointwise convergence of any gradient field. -/
theorem lower (h : S.Limit φ u) (ht : 0 ≤ t) (hn : 0 < ν₀)
    (hg : SobolevSlice (u t) V₀)
    (hh : ∃ᶠ i in atTop, Expected volume (target k ν₀ (S.path (φ i) t)) K) :
    Expected volume (weakTarget k ν₀ (u t) V₀) K := by
  refine expected_limit (captured_bound h ht hn hg hh) (fun _ _ => sq_nonneg _) ?_
  filter_upwards [h.positive_ae ht] with v hv
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (multiplier k ν₀ (u t) V₀ v))] with n hn'
  rw [weak_eq k ν₀ _ _ hv hn,captured,scale_sq
    (mask_nn (multiplier_nn k ν₀ (u t) V₀) n v),mask,if_pos hn']

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
