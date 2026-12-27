import FengWangKac.SharpCrossProfile
import FengWangKac.SharpTailWindow

/-! # The Fisher and Hardy constants do not depend on the particle count -/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Cross
open KacFisherPropagation Finset

variable {N r : ℕ} {l L G H p M B D I c Q d : ℝ} {f g s : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ : Velocity → Velocity}

theorem tensor_cost_eq (hf : PositiveDensity f) (hc : ContDiff ℝ 1 f)
    (hi : Integrable (fun v => ‖logGradient f v‖^2 * f v)) :
    (∫ V : Configuration N, totalCost (tensorDensity f) V) =
      N * ∫ v, ‖logGradient f v‖^2 * f v := by
  have hl : ContDiff ℝ 1 (logTensor (N := N) f) :=
    (tensor_regular hc).log (fun V => (tensorDensity_pos hf.pos V).ne')
  have he (i : Fin N) (V : Configuration N) :
      cost (injectionAt i) (tensorDensity f) V =
      ‖logGradient f (V i)‖ ^ 2 * tensorDensity f V := by
    have hg : projectGradient (injectionAt i) (log ∘ tensorDensity f) V = productScore f V i := by
      rw [show productScore f V i = _ from (particleGradient_logTensor hf.pos V i).symm,
        particleGradient_eq (hl.differentiable le_rfl V)]
      rfl
    rw [cost,hg,productScore]
  have hw (i : Fin N) := tensorDensity_coordinate hf.integrable hf.mass hi i
  unfold totalCost
  simp_rw [he]
  rw [integral_finset_sum _ fun i _ => (hw i).1]
  simp [(hw _).2]

theorem uniform_particle {F : ℝ → Configuration N → ℝ}
    (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : FluxBounds f G H) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f)
    {t : ℝ} (ht : 0 ≤ t) : ParticleFisherBound (F t) (√(profileCost l L G)) := by
  obtain ⟨hi,ha⟩ := profile_information hl hL hf hb
  have hh := tensor_fisher_propagation hl hL hf hc hb hn hF h₀ t ht
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [tensor_cost_eq hf.toPositiveDensity hc hi,mul_div_cancel_left₀ _ hp] at hh
  exact fun i X hx hk => (hh i X hx hk).trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt ha) (sqrt_nonneg _))

def hardyCost (l L G : ℝ) := (√(profileCost l L G) + √(profileCost l L G))^2

theorem uniform_hardy {F : ℝ → Configuration N → ℝ} {u : Velocity → ℝ}
    (hl : 0 < l) (hL : 0 < L) (hf : GaussianProfile l L f)
    (hc : ContDiff ℝ 1 f) (hb : FluxBounds f G H) (hn : 0 < N)
    (hF : IsWeakKacSolution F) (h₀ : F 0 =ᵐ[volume] tensorDensity f)
    {t : ℝ} (ht : 0 ≤ t) (hg : g =ᵐ[volume] oneVelocity hn (F t))
    (hs : ContDiff ℝ ∞ g) (hi : Integrable g) (hp : ∀ v, 0 ≤ g v)
    (hu : GaussianProfile l L u) (hd : ContDiff ℝ ∞ u) (hw : FluxBounds u G H) :
    Hardy (g+u) (hardyCost l L G) := by
  have hh := uniform_particle hl hL hf hc hb hn hF h₀ ht
  exact hardy_sum hl hL hu hw hd hs hi hp (sqrt_nonneg _)
    (fisher_first hn hh (hF.integrable ht) hg)

end FengWangKac.Sharp.Cross
