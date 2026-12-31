import FengWangKac.BoltzmannHSLFill
import FengWangKac.BoltzmannHSLDuhamel

/-! # One expanding step for the hard-sphere equation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HSL

variable {v w x y z p h d v₀ y₀ x₀ : Velocity} {e σ : Direction} {f g ψ : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {A B C D E K L M R T a b c m r s t δ ε ρ τ η : ℝ}


theorem scaled_mark (hy : ‖y₀‖ ≤ B) (hm : 0 ≤ m) (hf : ∀ x, 0 ≤ f x)
    (hl : ∀ᵐ v, ‖v-y₀‖ ≤ R → m ≤ f v) :
    Piece (fun v => m * mark y₀ R v) (B+R) ∧
      (fun v => m * mark y₀ R v) ≤ᵐ[volume] f := by
  refine ⟨(mark_piece hy R).scale hm,?_⟩
  filter_upwards [hl] with v hv
  by_cases h : v ∈ closedBall y₀ R
  · rw [mark,indicator_of_mem h,mul_one]
    exact hv (by simpa [dist_eq_norm] using h)
  rw [mark,indicator_of_notMem h,mul_zero]
  exact hf v

def stepFactor (K ρ : ℝ) := min (1/4) (min (exp (-K)) (cost K * spreadFactor ρ))

theorem stepFactor_mem (hk : 0 ≤ K) (hρ : 0 < ρ) :
    stepFactor K ρ ∈ Ioc (0:ℝ) (1/4) := by
  have hc := cost_pos hk
  have hg := spreadFactor_pos hρ
  unfold stepFactor
  exact ⟨by positivity,min_le_left _ _⟩

theorem step_inner (hk : 0 ≤ K) (hρ : 0 < ρ) (hm : m ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) (1/32)) :
    stepFactor K ρ * m^2 * ε^6 ≤ exp (-K) * m := by
  have hm' := hm.1
  have he' := he.1
  have hh := (stepFactor_mem hk hρ).1
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ he'.le (by linarith [he.2]))).trans ?_
  exact mul_le_mul ((min_le_right _ _).trans (min_le_left _ _))
    (by nlinarith [hm.2]) (sq_nonneg _) (exp_pos _).le

theorem step_outer (hk : 0 ≤ K) (hρ : 0 < ρ)
    (he : ε ∈ Ioc (0:ℝ) (1/32)) (m : ℝ) :
    stepFactor K ρ * m^2 * ε^6 ≤ ε * cost K * (m*m*(spreadFactor ρ * ε^4)) := by
  have hc := cost_pos hk
  have hg := spreadFactor_pos hρ
  have he' := he.1
  rw [show ε * cost K * (m*m*(spreadFactor ρ * ε^4)) =
    cost K * spreadFactor ρ * m^2 * ε^5 by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _))
    (pow_le_pow_of_le_one he'.le (by linarith [he.2]) (by decide))
    (by positivity) (by positivity)

/-- Expansion through the gain in the outer annulus, together with persistence in
the already covered region. -/
theorem Window.step (hu : Window u T C a E) (hs : 0 ≤ s) (ht : s+ε ≤ T)
    (hy : ‖y₀‖ ≤ B) (hρ : 0 < ρ) (hr : ρ ≤ R) (hk : 0 ≤ K)
    (hc : (2*(B+R)+√E)*ε ≤ K) (hm : m ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) (1/32))
    (hl : ∀ᵐ v, ‖v-y₀‖ ≤ R → m ≤ u s v) :
    ∀ᵐ v, ‖v-y₀‖ ≤ Spread.outer (2*ε) R →
      stepFactor K ρ * m^2 * ε^6 ≤ u (s+ε) v := by
  have hB := (norm_nonneg _).trans hy
  have hR := hρ.trans_le hr
  have he' := he.1
  have hst : s ≤ s+ε := le_add_of_nonneg_right he'.le
  obtain ⟨hp,hp'⟩ := scaled_mark hy hm.1.le (hu.nonneg ⟨hs,hst.trans ht⟩) hl
  have ht' : s+ε-s = ε := by ring
  have hw := hu.kick hs hst ht hp hp (by positivity) hp' hp' hk (by rwa [ht'])
  rw [ht'] at hw
  filter_upwards [hu.persist,hw,hl] with v hpv hwv hlv hv
  by_cases hin : ‖v-y₀‖ ≤ R
  · have hv' : ‖v‖ ≤ B+R := by
      have h : ‖v‖ ≤ ‖v-y₀‖ + ‖y₀‖ := by simpa using norm_add_le (v-y₀) y₀
      linarith
    refine (step_inner hk hρ hm he).trans
      ((mul_le_mul_of_nonneg_left (hlv hin) (exp_pos _).le).trans (hpv s (s+ε) K hs hst ht ?_))
    rw [ht']
    exact (mul_le_mul_of_nonneg_right (add_le_add (by linarith) le_rfl) he'.le).trans hc
  have hw' := shell_gain hy hρ hr he' he.2 (lt_of_not_ge hin).le
    (hv.trans (outer_antitone hR.le he'))
  have hm' := hm.1
  have hh := cost_pos hk
  rw [gain_scale] at hwv
  exact (step_outer hk hρ he m).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (by positivity))
      (by positivity)).trans hwv)

end HSL
end FengWangKac.Boltzmann
