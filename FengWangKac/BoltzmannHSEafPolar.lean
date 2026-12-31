import FengWangKac.BoltzmannHSEaeCap
import FengWangKac.BoltzmannHSLxChord
import FengWangKac.BoltzmannNearTurn

/-! # Angular cutoffs and polar integration at arbitrary axes -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

def bend (e σ : Direction) := arccos (dot e σ)

theorem bend_nn (e σ : Direction) : 0 ≤ bend e σ := arccos_nonneg _

theorem bend_mem (hb : b.Folded) (h : b (dot e σ) ≠ 0) :
    bend e σ ∈ Ioc (0:ℝ) (π/2) :=
  ⟨arccos_pos.mpr (hb _ h).2,arccos_le_pi_div_two.mpr (hb _ h).1⟩

@[fun_prop] theorem bend_meas (e : Direction) : Measurable (bend e) :=
  measurable_arccos.comp (measurable_dot e)

theorem bend_shift (p : Pair) (σ : Direction) :
    ‖shift p σ‖ ≤ speed p/2 * bend (incoming p) σ := by
  rw [shift,norm_smul,Real.norm_of_nonneg (div_nonneg (speed_nonneg _) two_pos.le),
    norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (Fisher.Weighted.chord_le_angle _ _)
    (div_nonneg (speed_nonneg _) two_pos.le)

def core (e : Direction) (s : ℝ) := {σ | bend e σ ≤ s}

theorem core_meas (e : Direction) (s : ℝ) : MeasurableSet (core e s) :=
  measurableSet_le (bend_meas _) measurable_const

theorem bend_integral (b : Angular) (e : Direction) {q : ℝ → ℝ} (hq : Measurable q) :
    (∫ σ, b (dot e σ) * q (bend e σ) ∂surface) = ∫ t, q t ∂angleMeasure b := by
  have hm : Measurable (fun θ => b (cos θ)) := b.measurable.comp measurable_cos
  rw [angleMeasure,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← polar_map e]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (b.nonneg _)]
  rw [integral_map (show Measurable (fun d => arccos (dot e d)) from bend_meas e).aemeasurable (hm.mul hq).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with σ
  rw [bend,cos_arccos (abs_le.mp (abs_dot e σ)).1 (abs_le.mp (abs_dot e σ)).2]

theorem bend_formula (hb : PowerAngles b β ν₀ (π/2) l D) (e : Direction)
    {q : ℝ → ℝ} (hq : Measurable q) :
    (∫ σ, b (dot e σ) * q (bend e σ) ∂surface) =
      ∫ t in Ioc (0:ℝ) (π/2), β t * q t := by
  rw [bend_integral b e hq,← setIntegral_eq_integral_of_ae_compl_eq_zero
    (s := Ioc (0:ℝ) (π/2)) ((angleMeasure_range hb.folded).mono fun _ hx h => (h hx).elim),
    hb.marginal,integral_withDensity_eq_integral_toReal_smul hb.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [smul_eq_mul,ENNReal.toReal_ofReal
    ((mul_nonneg hb.lower_pos.le (Real.rpow_nonneg ht.1.le _)).trans (hb.lower t ht))]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
