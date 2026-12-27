import FengWangKac.BoltzmannLogAngularFlux

/-! # Finite angular moments above the singularity exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

def powerWeight (b : Angular) (s c : ℝ) := b c * (arccos c)^s

def angleMoment (b : Angular) (s : ℝ) := ∫ σ, powerWeight b s (dot pole σ) ∂surface

theorem powerWeight_nonneg (b : Angular) (s c : ℝ) : 0 ≤ powerWeight b s c :=
  mul_nonneg (b.nonneg _) (Real.rpow_nonneg (arccos_nonneg _) _)

theorem angleMoment_nonneg (b : Angular) (s : ℝ) : 0 ≤ angleMoment b s :=
  integral_nonneg fun _ => powerWeight_nonneg _ _ _

theorem angleMoment_eq (b : Angular) (s : ℝ) (e : Direction) :
    (∫ σ, powerWeight b s (dot e σ) ∂surface) = angleMoment b s :=
  angular_integral _ _ _

namespace PowerAngles

theorem moment (hb : PowerAngles b β ν₀ θ c C) (hs : ν₀ < s) :
    Integrable (fun t => t^s) (angleMeasure b) := by
  have ht := hb.angle.1
  have hm : Measurable (fun t : ℝ => t^s) := by fun_prop
  rw [← integrableOn_univ,← union_compl_self (Ioc 0 θ),integrableOn_union]
  constructor
  · rw [IntegrableOn,hb.marginal,integrable_withDensity_iff_integrable_smul'
      hb.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hi : IntegrableOn (fun t => t^(-1-ν₀+s)) (Ioc 0 θ) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by linarith)
    simp only [smul_eq_mul]
    refine (hi.const_mul C).mono'
      ((hb.measurable.ennreal_ofReal.ennreal_toReal.mul hm).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t h
    have hp := (mul_pos hb.lower_pos (Real.rpow_pos_of_pos h.1 _)).trans_le (hb.lower t h)
    rw [ENNReal.toReal_ofReal hp.le,Real.norm_of_nonneg
      (mul_nonneg hp.le (Real.rpow_nonneg h.1.le _)),Real.rpow_add h.1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb.upper t h) (Real.rpow_nonneg h.1.le _)
  haveI := angular_far_finite hb.folded (ρ := angleMeasure b) le_rfl hb.angle
  refine (integrable_const ((π/2)^s)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (angleMeasure_range hb.folded)] with t h
  rw [Real.norm_of_nonneg (Real.rpow_nonneg h.1.le _)]
  exact Real.rpow_le_rpow h.1.le h.2 (hb.exponent.1.trans hs).le

theorem power_integrable (hb : PowerAngles b β ν₀ θ c C) (hs : ν₀ < s) (e : Direction) :
    Integrable (fun σ => powerWeight b s (dot e σ)) surface := by
  refine angular_integrable (b := powerWeight b s) pole e ?_
  have hm : Measurable (fun σ => powerWeight b s (dot pole σ)) :=
    (b.measurable.comp (measurable_dot _)).mul
      ((measurable_arccos.comp (measurable_dot _)).pow_const s)
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun σ => powerWeight_nonneg b s (dot pole σ))).mpr ?_⟩
  have hn := (angleMeasure_range hb.folded).mono (fun t ht => Real.rpow_nonneg ht.1.le s)
  have hi := (hasFiniteIntegral_iff_ofReal hn).mp (hb.moment hs).hasFiniteIntegral
  rw [angleMeasure_lintegral b (by fun_prop)] at hi
  simpa only [powerWeight,ENNReal.ofReal_mul (b.nonneg _)] using hi

end PowerAngles

end FengWangKac.Boltzmann
