import FengWangKac.BoltzmannHSUcAverage

/-! # An angular modulus from the finite first moment -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

structure FirstMoment (b : Angular) : Prop where
  folded : b.Folded
  first : Integrable (fun s => s) (angleMeasure b)

theorem firstMoment (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) : FirstMoment b :=
  ⟨hb.folded,by simpa only [Real.rpow_one] using hb.moment hν⟩

def moment (b : Angular) := ∫ s, s ∂angleMeasure b

def modulus (b : Angular) (δ : ℝ) := ∫ s, min s δ ∂angleMeasure b

theorem FirstMoment.nonneg (hb : FirstMoment b) : 0 ≤ moment b :=
  integral_nonneg_of_ae ((angleMeasure_range hb.folded).mono fun _ hs => hs.1.le)

theorem FirstMoment.modulus_nonneg (hb : FirstMoment b) (hδ : 0 ≤ δ) : 0 ≤ modulus b δ :=
  integral_nonneg_of_ae ((angleMeasure_range hb.folded).mono fun _ hs => le_min hs.1.le hδ)

theorem FirstMoment.majorant (hb : FirstMoment b) (hδ : 0 ≤ δ) :
    ∀ᵐ s ∂angleMeasure b, ‖min s δ‖ ≤ s := by
  filter_upwards [angleMeasure_range hb.folded] with s hs
  rw [Real.norm_of_nonneg (le_min hs.1.le hδ)]
  exact min_le_left _ _

theorem FirstMoment.integrable (hb : FirstMoment b) (hδ : 0 ≤ δ) :
    Integrable (fun s => min s δ) (angleMeasure b) :=
  hb.first.mono' (by fun_prop) (hb.majorant hδ)

theorem FirstMoment.vanish (hb : FirstMoment b) :
    Tendsto (modulus b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (modulus b) (𝓝[>] (0:ℝ)) (𝓝 (∫ _s, (0:ℝ) ∂angleMeasure b)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := fun δ s => min s δ)
      (fun s => s) (Eventually.of_forall fun _ => by fun_prop) _ hb.first
    · filter_upwards [angleMeasure_range hb.folded] with s hs
      have he := (tendsto_const_nhds (x := s)).min
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun δ => δ) (𝓝[>] (0:ℝ)) (𝓝 0))
      simpa only [min_eq_right hs.1.le] using he
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hb.majorant (le_of_lt hδ)
  simpa using hi

def averaged (b : Angular) (γ M C a B R δ : ℝ) :=
  (2*B*M*moment b + 68*M^2*modulus b δ) * bulk γ +
    4*M*moment b*(partnerRate C a γ * (R^2*B + exp (-(a/2)*R^2)))

theorem FirstMoment.average (hb : FirstMoment b) (hδ : 0 ≤ δ)
    (γ M C a B R : ℝ) :
    Expected (angleMeasure b) (radialBound γ M C a B R δ) (averaged b γ M C a B R δ) := by
  have hi := hb.first.const_mul (2*B*M)
  have hj := (hb.integrable hδ).const_mul (68*M^2)
  have hk := hb.first.const_mul (4*M)
  let W := partnerRate C a γ * (R^2*B + exp (-(a/2)*R^2))
  refine ⟨((hi.add'' hj).mul_const (bulk γ)).add (hk.mul_const W),?_⟩
  unfold radialBound averaged moment modulus
  rw [integral_add ((hi.add'' hj).mul_const _) (hk.mul_const _),
    integral_mul_const,integral_mul_const,integral_add hi hj,
    integral_const_mul,integral_const_mul,integral_const_mul]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
