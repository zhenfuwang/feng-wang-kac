import FengWangKac.BoltzmannPowerWeightDomain

/-! # A supporting functional for every polynomial Fisher information -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable (j₀ : ℕ)

def transport (f : Velocity → ℝ) (v : Velocity) :=
  fderiv ℝ (weight j₀) v ((2:ℝ) • logGradient f v)

def test (f : Velocity → ℝ) (v : Velocity) := (weight j₀) v * potential f v - (transport j₀) f v

def scale (L : ℝ) := (L^2 + 6*L) + (2*(degree j₀))*(2*L+L^2)

theorem principal_bound (hf : Datum f C a L) :
    (GrowthTest j₀) (fun v => (weight j₀) v * potential f v) (L^2 + 6*L) := by
  have ht := potential_test hf
  refine ⟨(weight_continuous j₀).measurable.mul ht.measurable,ht.nonneg,fun v => ?_⟩
  rw [norm_mul,Real.norm_of_nonneg ((weight_pos j₀) v).le]
  exact (mul_le_mul_of_nonneg_left (ht.bound v) ((weight_pos j₀) v).le).trans_eq
    (by unfold envelope; ring)

theorem transport_bound (hf : Datum f C a L) : (GrowthTest j₀) ((transport j₀) f) ((2*(degree j₀))*(2*L+L^2)) :=
  (weight_eval_bound j₀) (information_test hf).vector (information_test hf).nonneg
    (information_test hf).first

theorem test_bound (hf : Datum f C a L) : (GrowthTest j₀) ((test j₀) f) ((scale j₀) L) := by
  have hp := (principal_bound j₀) hf
  have ht := (transport_bound j₀) hf
  refine ⟨hp.measurable.sub ht.measurable,add_nonneg hp.nonneg ht.nonneg,fun v => ?_⟩
  exact (norm_sub_le _ _).trans ((add_le_add (hp.bound v) (ht.bound v)).trans_eq
    (add_mul _ _ _).symm)

theorem test_integral (hf : Datum f C a L) (hg : (Strong j₀) g) :
    (∫ v, (test j₀) f v * g v) = ∫ v, (weight j₀) v * linearization f g v := by
  have hi := hg.scalar ((principal_bound j₀) hf)
  have hj := hg.scalar ((transport_bound j₀) hf)
  have hk : Integrable (fun v => (weight j₀) v * linearization f g v) := hg.tested (information_test hf)
  have he := potential_integral hf hg.domain
  have h₁ (v : Velocity) : (weight j₀) v * potential f v * g v =
      potential f v * ((weight j₀) * g) v := by rw [Pi.mul_apply]; ring
  have h₂ (v : Velocity) : linearization f ((weight j₀) * g) v =
      (weight j₀) v * linearization f g v + (transport j₀) f v * g v := (multiplier j₀) hg.diff v
  simp_rw [h₂] at he
  rw [integral_add hk hj] at he
  unfold test
  simp_rw [sub_mul]
  rw [integral_sub hi hj]
  simp_rw [h₁,he,add_sub_cancel_right]

theorem test_cutoff (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) :
    (∫ v, (test j₀) f v * Q (full b γ) f f v) =
      ∫ x, (weight j₀) (before x).1 * variation γ f x ∂(full b γ).law := by
  rw [(test_integral j₀) hf ((operator_strong j₀) hf hb hc hγ),variation_eq]
  exact ((weighted_action j₀) (information_test hf) hf hb hc hγ).2

theorem weighted_energy_bound (hf : LogSlice f c C a A L) (v : Velocity) :
    ‖(weight j₀) v * energyDensity (amplitude f) v‖ ≤
      L^2/4 * ((envelope j₀) v * bell C a v) := by
  have hp := hf.density.pos v
  have hw := (weight_pos j₀) v
  rw [amplitude_energy hf,Real.norm_of_nonneg (by positivity)]
  have h := mul_le_mul (hf.bounds.upper v) (score_square hf.logControl v)
    (sq_nonneg _) (hp.le.trans (hf.bounds.upper v))
  rw [score_norm] at h
  unfold envelope
  linarith only [mul_le_mul_of_nonneg_left h hw.le]

theorem weighted_energy_int (hf : LogSlice f c C a A L) :
    Integrable (fun v => (weight j₀) v * energyDensity (amplitude f) v) :=
  (((envelope_bell j₀) hf.bounds.decay C).const_mul (L^2/4)).mono'
    ((weight_continuous j₀).aestronglyMeasurable.mul (amplitude_energy_int hf).aestronglyMeasurable)
    (ae_of_all _ ((weighted_energy_bound j₀) hf))

theorem support (hf : Datum f C a L) (hg : Datum g C' a' L') :
    (∫ v, (test j₀) f v * g v) ≤ (info j₀) g := by
  rw [(test_integral j₀) hf ((density_strong j₀) hg),info,← integral_const_mul]
  refine integral_mono (((density_strong j₀) hg).tested (information_test hf))
    (((weighted_energy_int j₀) hg.slice).const_mul _) (fun v => ?_)
  change (weight j₀) v * linearization f g v ≤ 4 * ((weight j₀) v * energyDensity (amplitude g) v)
  rw [mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left (sub_nonneg.mp ?_) ((weight_pos j₀) _).le
  rw [pointwise_gap f hg]
  exact mul_nonneg (hg.density.pos _).le (sq_nonneg _)

theorem contact (hf : Datum f C a L) : (∫ v, (test j₀) f v * f v) = (info j₀) f := by
  rw [(test_integral j₀) hf ((density_strong j₀) hf),info,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [mul_left_comm (4:ℝ)]
  refine congrArg ((weight j₀) v * ·) (Eq.symm (sub_eq_zero.mp ?_))
  rw [pointwise_gap f hf,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
