import FengWangKac.BoltzmannMaxwellWeakLaw
import FengWangKac.BoltzmannMaxwellWeak
import FengWangKac.BoltzmannGaussianApproximation

/-! # Weak tests and an integrable majorant for cutoff density equations -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}

theorem TwoGaussians.collision_bell (h : TwoGaussians f c C a A) (hf : PositiveDensity f)
    (hw : W.pair.Bounded L) (v : Velocity) :
    ‖Q W f f v‖ ≤ bell (collisionBound C a L) a v := by
  rw [Q,bell,collisionBound,← integral_const_mul,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    (((gaussian_integrable_velocity h.decay).const_mul _).mul_const _) ?_
  filter_upwards with w
  refine (h.pair_generator hf hw (v,w)).trans_eq ?_
  simp only [pairBell,energy,mul_add,exp_add]
  ring

theorem weakRate_density (hf : PositiveDensity f) (hb : b.Cutoff) (hψ : TestBound ψ K) :
    weakRate b (velocityLaw f) ψ = ∫ v, ψ v * Q (full b 0) f f v := by
  haveI := velocityLaw_prob hf
  rw [weakRate_cutoff hb hψ.smooth.continuous hψ.value]
  let P : UnitTest := ⟨fun v => (K+1)⁻¹ * ψ v,
    measurable_const.mul hψ.smooth.continuous.measurable,fun v => by
      have hp := add_pos_of_nonneg_of_pos hψ.nonneg zero_lt_one
      rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_one]
      exact (hψ.value v).trans (le_add_of_nonneg_right zero_le_one)⟩
  have he := maxwell_weak hb hf P
  change (∫ v, (K+1)⁻¹ * ψ v * Q (full b 0) f f v) = b.mass *
    ((∫ v, (K+1)⁻¹ * ψ v ∂gainLaw b (velocityLaw f) (velocityLaw f)) -
      (∫ v, (K+1)⁻¹ * ψ v ∂velocityLaw f)) at he
  simp only [mul_assoc,integral_const_mul,← mul_sub] at he
  rw [mul_left_comm b.mass] at he
  exact (mul_left_cancel₀ (inv_ne_zero
    (add_pos_of_nonneg_of_pos hψ.nonneg zero_lt_one).ne') he).symm

theorem GaussianCurve.collision_integrable (h : GaussianCurve u T c C a A)
    (hw : W.pair.Bounded L) (hψ : TestBound ψ K) :
    Integrable (fun z : ℝ × Velocity => ψ z.2 * Q W (u z.1) (u z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have ha := (h.bounds _ (left_mem_Icc.mpr h.time)).decay
  have hi : Integrable (bell (collisionBound C a L) a) :=
    (gaussian_integrable_velocity ha).const_mul _
  refine ((hi.const_mul K).comp_snd (volume.restrict (Ioc 0 T))).mono'
    ((hψ.smooth.continuous.measurable.comp measurable_snd).mul
      (measurable_Q W h.measurable)).aestronglyMeasurable ?_
  have hh : ∀ᵐ z : ℝ × Velocity ∂(volume.restrict (Ioc 0 T)).prod volume, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs)
  filter_upwards [hh] with z hz
  rw [norm_mul]
  exact mul_le_mul (hψ.value _) ((h.bounds _ hz).collision_bell (h.density _ hz) hw _)
    (norm_nonneg _) hψ.nonneg

end FengWangKac.Boltzmann
