import FengWangKac.BoltzmannHSEabScheme
import FengWangKac.BoltzmannHSLrFatou

/-! # Lower semicontinuity of singular weights along vanishing angular perturbations -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

def halfWeight (x : Velocity) (α : ℝ) (v : Velocity) := √(‖v-x‖^(-α))

theorem halfWeight_scaled (x : Velocity) (α : ℝ) (G : Velocity → Velocity) (v : Velocity) :
    ‖(halfWeight x α • G) v‖^2 = weightedGradient G x α v := by
  change ‖halfWeight x α v • G v‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,halfWeight,
    Real.sq_sqrt (Real.rpow_nonneg (norm_nonneg _) _),mul_comm]
  rfl

theorem weighted_pos (x : Velocity) (α : ℝ) (G : Velocity → Velocity) (v : Velocity) :
    0 ≤ weightedGradient G x α v := (halfWeight_scaled x α G v) ▸ sq_nonneg _

theorem varying_weight (x : Velocity) (α : ℝ) :
    Varying volume (fun _ => halfWeight x α) (halfWeight x α) := by
  have hm : Measurable (halfWeight x α) := by unfold halfWeight; fun_prop
  exact ⟨fun _ => hm,hm,ae_of_all _ fun _ => tendsto_const_nhds⟩

theorem Scheme.Limit.gradient_weight {G : Velocity → Velocity}
    (h : S.Limit φ u) (ht : 0 ≤ t) (hg : SobolevSlice (u t) G)
    (hK : 0 ≤ K)
    (hh : ∃ᶠ n in atTop, Expected volume (weightedGradient (S.gradients φ t n) x α) K) :
    Expected volume (weightedGradient G x α) K := by
  have hm : Measurable (weightedGradient G x α) := by
    have := hg.measurable
    unfold weightedGradient
    fun_prop
  let L := (atTop : Filter ℕ) ⊓ principal
    {n | Expected volume (weightedGradient (S.gradients φ t n) x α) K}
  haveI : L.NeBot := frequently_iff_neBot.mp hh
  let 𝒰 := Ultrafilter.of L
  have hu : (𝒰 : Filter ℕ) ≤ atTop := (Ultrafilter.of_le L).trans inf_le_left
  have hv : (𝒰 : Filter ℕ) ≤ principal
      {n | Expected volume (weightedGradient (S.gradients φ t n) x α) K} :=
    (Ultrafilter.of_le L).trans inf_le_right
  have hp (v : Velocity) : |halfWeight x α v| ≤ halfWeight x α v :=
    (abs_of_nonneg (Real.sqrt_nonneg _)).le
  have hr := (h.weak_gradient ht hg hu).reduce_scale hu
    (varying_weight x α) (varying_weight x α) (fun _ => hp) hp
  refine expected_extended hm (weighted_pos x α G) hK ?_
  rw [show (∫⁻ v, ENNReal.ofReal (weightedGradient G x α v)) =
      squareIntegral volume (halfWeight x α • G) by simp only [squareIntegral,halfWeight_scaled]]
  apply hr.lower
  filter_upwards [le_principal_iff.mp hv] with n hn
  simp only [squareIntegral,halfWeight_scaled]
  exact extended_expected (weighted_pos _ _ _) hn

theorem Scheme.Limit.mass_weight (h : S.Limit φ u) (ht : 0 ≤ t)
    (hi : ∀ n, Integrable (weightedMass (S.path (φ n) t) x α))
    (hh : ∃ᶠ n in atTop, Expected volume (weightedMass (S.path (φ n) t) x α) K) :
    Expected volume (weightedMass (u t) x α) K := by
  refine expected_frequently hi (fun n => ae_of_all _ fun v => mul_nonneg
    ((S.positive _ ht).pos _).le (Real.rpow_nonneg (norm_nonneg _) _)) ?_ (hh.mono fun _ h => h.le)
  filter_upwards [h.pointwise t ht] with v hv
  exact hv.mul_const _

end FengWangKac.Boltzmann.Continuation.Viscosity
