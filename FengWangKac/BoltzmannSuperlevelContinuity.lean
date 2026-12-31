import FengWangKac.BoltzmannSuperlevelDual

/-! # Continuity of the integrated excess along positive moving thresholds -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

theorem size_le (hf : Density f) (hM : 0 < M) :
    size M f ≤ M⁻¹ := by
  rw [← one_div,le_div_iff₀' hM,size,← integral_const_mul,← hf.mass]
  exact integral_mono ((gate_int hf hM).const_mul M) hf.integrable (gate_low hf M)

theorem jump (hf : Density f) (hg : Density g) (hr : 0 < r) (hm : r ≤ M) (hl : r ≤ L) :
    tail M f - tail L g ≤ velocityL1 f g + |L-M| * r⁻¹ := by
  have hM := hr.trans_le hm
  have hL := hr.trans_le hl
  have h₁ := linear_exact hf hM
  have h₂ := linear_upper hf hg hM hL
  have h₃ : applyGate M f f - applyGate M f g ≤ velocityL1 f g := by
    unfold applyGate velocityL1
    have hi := apply_int M hf.measurable hf.integrable
    have hj := apply_int M hf.measurable hg.integrable
    rw [← integral_sub hi hj]
    refine integral_mono (hi.sub hj) (hf.integrable.sub hg.integrable).abs (fun v => ?_)
    change gate M f v * f v - gate M f v * g v ≤ |f v-g v|
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (gate_mem _ _ _).1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (gate_mem _ _ _).2)
  have h₄ := mul_le_mul (le_abs_self (L-M))
    ((size_le hf hM).trans (one_div_le_one_div_of_le hr hm |> (fun h => by simpa using h)))
    (size_nn M f) (abs_nonneg _)
  linarith only [h₁,h₂,h₃,h₄]

theorem continuity (hl : S.Limit φ u) (hs : 0 ≤ s) (hr : 0 < r)
    (hZ : ContinuousOn Z (Icc s T)) (hz : ∀ t ∈ Icc s T, r ≤ Z t) :
    ContinuousOn (fun t => tail (Z t) (u t)) (Icc s T) := by
  intro t ht
  have ht' := hs.trans ht.1
  have hh : Tendsto (fun y => S.modulus * |y-t| + |Z t-Z y| * r⁻¹)
      (𝓝[Icc s T] t) (𝓝 0) := by
    have hu : Tendsto (fun y => y) (𝓝[Icc s T] t) (𝓝 t) := nhdsWithin_le_nhds
    have ht₀ : Tendsto Z (𝓝[Icc s T] t) (𝓝 (Z t)) := hZ t ht
    simpa using ((hu.sub_const t).abs.const_mul S.modulus).add
      ((ht₀.const_sub (Z t)).abs.mul_const r⁻¹)
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq,abs_le]
  have hy' := hs.trans hy.1
  have h₁ := jump (hl.density _ hy') (hl.density _ ht') hr (hz _ hy) (hz _ ht)
  have h₂ := jump (hl.density _ ht') (hl.density _ hy') hr (hz _ ht) (hz _ hy)
  rw [velocityL1_comm,abs_sub_comm (Z y)] at h₂
  have h₃ := hl.lipschitz hy' ht'
  constructor <;> linarith only [h₁,h₂,h₃]

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
