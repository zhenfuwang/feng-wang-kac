import FengWangKac.BoltzmannSpreadSeedPoint

/-! # Uniform gain on the ball of radius two from convergence in total variation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Spread
open LongTime Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {z y : Velocity} {U : Frame} {X₀ : Spin} {κ η d₀ ρ : ℝ} {j₀ k₀ : ℕ}

theorem compact_floor (hg : Floor g c A) :
    ∃ m > 0, ∀ z, ‖z‖ ≤ 3 → 2*m ≤ g z := by
  have hc := hg.amplitude
  have ha := hg.exponent
  refine ⟨c * exp (-A*3^2) / 2,by positivity,fun z hz => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine le_trans ?_ (hg.lower z)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (neg_nonpos.mpr ha.le))) hc.le

theorem seed_gain (hf : LogSlice f c C a A L) (hg : Stationary g d₀ M l D)
    (hγ : VerySoft γ) (hm : 0 < m) (hp : ∀ z, ‖z‖ ≤ 3 → 2*m ≤ g z)
    (hv : ‖v‖ ≤ 2) (hd : 0 ≤ d) (hl : d ≤ m/4)
    (he : velocityL1 f g ≤ π*m/48) :
    Gain γ f v d (1/4) (π*m^2/3) := by
  intro s hs
  obtain ⟨hs₀,hs₁⟩ := zone_angles le_rfl hs
  obtain ⟨h₁,h₂⟩ := post_input γ v hs₁ hs₀
    (hf.continuous.measurable.sub hg.measurable).abs
    (hf.density.integrable.sub hg.density.integrable).abs (fun _ => abs_nonneg _)
  have ha := h₁.add h₂
  obtain ⟨hw,hw'⟩ := window_integral γ 0 zero_le_one
  have hi := retained_int (background hf) hγ v hd hs₁
  have hn := integral_mono (hw.mul_const (m^2/2)) (hi.add (ha.integrable.const_mul m))
    (seed_point (background hf) hγ hm.le hp hv hl s)
  simp only [Pi.add_apply] at hn
  rw [integral_mul_const,hw',integral_add hi (ha.integrable.const_mul _),integral_const_mul] at hn
  unfold velocityL1 at he
  linarith only [hn,mul_le_mul_of_nonneg_left ha.le hm.le,mul_le_mul_of_nonneg_left he hm.le]

end Spread

end FengWangKac.Boltzmann
