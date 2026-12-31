import FengWangKac.BoltzmannHSEccAll

/-! # Double cone averages of signed integrable data -/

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

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Signal
theorem blend_prod (hf : Signal f) (hr : 0 < r) (hs : 0 < s) (x : Velocity) :
    Integrable (fun p : Pair => cone s p.1 * (cone r (p.2-(x+p.1))*f p.2))
      (volume.prod volume) := by
  have hc := (probe_cone hr).cont
  have hd := (probe_cone hs).cont
  have hm := hf.measurable
  refine ((cone_integrable hs).mul_prod hf.integrable.abs).mono' (((hd.measurable.comp
    measurable_fst).mul ((hc.measurable.comp (measurable_snd.sub
    (measurable_const.add measurable_fst))).mul (hm.comp measurable_snd))).aestronglyMeasurable) ?_
  refine ae_of_all _ fun p => ?_
  have h₁ := (cone_mem hs p.1).1
  have h₂ := (cone_mem hr (p.2-(x+p.1))).1
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (cone_mem hr _).2) h₁

theorem blend_int (hf : Signal f) (hr : 0 < r) (hs : 0 < s) (x : Velocity) :
    Integrable (fun y => cone s y * sample (cone r) f (x+y)) := by
  simp only [sample,← integral_const_mul]
  exact (blend_prod hf hr hs x).integral_prod_left

theorem blend_comm (hf : Signal f) (hr : 0 < r) (hs : 0 < s) (x : Velocity) :
    blend r s f x = blend s r f x := by
  simp only [blend,sample,← integral_const_mul]
  rw [integral_integral_swap (blend_prod hf hr hs x)]
  conv_rhs => rw [integral_integral_swap (blend_prod hf hs hr x)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [← integral_sub_left_eq_self (fun y => cone s y*(cone r (v-(x+y))*f v)) volume (v-x)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [show v-(x+(v-x-y)) = y by abel,show v-(x+y) = v-x-y by abel]
  ring

end Signal
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
