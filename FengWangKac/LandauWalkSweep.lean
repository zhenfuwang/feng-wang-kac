import FengWangKac.LandauWalkKernel

/-! # Propagation of the value interval and all jet norms by the jump average -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}

def sweep (𝓜 : Model R) (δ : ℝ) (f : Velocity → ℝ) :=
  mix (fun i => mean 𝓜.law (sample (𝓜.field i) δ f))

theorem sweep_smooth (𝓜 : Model R) (δ : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sweep 𝓜 δ f) :=
  mix_smooth fun i => (sample_family (𝓜.regular i) hf δ).mean_smooth _

theorem sweep_data (𝓜 : Model R) (δ : ℝ) (hf : Data R B f) :
    Data R B (sweep 𝓜 δ f) where
  smooth := sweep_smooth 𝓜 δ hf.smooth
  range x := mix_interval fun i => (sample_family (𝓜.regular i) hf.smooth δ).interval
    𝓜.law (fun w _ => sample_interval hf _ δ w x)
  support := by
    intro x hx
    have he (i w) : sample (𝓜.field i) δ f w x = 0 :=
      hf.support.center (𝓜.stationary i) (amplitude δ f w) w x hx
    simp [sweep,mix,mean,he]

theorem sweep_bound (𝓜 : Model R) (n : ℕ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Velocity → ℝ) (δ M : ℝ), Data R B f → 0 ≤ δ → δ*B ≤ 1 →
      (∀ y, ‖bundle n f y‖ ≤ M) → ∀ x, ‖bundle n (sweep 𝓜 δ f) x‖ ≤ (1+C*δ)*M := by
  choose c hc h using fun i => stability (𝓜.regular i) (𝓜.stationary i) n
  let L := ∑ i, c i
  have hl : 0 < L := Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty
  refine ⟨L*B,by positivity,?_⟩
  intro f δ M hf hd hs hm x
  have hM := (norm_nonneg _).trans (hm x)
  refine mix_bound (fun i => (sample_family (𝓜.regular i) hf.smooth δ).mean_smooth 𝓜.law) ?_
  intro i
  apply (sample_family (𝓜.regular i) hf.smooth δ).mean_bound
  intro w hw
  refine (h i f M hf.smooth hm _ w x (amp_small hf hd hs w) hw).trans ?_
  have hi : c i ≤ L :=
    Finset.single_le_sum (f := c) (fun j _ => (hc j).le) (Finset.mem_univ i)
  rw [amp_sq hf hd,mul_right_comm L B δ,mul_assoc L]
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (mul_le_mul hi (mul_le_mul_of_nonneg_left (hf.range w).2 hd)
      (mul_nonneg hd (hf.nonneg w)) hl.le) _) hM

end Walk

end Landau

end FengWangKac
