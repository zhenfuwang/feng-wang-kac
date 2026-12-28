import FengWangKac.BoltzmannAppendixFixedWindow

/-! # Short-time propagation of prescribed Gaussian exponents through the noncutoff limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

open Regularized

/-- The lower exponent is unchanged. The upper exponent may be chosen
arbitrarily close to the initial one, at the expense of the lifespan. -/
theorem fixed_reference (hf : Datum f C a L) (hg : TwoGaussians f c C a A)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hs : 0 < s) (ha : s < a) (hT : 0 < T) :
    ∃ τ ∈ Ioc 0 T, ∃ u c' K M, u 0 = f ∧ LogSolution b γ u τ c' K s A M ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) := by
  obtain ⟨τ,hτ,c',K,ho⟩ := fixed_gaussians b hγ hf hg hs ha hT
  obtain ⟨M,hw⟩ := ho.windows hb hγ hf hτ.1.le hs ha.le
  have hd := half_pos (one_pos : (0:ℝ) < 1)
  choose flows hi hr using (fun n =>
    hw _ (stepSize_range zero_lt_one n).1 _ (stepSize_range hd n))
  have hk := tilt_limit b (π/2) γ hb.exponent.1 (fun n => (stepSize_range zero_lt_one n).1)
    (stepSize_limit 1)
  obtain ⟨φ,hφ,u,h⟩ := extract_flow (stops := fun _ => τ) hr hk hb.folded hγ
  have hw' := fun n => hr (φ n)
  have hu : LogSolution b γ u τ c' K s A M :=
    h.solution tendsto_const_nhds hw' (hk.subseq hφ) hb.folded hγ
  have hi' (v) : Tendsto (fun n => flows n 0 v) atTop (𝓝 (f v)) := by
    simp_rw [hi]
    exact fixed_initial_limit s (1/2) f v
  have he := h.initial hw' (fun v => (hi' v).comp hφ.tendsto_atTop)
  refine ⟨τ,hτ,u,c',K,M,he,hu,fun t ht => ?_,fun q hq hj _ ht =>
    compare_regular hj hu hb.folded hγ (hq.trans he.symm) ht⟩
  rw [← he]
  exact LongTime.moments hu hb.folded hγ ht

end Appendix

end FengWangKac.Boltzmann
