import FengWangKac.BoltzmannAppendixFixedTail
import FengWangKac.BoltzmannAppendixWeightMass

/-! # Uniform initial height and mass at a prescribed Gaussian exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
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
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def Ready (s M : ℝ) (f : Velocity → ℝ) : Prop :=
  (∀ v, profile s f v ≤ M) ∧ weightedMass s f ≤ M ∧
    ∃ c > 0, ∀ v, c * tail 8 v ≤ profile s f v

theorem fixed_ready (hf : Datum f C a L) (hs : 0 < s) (ha : s < a) :
    ∃ M > 0, ∀ δ ∈ Ioc (0:ℝ) 1, Ready s M (approximation f s δ) := by
  let K := max (C * polynomialPrice (a-s) 8) (tailScale s)
  have hk : 0 < K := (tailScale_pos hs.le).trans_le (le_max_right _ _)
  obtain ⟨C',L',hd⟩ := fixed_initial_datum hf hs ha.le
  refine ⟨max K (K * ∫ v, tail 8 v),hk.trans_le (le_max_left _ _),fun δ he => ?_⟩
  have hδ := Ioc_subset_Icc_self he
  have hu (v) : profile s (approximation f s δ) v ≤ K * tail 8 v := by
    rw [approximation,profile_mix,profile_tail]
    exact mix_upper hδ ((profile_decay hf (by linarith : s ≤ a-(a-s)) (sub_pos.mpr ha) 8 v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (tail_pos _ _).le))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (tail_pos _ _).le)
  refine ⟨fun v => (hu v).trans ((mul_le_of_le_one_right hk.le (tail_one _ _)).trans
    (le_max_left _ _)),?_,δ*tailScale s,mul_pos he.1 (tailScale_pos hs.le),fun v => ?_⟩
  · have hc := hd δ hδ
    have hi := (tail_int (show 4 ≤ 8 by decide)).const_mul K
    have hj : Integrable (profile s (approximation f s δ)) := by
      refine hi.mono' (profile_continuous s hc.smooth.continuous).aestronglyMeasurable
        (ae_of_all _ fun v => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ profile s (approximation f s δ) v from
        mul_nonneg (exp_pos _).le (hc.density.pos v).le)]
      exact hu v
    have hi' := integral_mono hj hi hu
    rw [integral_const_mul] at hi'
    exact hi'.trans (le_max_right _ _)
  rw [approximation,profile_mix,profile_tail,mix,mul_assoc]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he.2)
    (mul_nonneg (exp_pos _).le (hf.density.pos v).le))

end Regularized
end Appendix

end FengWangKac.Boltzmann
