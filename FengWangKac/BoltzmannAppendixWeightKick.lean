import FengWangKac.BoltzmannAppendixWeightReversal

/-! # Averaging out the transverse linear term in the Gaussian test -/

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

def massPrice (s : ℝ) := 2*√s + 6*s

theorem massPrice_nonneg (hs : 0 ≤ s) : 0 ≤ massPrice s := by unfold massPrice; positivity

theorem kick_residual (hs : 0 ≤ s) (ht : FoldAngle θ) (w : Velocity) (x : Spin) :
    gauss s (w-kick θ x) - gauss s w + fderiv ℝ (gauss s) w (sideways θ x) ≤
      massPrice s * sin θ^2 * spinWeight x := by
  have he := (abs_le.mp (gauss_taylor hs w (-kick θ x))).2
  rw [← sub_eq_add_neg,map_neg,norm_neg] at he
  have hk := pow_le_pow_left₀ (norm_nonneg _) (ht.kick_le x) 2
  rw [mul_pow,sq_abs] at hk
  have hu : ‖kick θ x‖^2 ≤ sin θ^2 * spinWeight x :=
    hk.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))
  have hd := ((fderiv ℝ (gauss s) w).le_opNorm (kick θ x - sideways θ x)).trans
    (mul_le_mul (gauss_first hs w) ((ht.radial_bound x).trans
      (mul_le_mul_of_nonneg_left (spinWeight_abs x) (sq_nonneg _))) (norm_nonneg _)
      (by positivity))
  rw [map_sub,Real.norm_eq_abs] at hd
  unfold massPrice
  linarith only [he,(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hu hs]

def transverseTest (s : ℝ) (h : Velocity → ℝ) (v : Velocity) (θ : ℝ) (x : Spin) :=
  fderiv ℝ (gauss s) (partner v x) (sideways θ x) * (h v * h (partner v x))

theorem transverse_average (hh : Input h K) (hs : 0 ≤ s) (hγ : VerySoft γ)
    (ht : FoldAngle θ) (v : Velocity) :
    Integrable (transverseTest s h v θ) (spinLaw γ) ∧
    (∫ x, transverseTest s h v θ x ∂spinLaw γ) = 0 := by
  have hc : Continuous (transverseTest s h v θ) := by
    have hm := hh.continuous
    have hd := (gauss_smooth s).continuous_fderiv (by norm_num)
    unfold transverseTest sideways spinTangent
    fun_prop
  constructor
  · have hm := (hh.moment hγ v).integrable.const_mul (2*√s*h v)
    refine hm.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [transverseTest,norm_mul,Real.norm_of_nonneg (mul_nonneg (hh.nonneg v) (hh.nonneg _))]
    have hv := ((fderiv ℝ (gauss s) (partner v x)).le_opNorm (sideways θ x)).trans
      (mul_le_mul (gauss_first hs _) ((ht.sideways_bound x).trans (spinWeight_abs x))
        (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_right hv (mul_nonneg (hh.nonneg _) (hh.nonneg _))).trans_eq
      (by ring)
  obtain ⟨T,hT,h₁,h₂⟩ := transverse_flip γ
  have he := integral_preserving hT hc.aestronglyMeasurable
  have hf (x) : transverseTest s h v θ (T x) = -transverseTest s h v θ x := by
    simp only [transverseTest,sideways,h₁,h₂,smul_neg,map_neg,neg_mul]
  simp only [hf,integral_neg] at he
  linarith only [he]

end Regularized
end Appendix

end FengWangKac.Boltzmann
