import FengWangKac.BoltzmannHessianGrowth
import FengWangKac.BoltzmannHessianLimit
import FengWangKac.BoltzmannHSLhCriterion

/-! # A static curvature criterion for the supercritical global problem -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

/-- The growth coefficient K is common to all profiles. The cutoff threshold
may depend on the Gaussian and logarithmic constants. -/
def Static (b : Angular) (γ : ℝ) (hν : 0 < ν₀) (p K : ℝ) : Prop :=
  ∀ c C a A L : ℝ, ∃ ε₀ > 0, ∀ ε, ∀ he : ε ∈ Ioc (0:ℝ) ε₀,
    ∀ f, LogSlice f c C a A L → ContDiff ℝ 2 f →
      Production (tilted b (π/2) hν he.1) γ p f (K*(1 + total p f))

theorem propagate (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hν : ν₀ < 1) (hp : 1 < p') (hp' : p' ≤ 2)
    (hK : 0 ≤ K) (h : Static b γ hb.exponent.1 p' K)
    (hu : LogSolution b γ u T c' C' a' A L') (h₀ : u 0 = f) (hT : 0 < T)
    (ht : t ∈ Icc 0 T) :
    1 + total p' (u t) ≤ (1+total p' f)*exp ((K+1)*T) := by
  refine extension hf hb hγ hν ⟨by linarith,hp'⟩ hu h₀ hT ?_ ht
  intro c₁ C₁ s A₁ L₁
  obtain ⟨ε₀,hε,hb'⟩ := h c₁ C₁ s A₁ L₁
  refine ⟨ε₀,hε,fun ε he τ hτ w ho hw r hr => ?_⟩
  have hh := growth hp hp' (ho.restrict hr)
    (fun y hy => hb' ε he _ (hw.slice _ (Icc_subset_Icc_right hr.2 hy))
      ((ho.restrict hr).smooth hy))
  refine hh.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hr.2.trans hτ) (by positivity))) ?_)
  exact add_nonneg zero_le_one (total_nonneg (ho.density (left_mem_Icc.mpr ho.time)) (by linarith))

theorem price_le (hf : Weight f c C s A) (hp : 0 ≤ p') (i : Fin 3) (v : Velocity) :
    Clipped.price f p' i v ≤ charge p' f v := by
  have he : Orthonormal ℝ Higher.basis := by
    rw [show Higher.basis = ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) from
      funext fun i => (EuclideanSpace.basisFun_apply (Fin 3) ℝ i).symm]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  have hh : Clipped.clip f i v = clip (curvature f v) Higher.basis i := by
    unfold Clipped.clip Clipped.axis clip curvature
    rw [ClassicalUpgrade.component_derivative hf.log]
    rfl
  unfold Clipped.price charge
  rw [hh]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (score_le_phi hp _ he)) (hf.pos v).le
  exact Finset.single_le_sum (f := fun i => clip (curvature f v) Higher.basis i ^ p')
    (fun i _ => Real.rpow_nonneg (clip_nonneg _ _ _) _) (Finset.mem_univ i)

end Fisher.Hessian
end FengWangKac.Boltzmann
