import FengWangKac.BoltzmannHessianProduction

/-! # Propagation from static estimates for smooth cutoff profiles -/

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

theorem growth (hp : 1 < p') (hp' : p' ≤ 2) (hu : Orbit b γ u T s)
    (h : ∀ r ∈ Icc (0:ℝ) T, Production b γ p' (u r) (K*(1+total p' (u r)))) :
    1 + total p' (u T) ≤ (1 + total p' (u 0)) * exp ((K+1)*T) := by
  let F := fun r => 1 + total p' (u r)
  let M := K+1
  have hpp : p' ∈ Icc (0:ℝ) 2 := ⟨by linarith,hp'⟩
  have hs : ContinuousOn F (Icc (0:ℝ) T) := continuousOn_const.add (total_continuous hpp hu)
  have he : Continuous (fun r => exp (M*r)) := by fun_prop
  obtain ⟨r,hr,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.time)
    (hs.div he.continuousOn (fun _ _ => (exp_pos _).ne'))
  rcases hr.1.eq_or_lt with h0|hr'
  · have ha : F T / exp (M*T) ≤ F r / exp (M*r) := hh (right_mem_Icc.mpr hu.time)
    rw [← h0,mul_zero,exp_zero,div_one] at ha
    exact (div_le_iff₀ (exp_pos _)).mp ha
  exfalso
  let J (t : ℝ) := F r / exp (M*r) * exp (M*t)
  have hj : HasDerivAt J (M * F r) r := by
    have ha := (((hasDerivAt_id' r).const_mul M).exp).const_mul (F r / exp (M*r))
    convert ha using 1
    field_simp
  have hm : IsMaxOn (fun t => total p' (u t) - J t) (Icc 0 T) r := by
    intro x hx
    have hh' : F x / exp (M*x) ≤ F r / exp (M*r) := hh hx
    have hx' : F x ≤ J x := (div_le_iff₀ (exp_pos _)).mp hh'
    have hr'' : J r = F r := div_mul_cancel₀ _ (exp_pos _).ne'
    change total p' (u x) - J x ≤ total p' (u r) - J r
    rw [hr'']
    unfold F at *
    linarith only [hx']
  have hh' := production_contact hp hp' hu ⟨hr',hr.2⟩ (h r hr) hj.hasDerivWithinAt hm
  unfold M F at hh'
  linarith only [hh',total_nonneg (hu.density hr) hpp.1]

end Fisher.Hessian
end FengWangKac.Boltzmann
