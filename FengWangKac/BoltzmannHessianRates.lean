import FengWangKac.BoltzmannHessianCriterion
import FengWangKac.BoltzmannHSUcClassical

/-! # Classical global chaos in the supercritical regime under a stationary inequality -/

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
variable {flows : ℕ → ℝ → Velocity → ℝ} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

open Continuation

theorem uniform (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hν : ν₀ < 1) (hp : 1 < p') (hp' : p' ≤ 2)
    (hK : 0 ≤ K) (h : Static b γ hb.exponent.1 p' K) (T : ℝ) :
    Clipped.Uniform b γ f T p' := by
  have hp₀ : p' ∈ Icc (0:ℝ) 2 := ⟨by linarith,hp'⟩
  have hx := total_nonneg hf.density hp₀.1
  refine ⟨(1+total p' f)*exp ((K+1)*T),?_⟩
  intro τ c C' a' A L' u hT h0 hu t ht i
  have he : 1 + total p' (u t) ≤ (1+total p' f)*exp ((K+1)*T) := by
    rcases hu.time.eq_or_lt with hτ|hτ
    · have ht₀ : t = 0 := by linarith [ht.1,ht.2]
      rw [ht₀,h0]
      apply le_mul_of_one_le_right (by positivity)
      exact one_le_exp_iff.mpr (mul_nonneg (by positivity) (hu.time.trans hT))
    exact (propagate hf hb hγ hν hp hp' hK h hu h0 hτ ht).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT (by positivity)))
        (by positivity))
  have hi : Datum (u 0) C a L := h0.symm ▸ hf
  have hs := (ClassicalUpgrade.spatial hu hγ (ClassicalUpgrade.firstMoment hb hν)
    (ClassicalUpgrade.initial hi) ht).1
  have hw : Weight (u t) c C' a' A := ⟨(hu.slice t ht).bounds,hs⟩
  exact ⟨Clipped.price_int (hu.slice t ht) hp₀ i,
    (integral_mono (Clipped.price_int (hu.slice t ht) hp₀ i)
      (charge_int (hu.slice t ht) hp₀) (price_le hw hp₀.1 i)).trans
        ((le_add_of_nonneg_left zero_le_one).trans he)⟩

/-- In the remaining range the only extra hypothesis here is the static
production inequality for some exponent with κ < 2p < 3. -/
theorem rates (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ < -2) (hp : -(γ+ν₀) < 2*p') (hp' : 2*p' < 3)
    (hK : 0 ≤ K) (h : Static b γ hb.exponent.1 p' K) :
    ∃ u, GlobalClassical b γ u ∧
      Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  have hν : ν₀ < 1 := by linarith [hγ.1]
  obtain ⟨u,hu⟩ := Clipped.rates hf hb hγ hg hd hs (fun T _ => ⟨p',hp,hp',
    uniform hf hb hγ hν (by linarith) (by linarith) hK h T⟩)
  have hi : Datum (u 0) C a L := hu.initial.symm ▸ hf
  exact ⟨u,ClassicalUpgrade.global_classical hu.solution.regular hi hγ hb hν,hu⟩

end Fisher.Hessian
end FengWangKac.Boltzmann
