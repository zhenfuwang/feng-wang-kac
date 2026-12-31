import FengWangKac.BoltzmannHessianRates
import FengWangKac.BoltzmannHSUhProduction

/-! # Using an arbitrary curvature moment up to the square -/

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

theorem lower_power (hh : Clipped.Uniform b γ f T p') (hq : 0 ≤ q') (hle : q' ≤ p') :
    Clipped.Uniform b γ f T q' := by
  obtain ⟨B,h⟩ := hh
  refine ⟨1+B,?_⟩
  intro τ c C a A L u hT h₀ hu t ht i
  have hs := hu.slice t ht
  have hm : Expected volume (u t) 1 := ⟨hs.density.integrable,hs.density.mass.le⟩
  refine (hm.add (h hT h₀ hu t ht i)).mono (Clipped.price_meas hs _ i)
    (Clipped.price_nonneg hs.density _ _) ?_
  intro v
  unfold Clipped.price
  rw [← mul_one_add]
  apply mul_le_mul_of_nonneg_left _ (hs.density.pos _).le
  have hn : 0 ≤ Clipped.clip (u t) i v := le_max_right _ _
  rcases le_total 1 (Clipped.clip (u t) i v) with hl|hl
  · exact le_add_of_nonneg_of_le zero_le_one (Real.rpow_le_rpow_of_exponent_le hl hle)
  exact le_add_of_le_of_nonneg (Real.rpow_le_one hn hl hq) (by positivity)

theorem of_production (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ < -2) (hp : -(γ+ν₀) < 2*p') (hp' : p' ≤ 2)
    (hK : 0 ≤ K) (h : Static b γ hb.exponent.1 p' K) :
    ∃ u, GlobalClassical b γ u ∧
      Continuation.Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  have hν : ν₀ < 1 := by linarith [hγ.1]
  have he : -(γ+ν₀)/2 < min p' (3/2) := lt_min (by linarith) (by linarith [hγ.1,hb.exponent.1])
  obtain ⟨q,hq,hq'⟩ := exists_between he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hq'
  obtain ⟨u,hu⟩ := Clipped.rates hf hb hγ hg hd hs (fun T _ =>
    ⟨q,by linarith,by linarith,lower_power (uniform hf hb hγ hν (by linarith) hp' hK h T)
      (by linarith) h₁.le⟩)
  have hi : Datum (u 0) C a L := hu.initial.symm ▸ hf
  exact ⟨u,ClassicalUpgrade.global_classical hu.solution.regular hi hγ hb hν,hu⟩

end Fisher.Hessian
end FengWangKac.Boltzmann
