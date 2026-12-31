import FengWangKac.BoltzmannLocalPartRatio

/-! # Exact cancellation of the speed power in the quadratic charge -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem Ratio.quadratic_bound (he : Ratio g r α K) (hg : PositiveDensity g)
    (hγ : γ = -2*α) (hd : δ ≤ r) (hp : speed p ≤ δ) (b : Angular) (σ : Direction) :
    ‖full b γ (p,σ) * slow g δ (p,σ) / product g g p‖ ≤
      K^2 * powerWeight b 2 (dot (Boltzmann.incoming p) σ) := by
  by_cases hz : speed p = 0
  · have hw : full b γ (p,σ) = 0 := by simp [full,isotropic,hz]
    rw [hw,zero_mul,zero_div,norm_zero]
    exact mul_nonneg (sq_nonneg _) (powerWeight_nonneg _ _ _)
  have hs := (speed_nonneg p).lt_of_ne (Ne.symm hz)
  have hx := pow_le_pow_left₀ (abs_nonneg _) (he.upper _ (hp.trans hd) σ) 2
  rw [sq_abs,mul_pow,mul_pow,← Real.rpow_mul_natCast hs.le] at hx
  rw [Real.norm_eq_abs,mul_div_assoc,abs_mul,abs_of_nonneg ((full b γ).nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((ratio_square hg hp σ).trans hx)
    ((full b γ).nonneg _)).trans_eq ?_
  have hc : speed p ^ γ * speed p ^ (α * ((2:ℕ):ℝ)) = 1 := by
    rw [← Real.rpow_add hs,show γ + α * ((2:ℕ):ℝ) = 0 by push_cast;linarith,Real.rpow_zero]
  rw [full_eq hz,powerWeight,Real.rpow_two]
  unfold cosine dot
  conv_rhs => rw [← one_mul (K^2),← hc]
  ring

theorem Ratio.quadratic (he : Ratio g r α K) (hg : PositiveDensity g)
    (hb : PowerAngles b β ν₀ θ l D) (hu : ν₀ < 1) (hγ : γ = -2*α)
    (hd : δ ≤ r) (hp : speed p ≤ δ) :
    Dissipative.coefficient (full b γ) (slow g δ) g p ≤ K^2 * angleMoment b 2 := by
  rw [Dissipative.coefficient,rateIntegral,← integral_div,← angleMoment_eq b 2
    (Boltzmann.incoming p),← integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le
    ((hb.power_integrable (by linarith : ν₀ < 2) _).const_mul _)
    (ae_of_all _ (he.quadratic_bound hg hγ hd hp b))

theorem Ratio.control (he : Ratio g r α K) (hg : PositiveDensity g)
    (hb : PowerAngles b β ν₀ θ l D) (hu : ν₀ < 1) (hγ : γ = -2*α)
    (hr : r < 1) (hm : ∀ v, g v ≤ M) (hR : 0 < R)
    (h₁ : R⁻¹ * (K * angleMoment b 1) ≤ 1/4)
    (h₂ : R⁻¹ * (K^2 * angleMoment b 2) ≤ 1/(4*volumePrice M))
    (h₃ : (R⁻¹ * (K * angleMoment b 1))^2 * M * radialMass α ≤ 1/(16*volumePrice M)) :
    Control (full b γ) g r α M (K * angleMoment b 1) (K^2 * angleMoment b 2) R :=
  ⟨hR,hr,hm,fun _ hp => he.power hb hu hγ hp,fun _ _ hd _ hp =>
    he.quadratic hg hb hu hγ hd hp,
    ⟨mul_nonneg (by positivity) (mul_nonneg he.nonneg (angleMoment_nonneg b 1)),h₁⟩,
    ⟨mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (angleMoment_nonneg b 2)),h₂⟩,h₃⟩

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
