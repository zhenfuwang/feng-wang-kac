import FengWangKac.BoltzmannRadialTraceReverse

/-! # Choosing a fixed far cutoff and a sufficiently fine angular grid -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

def background (b : Angular) (f : Velocity → ℝ) (A δ : ℝ) :=
  escapeFactor b δ f + 4*escapeFactor b A f

def tolerancePrice (b : Angular) (f : Velocity → ℝ) (A δ ε L : ℝ) (n : ℕ) :=
  ε * background b f A δ + errorPrice b A ε n * L^2 * information f ^ 2

def envelopePrice (A ε l D L : ℝ) (n : ℕ) :=
  defectPrice A ε l D n * (2*L^(2+A))

theorem priced_identity (ha : γ+A = -2) (hr : 0 < r) (hL : 0 < L)
    (b : Angular) (f : Velocity → ℝ) (δ ε l D H : ℝ) (n : ℕ) :
    ε*((r⁻¹)^A*escapeFactor b δ f*r^2) + (4*ε*((r⁻¹)^A*escapeFactor b A f*r^2) +
      (r⁻¹)^A*(errorPrice b A ε n*(L*r)^2*information f^2 +
        defectPrice A ε l D n*(2*(L*r)^(-γ))*H)) =
    envelopePrice A ε l D L n * r^2 * H +
      tolerancePrice b f A δ ε L n*((r⁻¹)^A*r^2) := by
  unfold envelopePrice tolerancePrice background
  rw [show -γ = 2+A by linarith,Real.mul_rpow hL.le hr.le,
    Real.rpow_add hr,rpow_two,Real.inv_rpow hr.le]
  have hp : 0 < r^A := by positivity
  field_simp
  ring

theorem small_rates (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (f : Velocity → ℝ) (hc : 0 < c) :
    ∃ ε ∈ Ioc (0:ℝ) (1/4), ∃ L > (0:ℝ), Far A P₂.δ ε L ∧
      ∃ n > (0:ℕ), tolerancePrice b f A P₂.δ ε L n ≤ c ∧
        0 ≤ envelopePrice A ε l D L n := by
  let B := background b f A P₂.δ
  have hB : 0 ≤ B := add_nonneg (escapeFactor_nn _ _ _)
    (mul_nonneg (by norm_num) (escapeFactor_nn _ _ _))
  let ε := min (1/4) ((c/2)/(B+1))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε * B ≤ c/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans
      ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
  obtain ⟨L,hL,h⟩ := far_exists he (show P₂.δ < A by linarith only [P₂.balance,P₂.theta_pos])
  let K := Radial.weight ε * turnPrice b A * L^2 * information f^2
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (K/(c/2)))
  obtain ⟨hn₀,hn'⟩ := max_lt_iff.mp hn
  refine ⟨ε,⟨he,min_le_left _ _⟩,L,hL,h,n,by exact_mod_cast hn₀,?_,
    mul_nonneg (defect_nn hb he _ _) (by positivity)⟩
  have hp : errorPrice b A ε n * L^2 * information f^2 ≤ c/2 := by
    rw [errorPrice,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact (div_le_iff₀ hn₀).mpr ((div_lt_iff₀' (half_pos hc)).mp hn').le
  exact (add_le_add he' hp).trans_eq (add_halves _)

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
