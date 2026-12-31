import FengWangKac.BoltzmannMassTimeCoarse

/-! # Interpolating the cap estimate against the Hardy ceiling -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def ceiling (f : Velocity → ℝ) := max 1024 (exp 1 * unitSize f)

theorem ceiling_pos (f : Velocity → ℝ) : 0 < ceiling f :=
  lt_max_of_lt_left (by norm_num)

theorem exp_ball (hf : PositiveDensity f) (hr : 0 < r) (hR : R ≤ r) (w : Velocity) :
    (∫ v in closedBall w R, f v) ≤ exp 1 * Backward.average f w r := by
  have hh := Backward.mass_le hf hr hR w
  rwa [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall] at hh

theorem bound_ball (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (hr : 0 < r) (w : Velocity) :
    (∫ v in closedBall w r, u t v) ≤ ceiling f*r^2 := by
  refine ((exp_ball hf hr le_rfl w).trans (mul_le_mul_of_nonneg_left
    (average_ceiling hl ht hr w) (exp_pos 1).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem cap_to_ball (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (P₂ : RightPeak.Powers γ ν₀ A) (hr : 0 < r) (hK : 1 ≤ K)
    (hg : Growth (u t) (2*r) K (2+P₂.p))
    (hs : r ≤ R) (hR : R ≤ ρ) (w : Velocity) :
    (∫ v in closedBall w ρ, u t v) ≤
      ceiling f*(K*R^P₂.p)^P₂.q * ρ^2 * (ρ/R)^(P₂.p*P₂.q) := by
  have hc := ceiling_pos f
  have h := hr.trans_le hs
  have h' := h.trans_le hR
  have hk := one_pos.trans_le hK
  have hq := P₂.pos.trans P₂.high
  let Z := K*R^P₂.p*(ρ/R)^P₂.p
  have hz : 0 < Z := by unfold Z; positivity
  have hh : (∫ v in closedBall w ρ, u t v) ≤ ceiling f * ρ^2 * Z^P₂.q := by
    rcases le_total 1 Z with hd|hd
    · exact (bound_ball hl ht hf h' w).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd hq.le))
    refine ((peak_ball (hl.density t ht) h' w).trans (mul_le_mul_of_nonneg_left
      (coarse_scaled P₂ (hl.density t ht) hr hK hg hs hR) (by norm_num : (0:ℝ) ≤ 128))).trans ?_
    have hx : Z ≤ Z^P₂.q := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hz hd P₂.qsub.le
    calc
      _ = 1024*ρ^2 * Z := by unfold Z; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        hx hz.le (by positivity)
  refine hh.trans_eq ?_
  unfold Z
  rw [Real.mul_rpow (by positivity : 0 ≤ K*R^P₂.p) (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ ρ/R)]
  ring

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
