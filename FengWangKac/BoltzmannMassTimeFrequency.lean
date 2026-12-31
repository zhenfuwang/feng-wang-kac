import FengWangKac.BoltzmannMassTimeBall

/-! # Exterior frequency at an almost critical cap -/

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

theorem index (P₂ : RightPeak.Powers γ ν₀ A) :
    2+(A-ν₀) = -(γ+ν₀) := by linarith only [P₂.kinetic]

theorem index_gt (P₂ : RightPeak.Powers γ ν₀ A) :
    P₂.p*P₂.q < A-ν₀ := by linarith only [P₂.gap,P₂.balance,P₂.angle]

theorem index_lt (P₂ : RightPeak.Powers γ ν₀ A) (hν : 0 < ν₀) :
    A-ν₀ < 1 := by linarith only [hν,P₂.sub]

def fee (f : Velocity → ℝ) (P₂ : RightPeak.Powers γ ν₀ A) :=
  spatial (ceiling f) (P₂.p*P₂.q) (A-ν₀)

theorem fee_pos (f : Velocity → ℝ) (P₂ : RightPeak.Powers γ ν₀ A) (hν : 0 < ν₀) :
    0 < fee f P₂ := spatial_pos (ceiling_pos f) (index_gt P₂) (index_lt P₂ hν)

theorem frequency (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (P₂ : RightPeak.Powers γ ν₀ A) (hν : 0 < ν₀) (hr : 0 < r) (hK : 1 ≤ K)
    (hg : Growth (u t) (2*r) K (2+P₂.p))
    (hs : r ≤ R) (w : Velocity) :
    Expected volume (outer (u t) w (2+(A-ν₀)) (4*R))
      (fee f P₂ * ((K*R^P₂.p)^P₂.q * R^(-(A-ν₀)))) := by
  have hc := ceiling_pos f
  have h := hr.trans_le hs
  have hk := one_pos.trans_le hK
  refine (exterior (hl.density _ ht) h (by linarith : R ≤ 4*R)
    (by positivity : 0 ≤ ceiling f*(K*R^P₂.p)^P₂.q)
    (mul_pos P₂.ppos (P₂.pos.trans P₂.high)).le (index_gt P₂) (index_lt P₂ hν)
    (fun _ hρ => cap_to_ball hl ht hf P₂ hr hK hg hs hρ w)).trans (le_of_eq ?_)
  unfold fee spatial
  ring

theorem local_ratio (hR : 0 < R) (hq : q < 1) (hx : X ∈ Ioc (0:ℝ) 1)
    (hu : U ≤ 8*X*R^2) (θ : ℝ) :
    U / R^(2+θ) ≤ 8 * (X^q * R^(-θ)) := by
  have hh : X ≤ X^q := by simpa using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hq.le
  refine (div_le_div_of_nonneg_right
    (hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by norm_num : (0:ℝ) ≤ 8)) (sq_nonneg _))) (by positivity : 0 ≤ R^(2+θ))).trans_eq ?_
  rw [Real.rpow_add hR,Real.rpow_two,Real.rpow_neg hR.le]
  field_simp

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
