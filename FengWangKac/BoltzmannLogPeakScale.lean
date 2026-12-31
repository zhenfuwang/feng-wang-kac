import FengWangKac.BoltzmannLogPeakProfile

/-! # Converting a local mass into a lower bound for a dyadic profile -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LogPeak
open RightPeak MassTime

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

def size (f : Velocity → ℝ) :=
  max (exp 1*unitSize f) (exp 1*Packets.radialMass 0)

theorem size_pos (f : Velocity → ℝ) : 0 < size f :=
  lt_max_of_lt_left (mul_pos (exp_pos _) (unit_pos _))

theorem ceiling (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < R)
    (hw : X*R^2 ≤ exp 1*Backward.average (u t) w R) : X ≤ size f := by
  have hh := hw.trans (mul_le_mul_of_nonneg_left
    (average_ceiling hl ht hr w) (exp_pos _).le)
  rw [← mul_assoc] at hh
  exact (le_of_mul_le_mul_right hh (sq_pos_of_pos hr)).trans (le_max_left _ _)

theorem height (hf : Density g) (hr : 0 < R) (hz : 0 < Z)
    (hu : ∀ᵐ v ∂volume, g v ≤ Z)
    (hw : X*R^2 ≤ exp 1*Backward.average g w R) (f : Velocity → ℝ) :
    X ≤ size f * Z * R := by
  refine (le_of_mul_le_mul_right (hw.trans
    ((mul_le_mul_of_nonneg_left (Backward.average_bound hr hf.integrable hz.le hu w)
      (exp_pos _).le).trans ?_)) (sq_pos_of_pos hr))
  calc
    _ = exp 1*Packets.radialMass 0 * Z * R * R^2 := by ring
    _ ≤ _ := by
      have hh : exp 1 * Packets.radialMass 0 ≤ size f := le_max_right _ _
      gcongr

def multiplier (f : Velocity → ℝ) (A b₁ : ℝ) := size f ^ b₁ * increasing A

theorem multiplier_pos (f : Velocity → ℝ) (A b₁ : ℝ) : 0 < multiplier f A b₁ :=
  mul_pos (Real.rpow_pos_of_pos (size_pos _) _) (by unfold increasing; positivity)

theorem scale (ha : 0 < A) (hb : A < b₁) (hz : 0 < Z) (hx : 0 < X)
    (hR : R ∈ Icc (MassTime.radius (n+1)) (MassTime.radius n))
    (hc : X ≤ size f) (he : X ≤ size f * Z * R) :
    X^b₁/R^A ≤ multiplier f A b₁ * profile (increasing A) (decreasing A b₁) (Z^b₁) n := by
  have hr := (radius_pos _).trans_le hR.1
  have hd := size_pos f
  have hi := increasing_gt ha
  have hp := ha.trans hb
  rw [profile,mul_min_of_nonneg _ _ (multiplier_pos _ _ _).le]
  apply le_min
  · refine (div_le_div₀ (by positivity : 0 ≤ size f^b₁)
      (Real.rpow_le_rpow hx.le hc hp.le)
      (Real.rpow_pos_of_pos (radius_pos (n+1)) A)
      (Real.rpow_le_rpow (radius_pos _).le hR.1 ha.le)).trans_eq ?_
    rw [div_eq_mul_inv,radius_inc,pow_succ,multiplier]
    ring
  refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow hx.le he hp.le)
    (by positivity : 0 ≤ R^A)).trans ?_
  rw [Real.mul_rpow (by positivity) hr.le,Real.mul_rpow hd.le hz.le,
    mul_div_assoc,← Real.rpow_sub hr,← radius_dec,mul_assoc]
  have hh : size f^b₁ ≤ multiplier f A b₁ := le_mul_of_one_le_right (by positivity) hi.le
  exact mul_le_mul hh (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr.le hR.2 (sub_pos.mpr hb).le) (by positivity))
    (by positivity) (multiplier_pos _ _ _).le

end LogPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
