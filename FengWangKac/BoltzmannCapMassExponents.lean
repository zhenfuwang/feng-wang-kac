import FengWangKac.BoltzmannCapMassControl
import FengWangKac.BoltzmannHSEaxExponential

/-! # Simultaneous choices for the radius, angular cutoff and time scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

/-- Exponents in the iteration, with the new radius proportional to ρ
and the previously controlled radius proportional to ρ^q. -/
structure Powers (κ ν₀ j : ℝ) where
  q : ℝ
  k : ℝ
  η : ℝ
  w : ℝ
  ℓ : ℝ
  d : ℝ
  radius : q ∈ Ioo (0:ℝ) 1
  narrow : 0 < k
  position : 0 < η
  angle : k+η < w
  distant : w < ℓ
  small : ℓ < 1
  shift : q < 1-k-η
  reaches : 1-ℓ < q
  drag : d = 3*η+k*ν₀
  wait : d < ν₀-q*ν₀
  local_error : d < q*j-κ-6*ℓ
  frozen_error : d < ℓ-5*w
  angle_error : d < w*ν₀
  return_error : d < k*(3+ν₀)+q*j-j

theorem powers (hκ : 0 < κ) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hj : j ∈ Ioo κ 3) :
    Nonempty (Powers κ ν₀ j) := by
  let a := (j-κ)/200
  let b := a*(3+j)/6
  let e := (a-b)*ν₀/10
  have ha : 0 < a := by unfold a; linarith [hj.1]
  have hj' := hκ.trans hj.1
  have ha' : a < 1/20 := by unfold a; linarith [hj.2]
  have hj₀ := mul_lt_mul_of_pos_left hj.2 ha
  have hb : 0 < b := by unfold b; positivity
  have hb' : b < a := by unfold b; linarith
  have hr : 3*b - j*a = 3*(a-b) := by unfold b; ring
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr hb') hν.1) (by norm_num)
  have he' : 10*e < a-b := by
    unfold e
    linarith [mul_lt_of_lt_one_right (sub_pos.mpr hb') hν.2]
  have hd : 3*e+b*ν₀ < a*ν₀ := by
    unfold e
    linarith [mul_lt_mul_of_pos_right hb' hν.1]
  have hd' := hd.trans (mul_lt_of_lt_one_right ha hν.2)
  have hg : j-κ = 200*a := by unfold a; ring
  refine ⟨⟨1-a,b,e,2*a,12*a,3*e+b*ν₀,⟨by linarith,by linarith⟩,hb,he,
    by linarith,by linarith,by linarith,by linarith,by linarith,rfl,
    by linarith,by linarith,by linarith,?_,by linarith⟩⟩
  linarith [mul_pos ha hν.1]

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
